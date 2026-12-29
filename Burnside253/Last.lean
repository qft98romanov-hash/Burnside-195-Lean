-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BaseTurn
import Burnside253.WindowWords

/-! The extreme image lemma (aal:last). We only need the order of the
starts, and only 21 periods of the extreme image. The proof works with
arbitrary short suffix replacements. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {α : Type} {S : Family α} {w : List α} {m n k q : ℕ}

/-- A long maximal reading has a controlled maximal reading beginning
at least as far to the right. It may itself be the witness. -/
def Last (S : Family α) (n : ℕ) (w : List α) : Prop :=
  ∀ x s e, S.current x → Run w x s e → s + 95*x.p < e →
    ∃ y a b, S.current y ∧ Run w y a b ∧ s ≤ a ∧ a + 21*y.p ≤ b ∧
      2*(b-a) ≤ (n+62)*y.p

/-- The manuscript hypotheses on the list of marked maximal images.
No condition on the ends of earlier marks is used. -/
theorem Last.of_marks (mark : Line α → ℕ → ℕ → Prop)
    (cover : ∀ x s e, S.current x → Run w x s e → s + 95*x.p < e → mark x s e)
    (endmark : (∀ x s e, ¬ mark x s e) ∨
      ∃ y a b, S.current y ∧ Run w y a b ∧ mark y a b ∧
        (∀ x s e, mark x s e → s ≤ a) ∧ a + 32*y.p < b ∧
        2*(b-a) ≤ (n+62)*y.p) : Last S n w := by
  intro x s e hx run len
  have h := cover x s e hx run len
  rcases endmark with none | ⟨y,a,b,hy,r,_,order,large,small⟩
  · exact (none _ _ _ h).elim
  · exact ⟨_,_,_,hy,r,order _ _ _ h,by omega,small⟩

/-- Literal version. The mark predicate depends only on the endpoints
in the ambient word. Both conversions between maximal runs and MaxOcc
use the original positions, even for repeated identical subwords. -/
theorem Last.of_occurrences {D : Roots α} {C : RankCtx α} (eqRoots : D.set = C.Root)
    (mark : ℕ → ℕ → Prop)
    (cover : ∀ L M R b, w = L++M++R → C.MaxOcc L M R → b ∈ C.Root →
      FracPower b M → 95*b.length < M.length → mark L.length (L.length+M.length))
    (endmark : (∀ s e, ¬ mark s e) ∨
      ∃ L M R b, w = L++M++R ∧ C.MaxOcc L M R ∧ b ∈ C.Root ∧ FracPower b M ∧
        mark L.length (L.length+M.length) ∧ (∀ s e, mark s e → s ≤ L.length) ∧
        21*b.length ≤ M.length ∧ 2*M.length ≤ (n+62)*b.length) :
    Last D.family n w := by
  intro x s e hx run len
  have run' : Run w x s (s+(e-s)) := by rw [show s+(e-s)=e by omega]; exact run
  obtain ⟨L,M,R,b,eq,left,mid,hb,per,frac,occ⟩ :=
    split_run eqRoots hx run' (by omega)
  have h := cover L M R b eq occ hb frac (by omega)
  rcases endmark with none | ⟨P,U,Q,c,out,om,hc,fc,_,order,large,small⟩
  · exact (none _ _ h).elim
  obtain ⟨y,hy,py,ry⟩ := run_of_maxOcc eqRoots om hc fc
  have start := order _ _ h
  rw [← out] at ry
  exact ⟨_,_,_,hy,ry,by omega,by omega,by rw [py,Nat.add_sub_cancel_left]; exact small⟩

/-- A common cut. An image of length at least 21 periods reaches back
at least eleven periods from the cut if its tail costs at most ten.
This identifies the actual phased line, not merely its period. -/
theorem Last.suffix {x : Line α} {s t : ℕ} (last : Last S n w)
    (hx : S.current x) (rd : Reads w x s t) (long : s + 95*x.p < t)
    (tail : ∀ y a b, S.current y → Run w y a b → b ≤ max t a + 10*y.p) :
    2*(t-s) ≤ (n+62)*x.p := by
  obtain ⟨l,r,hl,hr,run⟩ := Windows.maximal rd
  obtain ⟨y,a,b,hy,ry,order,large,small⟩ := last x l r hx run (by omega)
  have endbound := tail y a b hy ry
  have pos := y.pos
  have span : a+11*y.p ≤ min t b := by omega
  have match' : Match y x a (min t b-a) :=
    ry.common run.toReads le_rfl order (by omega) (by omega)
  have eq : y = x := by
    by_contra ne
    have := (Geometry.overlap hy hx ne match').1
    omega
  subst y
  have same := ry.coincide run (by omega) (by omega)
  omega

variable {R : Roots (Fin m × Bool)} {P U V : Wd m}

/-- Bound the part of an actual occurrence which lies after the cut,
even if the occurrence starts after the cut. -/
theorem tail_bound_at {d : ℕ} (hU : Fits R.set (2*d) U) :
    ∀ y a b, R.family.current y → Run (P++U) y a b → b ≤ max P.length a + d*y.p := by
  rintro _ a b ⟨c,hc,r,rfl⟩ run
  change b ≤ max P.length a + d*c.length
  let lo := max P.length a
  by_cases h : lo ≤ b
  · let M := (U.drop (lo-P.length)).take (b-lo)
    have endb := run.bound
    rw [List.length_append] at endb
    have len : M.length = b-lo := by
      simp only [M,List.length_take,List.length_drop]
      unfold lo at *
      omega
    have sub : M <:+: U :=
      (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    have frac : FracPower c M := by
      apply fracPower_of_letters (R.primitive _ hc).length_pos (ρ := r+lo)
      intro j hj
      rw [len] at hj
      unfold M
      rw [List.getElem?_take_of_lt hj,List.getElem?_drop,
        show lo-P.length+j = lo+j-P.length by unfold lo; omega,
        ← List.getElem?_append_right (l₁ := P) (by unfold lo; omega),
        run.at_pos _ (by unfold lo; omega) (by omega),lineOf_pw,Nat.add_assoc]
    have bd := hU _ hc _ sub frac
    rw [Nat.mul_assoc] at bd
    omega
  · unfold lo at h
    omega

theorem tail_bound (hU : Fits R.set 20 U) :
    ∀ y a b, R.family.current y → Run (P++U) y a b → b ≤ max P.length a + 10*y.p := 
  tail_bound_at (d:=10) hU

/-- The old prefix at the cut cannot end in an uncontrolled power. -/
theorem suffix_fit (hn : 128 ≤ n) (last : Last R.family n (P++U))
    (hU : Fits R.set 20 U) {a X : Wd m} (ha : a ∈ R.set)
    (suf : X <:+ P) (fx : FracPower a X) : 2*X.length ≤ (n+62)*a.length := by
  by_cases long : 95*a.length < X.length
  · obtain ⟨L,rfl⟩ := suf
    obtain ⟨r,h⟩ := (frac_iff (R.primitive a ha) L X U).mp fx
    have cur : R.family.current (lineOf a (R.primitive a ha) r) := ⟨a,ha,r,rfl⟩
    have res := last.suffix cur h
      (by change L.length + 95*a.length < L.length + X.length; omega)
      (by simpa only [List.length_append] using tail_bound (P := L++X) hU)
    rwa [Nat.add_sub_cancel_left] at res
  · have := Nat.mul_le_mul_right a.length (show 190 ≤ n+62 by omega)
    omega

/-- Arbitrary replacement of a suffix. Neither canonicity of the output
nor any quotient equality is needed for this estimate. -/
theorem replace_tail (hn : 128 ≤ n) (last : Last R.family n (P++U))
    (hP : Fits R.set q P) (hU : Fits R.set 20 U) (hV : Fits R.set 20 V) :
    Fits R.set (max q (n+82)) (P++V) := by
  intro a ha X hin fx
  obtain ⟨s,t,e⟩ := hin
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨B,ep,ex⟩ | ⟨C,_,ev⟩
  · rcases List.append_eq_append_iff.mp ex with ⟨C,eb,_⟩ | ⟨Y,ex',ev⟩
    · exact (hP.mono (le_max_left _ _)) _ ha X ⟨s,C,by rw [ep,eb,List.append_assoc]⟩ fx
    · rw [ex'] at fx ⊢
      have hB := suffix_fit hn last hU ha (show B <:+ P from ⟨s,ep.symm⟩)
        (Sec72.fracPower_infix fx List.infix_append_left)
      have hY := hV a ha Y ⟨[],t,by rw [ev,List.nil_append]⟩
        (Sec72.fracPower_infix fx List.infix_append_right)
      have := Nat.mul_le_mul_right a.length (le_max_right q (n+82))
      rw [List.length_append]
      rw [Nat.add_mul] at hB this
      omega
  · exact (hV.mono (show 20 ≤ max q (n+82) by omega)) _ ha X
      ⟨C,t,by rw [ev,List.append_assoc]⟩ fx

variable (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) {A : Wd m}

/-- The actual selected root family, independent of the canonical map
to be built at the next rank. -/
def nextRoots (hn : 1 ≤ n) : Roots (Fin m × Bool) where
  set := {a | Selection.Root T k a}
  primitive := fun _ h => h.prim
  rotate := fun _ h => h.rotate hn le_rfl
  free := by
    intro y hy x hx sub
    exact hx.excludes hy ⟨0,by rw [List.rotate_zero]; exact sub⟩

theorem nextRoots_eq (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    (nextRoots T hn).set = roots D n := by
  ext a
  change Selection.Root T k a ↔ (List.replicate n a).flatten ∈ D.Rel
  rw [sel,Selection.root_iff hn]

theorem nextRoots_ctx (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    (nextRoots T hn).set = ((setData T D).toTower.ctxS (k+1) 10).Root :=
  (nextRoots_eq T D hn sel).trans (rt_eq T D).symm

theorem next_inv_fit (hn : 1 ≤ n) (h : Fits (nextRoots T hn).set q A) :
    Fits (nextRoots T hn).set q (FreeGroup.invRev A) := by
  intro a ha u hu fu
  have ia : FreeGroup.invRev a ∈ (nextRoots T hn).set := ha.inverse le_rfl
  have sub := infix_invRev hu
  simpa only [FreeGroup.invRev_length] using h _ ia _ sub (fracPower_invRev fu)

/-- Arbitrary replacement of a prefix in the selected root family. -/
theorem replace_head (hn : 128 ≤ n)
    (first : Last (nextRoots T (by omega)).family n (FreeGroup.invRev (U++P)))
    (hP : Fits (nextRoots T (by omega)).set q P)
    (hU : Fits (nextRoots T (by omega)).set 20 U)
    (hV : Fits (nextRoots T (by omega)).set 20 V) :
    Fits (nextRoots T (by omega)).set (max q (n+82)) (V++P) := by
  rw [FreeGroup.invRev_append] at first
  have h := replace_tail hn first (next_inv_fit T (by omega) hP)
    (next_inv_fit T (by omega) hU) (next_inv_fit T (by omega) hV)
  simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using
    next_inv_fit T (by omega) h

/-- The strip itself is preserved for q ≥ 82. -/
theorem post_last (hn : 128 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D q A) (last : Last (nextRoots T (by omega)).family n A)
    (x : Fin m × Bool) : Strip T D (max q 82) (T.can k (A++[x])) := by
  obtain ⟨P,U,V,e,out,hU,hV⟩ := tails T D (by omega) sel ha.1 x
  refine ⟨T.toTower.can_mem _ le_rfl _,?_⟩
  have hP := ha.2
  rw [e] at last hP
  have he := nextRoots_eq T D (by omega) sel
  rw [← he] at hU hV hP
  rw [out,← he,show n+max q 82 = max (n+q) (n+82) by omega]
  exact replace_tail hn last (hP.infix List.infix_append_left) hU hV

theorem post_last_84 (hn : 128 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D 83 A) (last : Last (nextRoots T (by omega)).family n A)
    (x : Fin m × Bool) : Strip T D 84 (T.can k (A++[x])) := by
  have h := post_last T D hn sel ha last x
  exact ⟨h.1,h.2.mono (by omega)⟩

/-- The left-end version uses the same condition on the inverse word. -/
theorem pre_last (hn : 128 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D q A)
    (first : Last (nextRoots T (by omega)).family n (FreeGroup.invRev A))
    (x : Fin m × Bool) : Strip T D (max q 82) (T.can k (x::A)) := by
  let y : Fin m × Bool := (x.1,!x.2)
  have h := strip_inv T D (by omega) sel
    (post_last T D hn sel (strip_inv T D (by omega) sel ha) first y)
  have hy : FreeGroup.invRev [y] = [x] := by
    change [(x.1,!(!x.2))] = [x]
    simp
  rw [← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_invRev,hy] at h
  exact h

end Burnside253.Paths

