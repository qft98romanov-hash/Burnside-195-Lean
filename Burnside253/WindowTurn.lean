-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Isolated

/-! First two forms of the two-sided preparation of a product. All
bounds below are in letters. Fits and Strip use doubled measures. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k d i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {x y : Line (Fin m × Bool)}
    {a P U Q L G R X Y V S : Wd m}

/-- Bound just the part of a reading inside a prescribed factor. -/
theorem inside (fit : Fits F.set d U) (cy : F.family.current y)
    (read : Reads (P++U++Q) y i j) :
    2*(min j (P.length + U.length) - max i P.length) ≤ d*y.p := by
  let s := max i P.length
  let t := min j (P.length+U.length)
  change 2*(t-s) ≤ _
  by_cases h : s ≤ t
  swap
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero]
    omega
  obtain ⟨z,cz,per,align⟩ := F.translate cy P.length 0
  have part : Reads U z (s-P.length) (t-P.length) := by
    refine ⟨by omega,by unfold t;omega,?_⟩
    intro l lo hi
    dsimp only [s,t] at lo hi
    rw [← at_middle P U Q (by omega),read.at_pos _ (by omega) (by omega),← align,Nat.zero_add]
  have := Marks.reading_fit fit cz part
  rw [per] at this
  have : P.length ≤ s := le_max_right _ _
  omega

/-- If the long central run fits the output budget, any other line
can use at most one flank and less than eleven of its own periods. -/
theorem fit_run (left : Fits F.set d P) (right : Fits F.set d Q)
    (cx : F.family.current x) (run : Run (P++U++Q) x P.length (P.length+U.length))
    (large : 11*x.p ≤ U.length) (bound : 2*U.length ≤ (d+22)*x.p) :
    Fits F.set (d+22) (P++U++Q) := by
  intro b hb W h f
  obtain ⟨A,B,e⟩ := h
  obtain ⟨r,read⟩ := (frac_iff (F.primitive b hb) A W B).mp f
  let y := lineOf b (F.primitive b hb) r
  have cy : F.family.current y := ⟨b,hb,r,rfl⟩
  rw [e] at read
  have upper := read.bound
  simp only [List.length_append] at upper
  have l := inside (P:=[]) (Q:=U++Q) left cy
    (by simpa only [List.nil_append,List.append_assoc] using read)
  have rgt := inside (P:=P++U) (Q:=[]) right cy
    (by simpa only [List.append_nil] using read)
  simp only [List.length_append,List.length_nil,Nat.zero_add] at l rgt
  change 2*W.length ≤ (d+22)*y.p
  by_cases away : P.length+U.length ≤ A.length ∨ A.length+W.length ≤ P.length
  · rw [Nat.add_mul];omega
  by_cases eq : y = x
  · change Reads _ y _ _ at read
    rw [eq] at read ⊢
    have := run.contains read (by omega) (by omega)
    omega
  let s := max A.length P.length
  let t := min (A.length+W.length) (P.length+U.length)
  have both : Match y x s (t-s) :=
    read.common run.toReads (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  have a := (Geometry.overlap cy cx eq both).1
  have b := (Geometry.overlap cx cy (Ne.symm eq) both.symm).1
  unfold s t at a b
  rw [Nat.add_mul]
  omega

theorem fit_occ (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (left : Fits (roots D n) d P) (right : Fits (roots D n) d Q)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (rt : Selection.Root T k a) (fr : FracPower a U)
    (large : 11*a.length ≤ U.length) (bound : 2*U.length ≤ (d+22)*a.length) :
    Fits (roots D n) (d+22) (P++U++Q) := by
  obtain ⟨z,cz,per,run⟩ := run_of_maxOcc (nextRoots_ctx T D hn sel) occ
    ((at_root sel hn).mpr rt) fr
  rw [← nextRoots_eq T D hn sel] at left right ⊢
  exact fit_run left right cz run (by rwa [per]) (by rwa [per])

/-- Type 2 of the preparation. The returned maximal extension has
measure strictly below 93. An unaltered shoulder can gain at most
10 periods of a triangle side and a further 11 from that extension. -/
theorem ready (sel : D.Rel = Selection.nextRel T k)
    (h : Ready T D P U Q a S) (turn : Corresponds T D P Q S X G Y)
    (left : Fits (roots D n) (n+d) P) (right : Fits (roots D n) (n+d) Q)
    (long : n*a.length ≤ U.length+72*a.length) (budget : 144 ≤ n) :
    Strip T D (d+42) (X++G++Y) ∧ G.length < 93*a.length ∧
      FullTurn T D 0 (P++U++Q) (X++G++Y) ∧
      (setData T D).toTower.cls (k+1) (X++G++Y) =
        (setData T D).toTower.cls (k+1) (P++U++Q) := by
  have bound := congrArg List.length h.eq
  rw [List.length_append,length_flatten_replicate] at bound
  obtain ⟨_,hi,big,fr⟩ := h.cost sel turn
  have short : G.length < 93*a.length := by omega
  have move : FullTurn T D 0 (P++U++Q) (X++G++Y) := by
    refine ⟨P,U,Q,a,S,rfl,h.root,h.maximal,h.eq,?_,turn.result⟩
    have hp := Nat.mul_le_mul_right a.length budget
    rw [Nat.sub_zero]
    omega
  refine ⟨⟨?_,?_⟩,short,move,insert_class sel (forget move)⟩
  · rw [← turn.result]; exact T.toTower.can_mem _ le_rfl _
  · rw [← nextRoots_eq T D h.pos sel] at left right
    obtain ⟨l,r⟩ := h.flanks sel turn left right
    rw [nextRoots_eq T D h.pos sel] at l r
    rw [show n+(d+42) = n+d+20+22 by omega]
    apply fit_occ h.pos sel l r turn.1 (h.root.inverse le_rfl) fr
    · rwa [FreeGroup.invRev_length]
    rw [FreeGroup.invRev_length]
    have := Nat.mul_le_mul_right a.length (show 186 ≤ n+d+20+22 by omega)
    omega


/-- Erasing whole periods at the start preserves both blockers.
The lemma also works for a remainder shorter than one full period. -/
theorem erase_run (run : Run (P++(L++V)++Q) x P.length (P.length+(L++V).length))
    (size : L.length = d*x.p) : Run (P++V++Q) x P.length (P.length+V.length) := by
  have shifted (j : ℕ) (lo : P.length ≤ j) :
      (P++V++Q)[j]? = (P++(L++V)++Q)[j+d*x.p]? := by
    simp only [List.append_assoc]
    rw [List.getElem?_append_right lo,List.getElem?_append_right (l₁:=P) (by omega),
      List.getElem?_append_right (l₁:=L) (by omega),show j+d*x.p-P.length-L.length = j-P.length by omega]
  refine ⟨⟨by omega,by simp,?_⟩,?_,?_⟩
  · intro j lo hi
    rw [shifted _ lo,run.at_pos _ (by omega) (by rw [List.length_append];omega),
      periodic_add_mul x.periodic]
  · intro j e
    have old := run.left j e
    simp only [List.append_assoc,List.getElem?_append_left (show j < P.length by omega)] at old ⊢
    exact old
  · rw [shifted _ (by omega)]
    have same := run.right
    rw [List.length_append,size,show P.length+(d*x.p+V.length) = P.length+V.length+d*x.p by omega,
      periodic_add_mul x.periodic] at same
    exact same

/-- A literal type 1 step when at least ten periods remain. -/
theorem erase_old (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++((List.replicate n a).flatten++V)++Q ∈ T.Can k)
    (tenV : (List.replicate 10 a).flatten <+: V) :
    P++V++Q ∈ T.Can k ∧
    T.can k (P++invRev (List.replicate n a).flatten++
      ((List.replicate n a).flatten++V)++Q) = P++V++Q ∧
    (setData T D).toTower.cls (k+1) (P++V++Q) =
      (setData T D).toTower.cls (k+1) (P++((List.replicate n a).flatten++V)++Q) := by
  have root : (List.replicate n a).flatten ∈ (setData T D).Rel (k+1) :=
    (at_root sel hn).mpr rt
  rw [← setData_Can_of_le T D le_rfl] at can
  have old := ((setData T D).lemma_4_25_type1 (i:=k) (by simp) (selected_ih3 T D hn sel)
    root can tenV).1
  rw [setData_Can_of_le T D le_rfl] at old
  refine ⟨old,?_,?_⟩
  · refine Eq.trans ?_ (T.ih6 k le_rfl _ old)
    apply (T.toTower.cls_eq_iff le_rfl).mp
    simp only [Tower.cls_append,Tower.cls_invRev]
    group
  · have e : (setData T D).toTower.cls (k+1) (List.replicate n a).flatten = 1 :=
      ((setData T D).toTower.cls_eq_one_iff _ _).mpr
        (Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨k+1,le_rfl,root⟩))
    simp only [Tower.cls_append,e,one_mul]

/-- Type 1 with an overlap-safe remainder. At the product budget
d=44 this gives strip 66, with no second turn. -/
theorem erase (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++((List.replicate n a).flatten++V)++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P
      ((List.replicate n a).flatten++V) Q)
    (pre : V <+: (List.replicate i a).flatten)
    (large : 11*a.length ≤ V.length) (small : V.length ≤ 75*a.length)
    (left : Fits (roots D n) (n+d) P) (right : Fits (roots D n) (n+d) Q) :
    Strip T D (d+22) (P++V++Q) ∧
    ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P V Q ∧
    T.can k (P++invRev (List.replicate n a).flatten++
      ((List.replicate n a).flatten++V)++Q) = P++V++Q ∧
    (setData T D).toTower.cls (k+1) (P++V++Q) =
      (setData T D).toTower.cls (k+1) (P++((List.replicate n a).flatten++V)++Q) := by
  have hn' : 1 ≤ n := by omega
  have tenV := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    pre (by rw [length_flatten_replicate];omega)
  obtain ⟨old,act,cls⟩ := erase_old hn' sel rt can tenV
  have frac : FracPower a ((List.replicate n a).flatten++V) := by
    obtain ⟨Z,e⟩ := pre
    exact ⟨n+i,(show _ <+: _ from ⟨Z,by rw [flatten_replicate_add,List.append_assoc,e]⟩).isInfix⟩
  have rootsEq := nextRoots_ctx T D hn' sel
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc rootsEq occ ((at_root sel hn').mpr rt) frac
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])
  refine ⟨⟨old,?_⟩,maxOcc_of_run rootsEq cx short (by omega),act,cls⟩
  rw [← nextRoots_eq T D hn' sel] at left right ⊢
  rw [← Nat.add_assoc]
  apply fit_run left right cx short (by omega)
  rw [per]
  have := Nat.mul_le_mul_right a.length (show 150 ≤ n+d+22 by omega)
  omega

end Burnside253.Paths.WindowTurn
