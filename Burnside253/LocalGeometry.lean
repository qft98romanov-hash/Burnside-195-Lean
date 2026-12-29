-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Extend

/-! Exact bounds for old canonicalisation inside the next-rank step.
The three cutoffs preserve fractional periods, with no floor-of-a-measure loss. -/
namespace Burnside253.LocalGeometry
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72

variable {m n k : ℕ} {R : ℕ∞} {a U V A : Wd m} {B : ℕ}

open Classical in
private noncomputable def test (a : Wd m) (B : ℕ) (U : Wd m) : ℕ :=
  if Sec72.Bnd a B U then 0 else
  if Sec72.Bnd a (B+10*a.length) U then 10 else
  if Sec72.Bnd a (B+20*a.length) U then 20 else 30

private theorem test_mono (a : Wd m) (B : ℕ) (h : U <:+: V) : test a B U ≤ test a B V := by
  classical
  have down : ∀ b, Sec72.Bnd a b V → Sec72.Bnd a b U :=
    fun _ hb => hb.mono_infix h
  unfold test
  split_ifs <;> first | omega | solve_by_elim

private theorem test_step (a : Wd m) (B : ℕ)
    (f : ∀ b, Sec72.Bnd a b U → Sec72.Bnd a (b+10*a.length) V) :
    test a B V ≤ test a B U + 10 := by
  classical
  have h₀ := f B
  have h₁ := f (B+10*a.length)
  rw [show B+10*a.length+10*a.length = B+20*a.length by omega] at h₁
  unfold test
  split_ifs <;> first | omega | solve_by_elim

/-- For any phase and period from the selected list, canonicalising a
subword increases the cutoff in letters by at most 20p when B ≥ 20p. -/
theorem subword_letters (T : TowerFull m n 10 0 R) (hi : (k : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (k+1)) (ha : a ∈ Rt T.toTower (k+1))
    (hA : A ∈ T.Can k) (hin : U <:+: A) (hb : 20*a.length ≤ B) (hu : Sec72.Bnd a B U) :
    Sec72.Bnd a (B+20*a.length) (T.can k U) := by
  classical
  have short {t : ℕ} {F : Wd m} (h : Sec72.Free (Rt T.toTower (k+1)) t F) :
      Sec72.Bnd a (t*a.length) F := Sec72.Free.bnd (rt_rot T.toTower h3) ha h
  have aux := subword_bound T.toTower T.ih7 T.ih12 hi h3 (test a B)
    (test_mono a B)
    (fun {E F} he hf => by
      have h := ((short he).append (short hf)).mono
        (show 20*a.length+20*a.length ≤ B+20*a.length by omega)
      unfold test
      split_ifs <;> omega)
    (fun {X Y} h => test_step a B (fun b hy => by
      rw [Nat.add_comm b]
      exact (short h).append hy))
    (fun {X Y} h => test_step a B (fun _ hx => hx.append (short h)))
    (fun h => by
      have h' := (short h).mono hb
      unfold test
      rw [ite_eq_left h']) hA hin
  unfold test at aux
  rw [ite_eq_left hu] at aux
  change (if Sec72.Bnd a B (T.can k U) then 0 else
    if Sec72.Bnd a (B+10*a.length) (T.can k U) then 10 else
    if Sec72.Bnd a (B+20*a.length) (T.can k U) then 20 else 30) ≤ 0+20 at aux
  split_ifs at aux with h₀ h₁ h₂
  · exact h₀.mono (by omega)
  · exact h₁.mono (by omega)
  · exact h₂
  · omega

/-- q is twice the maximum allowed number of periods. -/
def Fits (S : Set (Wd m)) (q : ℕ) (U : Wd m) : Prop :=
  ∀ a ∈ S, ∀ u : Wd m, u <:+: U → FracPower a u → 2*u.length ≤ q*a.length

variable {S : Set (Wd m)} {q : ℕ}

theorem Fits.infix (h : Fits S q V) (hin : U <:+: V) : Fits S q U :=
  fun a ha u hu hf => h a ha u (hu.trans hin) hf

theorem Fits.mono {r : ℕ} (h : Fits S q V) (le : q ≤ r) : Fits S r V :=
  fun a ha u hu hf => (h a ha u hu hf).trans (Nat.mul_le_mul_right _ le)

theorem Fits.append {r : ℕ} (h : Fits S q U) (g : Fits S r V) : Fits S (q+r) (U++V) := by
  intro a ha u hu hf
  obtain ⟨u₁,u₂,e,h₁,h₂⟩ := infix_append_split hu
  rw [e] at hf ⊢
  have hleft := h a ha u₁ h₁ (Sec72.fracPower_infix hf List.infix_append_left)
  have hright := g a ha u₂ h₂ (Sec72.fracPower_infix hf List.infix_append_right)
  rw [List.length_append, Nat.add_mul]
  omega

theorem subword_fit (T : TowerFull m n 10 0 R) (hi : (k : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (k+1)) (hA : A ∈ T.Can k) (hin : U <:+: A)
    (hq : 40 ≤ q) (hu : Fits (Rt T.toTower (k+1)) q U) :
    Fits (Rt T.toTower (k+1)) (q+40) (T.can k U) := by
  intro a ha v hv hf
  have hmul := Nat.mul_le_mul_right a.length hq
  have hub : Sec72.Bnd a (q*a.length/2+1) U := by
    intro u hs hfrac
    have := hu _ ha _ hs hfrac
    omega
  have := subword_letters T hi h3 ha hA hin (by omega) hub v hv hf
  rw [Nat.add_mul]
  omega

variable (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)

def roots (D : RankData m) (n : ℕ) : Set (Wd m) :=
  {a | (List.replicate n a).flatten ∈ D.Rel}

theorem rt_eq : Rt (setData T D).toTower (k+1) = roots D n := by
  unfold Rt roots
  rw [setData_rel_succ]

theorem selected_ih3 (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    (setData T D).toTower.IH3At (k+1) :=
  Selection.next_ih3 _ hn le_rfl (fun _ h => setData_rel_of_le T D h)
    ((setData_rel_succ T D).trans sel)

theorem subword_selected (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hA : A ∈ T.Can k) (hin : U <:+: A) (hq : 40 ≤ q)
    (hu : Fits (roots D n) q U) : Fits (roots D n) (q+40) (T.can k U) := by
  rw [← rt_eq T D] at hu ⊢
  rw [← setData_Can_of_le T D le_rfl] at hA
  rw [← setData_can_of_le T D le_rfl]
  exact subword_fit _ le_rfl (selected_ih3 T D hn sel) hA hin hq hu

/-- The old quotient always maps to the new one. -/
theorem old_subgroup : T.toTower.N k ≤ relN (setData T D).Rel (k+1) := by
  unfold Tower.N relN
  apply Subgroup.normalClosure_mono
  rintro _ ⟨w,⟨j,hj,hw⟩,rfl⟩
  exact ⟨w,⟨j,by omega,by rw [setData_rel_of_le T D hj]; exact hw⟩,rfl⟩

/-- Local output requirements. The kernel test is needed in both
directions. Nonvanishing, in contrast, is only needed on short inputs. -/
structure Choice (cap : ℕ := 62) : Prop where
  selected : D.Rel = Selection.nextRel T k
  range : ∀ W, D.can W ∈ D.Can
  output : ∀ A ∈ D.Can, A ∈ T.Can k ∧ Fits (roots D n) (n+cap) A
  fixes : ∀ A ∈ D.Can, D.can A = A
  small : ∀ A ∈ T.Can k, Fits (roots D n) (n-104) A → D.can A = A
  mirror : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  kernel : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k+1) ↔
    D.can A = D.can B
  nonempty : ∀ A ∈ T.Can k, Fits (roots D n) (n+cap+40) A →
    (∃ X ∈ D.Can, ∃ U, U <:+: X ∧ A = T.can k U) → A ≠ [] → D.can A ≠ []

variable {cap : ℕ}

theorem Choice.ext (h : Choice T D cap) (W : Wd m) :
    D.can W = D.can (T.can k W) :=
  (h.kernel W _).mp (old_subgroup T D (T.toTower.can_equiv le_rfl W))

theorem ih9 (hn : 110 ≤ n) (h : Choice T D cap) (hA : A ∈ D.Can)
    (hin : U <:+: A) (hne : U ≠ []) : FreeGroup.mk U ∉ relN (setData T D).Rel (k+1) := by
  obtain ⟨hA',fit⟩ := h.output _ hA
  have hu := subword_selected T D (by omega) h.selected hA' hin
    (by omega : 40 ≤ n+cap) (fit.infix hin)
  have h0 : ([] : Wd m) ∈ T.Can k := by
    have := T.toTower.can_mem k le_rfl []
    rwa [T.toTower.can_nil (by omega) le_rfl] at this
  have h0' := h.small [] h0 (by
    intro a ha u hx hf
    have := hx.length_le
    rw [List.length_nil] at this
    omega)
  have hne' : T.can k U ≠ [] := by
    intro e
    apply T.ih9 k le_rfl A U hA' hin hne
    have hm := (T.ih8 k le_rfl [] U).mpr
      ((T.toTower.can_nil (by omega) le_rfl).trans e.symm)
    simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using hm
  intro hbad
  apply h.nonempty _ (T.toTower.can_mem k le_rfl U) hu ⟨A,hA,U,hin,rfl⟩ hne'
  rw [← Choice.ext T D h, ← h0']
  exact ((h.kernel [] U).mp (by
    rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul]
    exact hbad)).symm

theorem canonical (hn : 110 ≤ n) (h : Choice T D cap) : Step.Canonical T D := by
  refine ⟨h.selected, Choice.ext T D h,?_,fun _ hA => (h.output _ hA).1,
    ?_,h.fixes,h.mirror,h.kernel,fun _ _ => ih9 T D hn h⟩
  · ext A
    constructor
    · intro ha
      exact ⟨A,(h.output _ ha).1,h.fixes _ ha⟩
    · rintro ⟨B,_,rfl⟩
      exact h.range _
  · intro A hA hb
    have fix : D.can A = A := by
      apply h.small _ hA
      intro a ha u hu hf
      have hlen := hb a u ha hf hu
      rw [Nat.sub_mul]
      omega
    exact fix ▸ h.range A

/-- The one-letter tail estimate. The free side costs at most 10p−1
letters, and the one extra letter is consequently absorbed exactly. -/
theorem tails (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hA : A ∈ T.Can k) (x : Fin m × Bool) :
    ∃ P U V, A = P ++ U ∧ T.can k (A ++ [x]) = P ++ V ∧
      Fits (roots D n) 20 U ∧ Fits (roots D n) 20 V := by
  have h3 := selected_ih3 T D (by omega) sel
  have hx : [x] ∈ T.Can k := T.toTower.mem_can_of_cubeFree (by omega)
    FreeGroup.IsReduced.singleton (Tower.cubeFree_of_length_lt (by simp)) k le_rfl
  have hA' : A ∈ (setData T D).Can k := by rw [setData_Can_of_le T D le_rfl]; exact hA
  have hx' : [x] ∈ (setData T D).Can k := by rw [setData_Can_of_le T D le_rfl]; exact hx
  obtain ⟨P,F,G,H,Q,Z,tri,eA,ex,_,ec⟩ :=
    (setData T D).toTower.ih10_exists le_rfl hA' hx'
  have e := congrArg List.length ex
  simp only [List.length_append,List.length_singleton,FreeGroup.invRev_length] at e
  obtain ⟨fF,_,fH⟩ := (setData T D).toTower.sideFree_zero k h3 _ _ _ tri
  rw [setData_can_of_le T D le_rfl] at ec
  have aux : ∀ Y J, (setData T D).toTower.Free k Y → J.length ≤ 1 →
      Fits (roots D n) 20 (Y ++ J) := by
    intro Y J free len
    rw [← rt_eq T D]
    intro a ha v hv hf
    obtain ⟨v₁,v₂,he,h₁,h₂⟩ := infix_append_split hv
    rw [he] at hf ⊢
    have h₁' := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp free)
      v₁ h₁ (Sec72.fracPower_infix hf List.infix_append_left)
    have h₂' := h₂.length_le
    rw [List.length_append]
    omega
  exact ⟨P,F++Z,H++Q,by rw [eA,List.append_assoc],by rw [ec,List.append_assoc],
    aux _ _ fF (by omega),aux _ _ fH (by omega)⟩

theorem post_fit (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hA : A ∈ T.Can k) (x : Fin m × Bool) (fit : Fits (roots D n) q A) :
    Fits (roots D n) (q+20) (T.can k (A ++ [x])) := by
  obtain ⟨P,U,V,he,hout,_,hv⟩ := tails T D hn sel hA x
  rw [hout]
  rw [he] at fit
  exact (fit.infix List.infix_append_left).append hv

/-- The long prefix survives with the same left context, in the old
canonical word after appending a letter. No maximality is required.
Inserting the inverse power at this anchor gives precisely the old
canonical result for the other endpoint followed by the same letter. -/
theorem transport (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (x : Fin m × Bool) {L u R : Wd m} (ha : a ∈ roots D n)
    (hA : L ++ u ++ R ∈ T.Can k) (hf : FracPower a u)
    (hl : 10*a.length < u.length) :
    ∃ v S, v <+: u ∧ u.length ≤ v.length+10*a.length ∧
      T.can k (L ++ u ++ R ++ [x]) = L ++ v ++ S ∧
      T.can k (L ++ FreeGroup.invRev (List.replicate n a).flatten ++ v ++ S) =
      T.can k (T.can k (L ++ FreeGroup.invRev (List.replicate n a).flatten ++ u ++ R) ++ [x]) := by
  obtain ⟨P,U,V,he,hout,hu,_⟩ := tails T D hn sel hA x
  have keep : ∃ v Q, v <+: u ∧ u.length ≤ v.length+10*a.length ∧ P = L ++ v ++ Q := by
    rcases List.append_eq_append_iff.mp he with ⟨Q,hP,_⟩ | ⟨F,hF,hU⟩
    · exact ⟨u,Q,List.prefix_refl _,by omega,hP⟩
    · rcases List.append_eq_append_iff.mp hF with ⟨v,hP,hu'⟩ | ⟨G,_,hg⟩
      · have hf' : FracPower a F :=
          Sec72.fracPower_infix hf ⟨v,[],by rw [hu',List.append_nil]⟩
        have := hu a ha F ⟨[],R,by rw [hU,List.nil_append]⟩ hf'
        exact ⟨v,[],⟨F,hu'.symm⟩,by rw [hu',List.length_append]; omega,by rw [hP,List.append_nil]⟩
      · have sub : u <:+: U := ⟨G,R,by rw [hU,hg]⟩
        have := hu a ha u sub hf
        omega
  obtain ⟨v,Q,hpre,hv,hP⟩ := keep
  have out : T.can k (L ++ u ++ R ++ [x]) = L ++ v ++ (Q ++ V) := by
    rw [hout,hP,List.append_assoc (L++v)]
  refine ⟨v,Q++V,hpre,hv,out,?_⟩
  have htail : T.toTower.cls k (v ++ (Q ++ V)) = T.toTower.cls k (u ++ (R ++ [x])) := by
    apply mul_left_cancel (a := T.toTower.cls k L)
    rw [← T.toTower.cls_append,← T.toTower.cls_append,← List.append_assoc L v,← out,
      T.toTower.cls_can le_rfl]
    simp only [List.append_assoc]
  rw [T.toTower.can_append_left le_rfl]
  apply (T.toTower.cls_eq_iff le_rfl).mp
  simp only [List.append_assoc]
  rw [T.toTower.cls_append,T.toTower.cls_append _ (FreeGroup.invRev _),htail,
    ← T.toTower.cls_append,← T.toTower.cls_append]

end Burnside253.LocalGeometry
