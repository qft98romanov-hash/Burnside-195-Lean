-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted from Burnside253.Limit and BurnsideOdd.Tower.
import Burnside253.Advance.Direct
import BurnsideOdd.TowerLimit

namespace Burnside253.Direct
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n τ : ℕ} (T : TowerFull m n τ 0 ⊤)

/-- A word surviving rank i is retained at rank i+1 whenever every new
root occurs with relative length at most q/2. -/
def Retains (q : ℕ) : Prop :=
  ∀ i A, A ∈ T.Can i →
    (∀ a u, a ∈ Rt T.toTower (i+1) → FracPower a u → u <:+: A →
      2*u.length ≤ q*a.length) → A ∈ T.Can (i+1)

theorem ordinary (hn : 12*τ+5 ≤ n) : Retains T (2*τ+1) := by
  intro i A hA bd
  apply T.ih4 i le_top _ hA
  intro a u ha hu h
  have b := bd a u ha hu h
  have z := Nat.mul_le_mul_right a.length hn
  have e : (12*τ+5)*a.length = (2*τ+1)*a.length + (10*τ+4)*a.length := by ring
  omega

variable {T} (keep : Retains T (2*τ+1)) (ht : 3 ≤ τ)
include keep ht
theorem of_cubeFree {A : Wd m} (hr : FreeGroup.IsReduced A) (hc : CubeFree A)
    (i : ℕ) : A ∈ T.Can i := by
  induction i with
  | zero =>
    rw [T.ih1_zero]
    exact ⟨A, by rw [T.can_zero, hr.reduce_eq]⟩
  | succ i ih =>
    apply keep i A ih
    intro a u ha hf hu
    have hp := (rt_prim T.toTower (T.toTower.ih3At (by omega : 1 ≤ i+1) le_top) _ ha).length_pos
    by_contra! bad
    have := Nat.mul_le_mul_right a.length (show 6 ≤ 2*τ+1 by omega)
    obtain ⟨d, hd, hd3⟩ := Tower.fracPower_cube hp hf (by omega)
    exact hc d hd (hd3.trans hu)

omit keep ht in
theorem large_roots (T : TowerFull m n τ 0 ⊤) (L : ℕ) :
    ∃ r, ∀ j, r ≤ j → ∀ a ∈ Rt T.toTower (j+1), L < a.length := by
  obtain ⟨r, hr⟩ := S8b.exists_bound (List.finite_length_le (Fin m × Bool) L)
    (fun b k => ∀ j, (List.replicate n b).flatten ∈ T.Rel j → j ≤ k)
    (by
      intro b _
      by_cases h : ∃ j₀, (List.replicate n b).flatten ∈ T.Rel j₀
      · obtain ⟨j₀, hj₀⟩ := h
        refine ⟨j₀, fun j hj => ?_⟩
        by_contra hlt
        exact Set.disjoint_left.mp (T.ih3_disj j j₀ le_top le_top (by omega)) hj hj₀
      · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩)
  refine ⟨r, fun j hj a ha => ?_⟩
  by_contra! hs
  obtain ⟨k,hk,h⟩ := hr a hs
  have := h (j+1) ha
  omega

/- The two fixed outer words eventually have total length below half a
period of any new root. The triangle contributes fewer than τ periods. -/
omit ht in
theorem stable_product {A B : Wd m} (hA : ∀ i, A ∈ T.Can i) (hB : ∀ i, B ∈ T.Can i) :
    ∃ r, T.toTower.Stable (A ++ B) r := by
  obtain ⟨r,hr⟩ := large_roots T (2*(A.length+B.length))
  refine ⟨r, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have h3 := T.toTower.ih3At (by omega : 1 ≤ j+1) le_top
    obtain ⟨L,D₁,D₂,D₃,R,Z,tri,hX,hY,-,h⟩ :=
      T.toTower.ih10_exists (rk_top j) (hA j) (hB j)
    have f := (T.toTower.sideFree_zero j h3 _ _ _ tri).2.2
    have mem : T.can j (A ++ B) ∈ T.Can (j+1) := by
      apply keep j _ (T.toTower.can_mem j le_top _)
      intro a u ha hu sub
      have big := hr j hj a ha
      rw [h] at sub
      have bD := Sec72.Free.bnd (rt_rot T.toTower h3) ha ((tfree_iff T.toTower j D₃).mp f)
      have l : L.length ≤ A.length := by rw [hX]; simp
      have t : R.length ≤ B.length := by rw [hY]; simp; omega
      obtain ⟨U,V,e,p,q⟩ := infix_append_split sub
      obtain ⟨X,Y,e',p',q'⟩ := infix_append_split p
      have uY : Y <:+: u := by rw [e,e']; exact ⟨X,V,rfl⟩
      have by' := bD Y q' (S44.frac_infix hu uY)
      have eq : (2*τ+1)*a.length = 2*(τ*a.length)+a.length := by ring
      have := p'.length_le
      have := q.length_le
      rw [e,e',List.length_append,List.length_append]
      omega
    rw [T.can_succ j le_top, T.ih6 (j+1) le_top _ mem, ih]

theorem stabilize :
    ∀ A : Wd m, ∃ r, T.toTower.Stable A r := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    refine ⟨0, T.toTower.stable_of_can_mem (fun i => ?_)⟩
    rw [T.can_zero, FreeGroup.IsReduced.nil.reduce_eq]
    exact of_cubeFree keep ht FreeGroup.IsReduced.nil
      (Tower.cubeFree_of_length_lt (by simp)) i
  | append_singleton A x ih =>
    obtain ⟨s, hs⟩ := ih
    have hA1 := T.toTower.stable_mem hs
    have hx : ∀ i, [x] ∈ T.Can i := fun i =>
      of_cubeFree keep ht FreeGroup.IsReduced.singleton (Tower.cubeFree_of_length_lt (by simp))
        i
    obtain ⟨r₀, hr₀⟩ := stable_product keep hA1 hx
    have key : ∀ i, s ≤ i → T.can i (A ++ [x]) = T.can i (T.can s A ++ [x]) := by
      intro i hi
      rw [← T.toTower.can_append_left (rk_top i) A [x], hs i hi]
    refine ⟨max r₀ s, ?_⟩
    intro i hi
    rw [key i (by omega), key (max r₀ s) (Nat.le_max_right _ _), hr₀ i (by omega),
      hr₀ (max r₀ s) (Nat.le_max_left _ _)]

variable (hn : 1 ≤ n)
include hn

theorem closure (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) : T.toTower.Prop86 := by
  intro g
  obtain ⟨i,hi⟩ := stabilize keep ht (List.replicate (2*τ+1) g.toWord).flatten
  simpa only [FreeGroup.mk_toWord] using power T (by omega) hn hspec g.toWord i (T.toTower.stable_mem hi)

set_option maxRecDepth 4096 in
/-- Equality (17.J), both inclusions. -/
theorem kernel_union (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) :
    T.toTower.K = Subgroup.normalClosure (powers m n) := by
  apply le_antisymm
  · rintro g ⟨j,hg⟩
    change g ∈ relN T.Rel j at hg
    suffices hle : relN T.Rel j ≤ Subgroup.normalClosure (powers m n) from hle hg
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨w,⟨k,_,hw⟩,rfl⟩
    cases k with
    | zero =>
      rw [T.ih3_zero] at hw
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact one_mem _
    | succ k =>
      obtain ⟨a,_,_,rfl⟩ := T.ih3_pow _ le_top (by omega) _ hw
      exact Subgroup.subset_normalClosure ⟨_, Tower.mk_flatten_replicate n a⟩
  · apply Subgroup.normalClosure_le_normal
    intro g hg
    obtain ⟨w,hw⟩ := (show ∃ w : FreeGroup (Fin m), g = w ^ n from hg)
    rw [hw]
    exact closure keep ht hn hspec w

open Tower in
theorem infinite (hm : 2 ≤ m) (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) :
    Infinite (Burnside m n) := by
  apply Infinite.of_injective
    (fun k : ℕ => (QuotientGroup.mk (FreeGroup.mk (posWord (m := m) hm (tmWord k))) :
      Burnside m n))
  intro k l h
  have h1 : (FreeGroup.mk (posWord (m := m) hm (tmWord k)))⁻¹ *
      FreeGroup.mk (posWord (m := m) hm (tmWord l)) ∈ Subgroup.normalClosure (powers m n) :=
    QuotientGroup.eq.mp h
  have hle : Subgroup.normalClosure (powers m n) ≤ T.toTower.K := by
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨x, rfl⟩
    exact closure keep ht hn hspec x
  obtain ⟨r, hr⟩ := hle h1
  have h2 := (T.ih8 r le_top _ _).mp hr
  have hk := of_cubeFree keep ht (posWord_isReduced hm (tmWord k))
    (posWord_cubeFree hm (tmWord_cubeFree k)) r
  have hl := of_cubeFree keep ht (posWord_isReduced hm (tmWord l))
    (posWord_cubeFree hm (tmWord_cubeFree l)) r
  rw [T.ih6 r le_top _ hk, T.ih6 r le_top _ hl] at h2
  have h3 := posWord_injective hm h2
  have h4 := congrArg List.length h3
  simpa [tmWord_length] using h4


omit keep hn in
theorem infinite_of_tower (T : TowerFull m n τ 0 ⊤) (low : 12*τ+5 ≤ n) (hm : 2 ≤ m)
    (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) : Infinite (Burnside m n) :=
  infinite (ordinary T low) ht (by omega) hm hspec

end Burnside253.Direct

namespace Burnside253.Direct
open BurnsideOdd

/-- The initial condition used by the preferred representatives of the
original construction. No existence of such a tower is asserted here. -/
theorem of_short {m n τ : ℕ} (T : TowerFull m n τ 0 ⊤) (ht : 3 ≤ τ)
    (low : 2*τ+45 ≤ n) (hm : 2 ≤ m)
    (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (short : Retains T (n-44)) :
    Infinite (Burnside m n) := by
  apply infinite (T:=T) _ ht (by omega) hm hspec
  intro i A hA bd
  apply short i A hA
  intro a u ha hf hu
  exact (bd a u ha hf hu).trans (Nat.mul_le_mul_right _ (by omega))

theorem at99 (T : TowerFull 2 99 10 0 ⊤)
    (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (keep : Retains T 21) :
    Infinite (Burnside 2 99) := infinite keep (by decide) (by decide) (by decide) hspec

theorem at65 (T : TowerFull 2 65 10 0 ⊤)
    (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (keep : Retains T 21) :
    Infinite (Burnside 2 65) := infinite keep (by decide) (by decide) (by decide) hspec

#print axioms Burnside253.Direct.infinite_of_tower
#print axioms Burnside253.Direct.kernel_union
#print axioms Burnside253.Direct.of_short
#print axioms Burnside253.Direct.at99
#print axioms Burnside253.Direct.at65
end Burnside253.Direct
