-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Advance.Normal
import Burnside253.FastProduct

namespace Burnside253.Direct
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.Ind LocalGeometry Paths.Hub
variable {n : ℕ} {T : TowerFull 2 n 10 0 ⊤} {A B : Wd 2}

theorem tower_ball (n : ℕ) (hn : 195 ≤ n) (ho : n%2=1) (h195 : n=195) (res : ReducedStep n) :
    ∃ T : TowerFull 2 n 10 0 ⊤, (∀ r, r ≠ 2 → T.toTower.RelSpecAt r) ∧
      Retains T (n-44) ∧ ∀ A, A ∈ T.Can 1 ↔ First.NF n A :=
  tower_nf hn ho h195 res (fun j _ hs => product_fast hn ho hs (Nat.succ_pos j))

theorem nonconstant (hn : 2 ≤ n) (spec : T.toTower.RelSpecAt 1)
    {i : ℕ} (hi : 1 < i) {a : Wd 2} (ha : a ∈ Rt T.toTower i) (pos : 0 < a.length) :
    2 ≤ a.length := by
  by_contra! small
  have len : a.length = 1 := by omega
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp len
  have h1 : (List.replicate n [c]).flatten ∈ T.Rel 1 := by
    rw [(spec.1 rfl)]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,← List.replicate_add]
    exact First.isReduced_rep _ _
  have lim := (T.ih5 1 i le_top [c] [c] _ le_rfl hi.le h1 ha
    (List.prefix_refl _) (List.prefix_refl _)).1 hi
  rw [length_flatten_replicate,List.length_singleton] at lim
  omega

theorem ball_canonical (hn : 195 ≤ n) (spec : T.toTower.RelSpecAt 1)
    (ret : Retains T (n-44)) (nf : ∀ A, A ∈ T.Can 1 ↔ First.NF n A)
    (hA : First.NF n A) (small : A.length ≤ n-44) (i : ℕ) : A ∈ T.Can i := by
  induction i with
  | zero =>
    rw [T.ih1_zero]
    exact ⟨A,by rw [T.can_zero,hA.1.reduce_eq]⟩
  | succ i ih =>
    by_cases z : i=0
    · subst i; exact (nf _).mpr hA
    apply ret i A ih
    intro a u ha fr sub
    by_cases hz : a.length = 0
    · obtain ⟨j,h⟩ := fr
      have le := h.length_le
      rw [length_flatten_replicate,hz,Nat.mul_zero] at le
      rw [hz];omega
    have le := nonconstant (i:=i+1) (by omega) spec (by omega) ha (by omega)
    have := Nat.mul_le_mul_left (n-44) le
    have := sub.length_le
    omega

theorem normal_ball (n : ℕ) (hn : 195 ≤ n) (ho : n%2=1) (h195 : n=195) (res : ReducedStep n) :
    Set.InjOn (Binary.image n) {w : Wd 2 | First.NF n w ∧ w.length ≤ n-44} := by
  obtain ⟨T,spec,ret,nf⟩ := tower_ball n hn ho h195 res
  rintro u ⟨hu,fu⟩ v ⟨hv,fv⟩ eq
  have h : (FreeGroup.mk u)⁻¹ * FreeGroup.mk v ∈ Subgroup.normalClosure (powers 2 n) :=
    QuotientGroup.eq.mp eq
  rw [← Direct.kernel_union (ordinary T (by omega)) (by decide) (by omega) spec] at h
  obtain ⟨r,hr⟩ := h
  have e := (T.ih8 r le_top u v).mp hr
  rwa [T.ih6 r le_top _ (ball_canonical hn (spec 1 (by decide)) ret nf hu fu r),
    T.ih6 r le_top _ (ball_canonical hn (spec 1 (by decide)) ret nf hv fv r)] at e

theorem reduced_ball (n : ℕ) (hn : 195 ≤ n) (ho : n%2=1) (h195 : n=195) (res : ReducedStep n) :
    Set.InjOn (Binary.image n) {w : Wd 2 | FreeGroup.IsReduced w ∧ 2*w.length < n} := by
  apply (normal_ball n hn ho h195 res).mono
  rintro w ⟨red,lt⟩
  refine ⟨⟨red,?_⟩,by omega⟩
  intro c j hj
  have := hj.length_le
  rw [List.length_replicate] at this
  omega

theorem separation75 (res : ReducedStep 195) :
    Set.InjOn (Binary.image 195) {w : Wd 2 | FreeGroup.IsReduced w ∧ Avoids 75 w} := by
  obtain ⟨T,spec,ret,_⟩ := tower_ball 195 le_rfl (by decide) rfl res
  exact separate (by decide) ret spec (by decide)

#print axioms separation75
#print axioms normal_ball
#print axioms reduced_ball
end Burnside253.Direct
