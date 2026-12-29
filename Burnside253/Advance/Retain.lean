-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted from Burnside253.Global, Burnside253.Words201 and Burnside253.Seed.
import Burnside253.Advance.Uniform
import Burnside253.Words201
import Burnside253.HubRank

namespace Burnside253.Direct
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.Ind LocalGeometry
variable {m n i τ k w d q : ℕ} {R : ℕ∞}

def Last (U : TowerFull m n τ 0 R) (q j : ℕ) : Prop :=
  ∀ i, i+1=j → ∀ A, A ∈ U.Can i → Fits (Rt U.toTower (i+1)) q A → A ∈ U.Can (i+1)

theorem seed {U : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)}
    (hs : U.toTower.RelSpecUpTo 1) (nf : ∀ W, W ∈ U.Can 1 ↔ First.NF n W)
    (hn : q < n) : Last U q 1 := by
  rintro i e A hA h
  have hi : i = 0 := by omega
  subst i
  refine (nf A).mpr ⟨U.toTower.mem_can_isReduced (rk_mono (Nat.zero_le 1) le_rfl) hA,?_⟩
  intro c k hk
  have hr : [c] ∈ Rt U.toTower 1 := by
    change (List.replicate n [c]).flatten ∈ U.Rel 1
    rw [(hs 1 le_rfl).1 rfl]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,←List.replicate_add]
    exact First.isReduced_rep _ _
  have fr : FracPower [c] (List.replicate k c) :=
    ⟨k,by rw [List.flatten_replicate_singleton]⟩
  have b := h _ hr _ hk fr
  simp only [List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] at b
  omega

theorem promote {U : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    (small : ∀ A, Paths.Hub.Short U D A → A ∈ D.Can) :
    Last (setData U D) (n-44) (k+1) := by
  intro i eq
  have : i = k := by omega
  subst i
  rw [rt_eq,setData_Can_succ,setData_Can_of_le U D le_rfl]
  exact fun A hA h => small A ⟨hA,h⟩

theorem last_limit {p : Step.Parameters n w d} {I : Invariant n} (f : Good I 0) (H : Next p I)
    (claim : ∀ k : ℕ, ∀ U : TowerFull 2 n 10 0 (k : ℕ∞), I k U → Last U q k) :
    Retains (limitTower p I f H) q := by
  intro i A hA h
  let u := stages p I f H i
  have e := limit_extends p I f H (i+1)
  have eq := coherent p I f H (i+1) i (by omega : i ≤ i+1)
  have a := (e.can_set_eq (show i < i+1+1 by omega)).trans (eq.can_set_eq (show i < i+1+1 by omega))
  have b := (e.can_set_eq (show i+1 < i+1+1 by omega)).trans (eq.can_set_eq (show i+1 < i+1+1 by omega))
  have c := (e.rel_eq (show i+1 < i+1+1 by omega)).trans (eq.rel_eq (show i+1 < i+1+1 by omega))
  rw [a] at hA
  rw [b]
  apply claim (i+1) u.1 u.2.2 i rfl _ hA
  intro x hx v hv fr
  apply h x v _ fr hv
  change (List.replicate n x).flatten ∈ (limitTower p I f H).Rel (i+1)
  rw [c]
  exact hx

def Avoids (q : ℕ) (w : Wd m) : Prop :=
  ∀ v : Wd m, v ≠ [] → ¬ (List.replicate q v).flatten <:+: w

theorem canonical {T : TowerFull m n τ 0 ⊤} (ret : Retains T q)
    (bound : 2*k ≤ q) {w : Wd m} (hw : FreeGroup.IsReduced w) (free : Avoids k w)
    (i : ℕ) : w ∈ T.Can i := by
  induction i with
  | zero =>
    rw [T.ih1_zero]
    exact ⟨w, by rw [T.can_zero, hw.reduce_eq]⟩
  | succ i ih =>
    apply ret i w ih
    intro a u _ fr sub
    have hi := Nat.mul_le_mul_right a.length bound
    by_cases hz : a.length = 0
    · obtain ⟨j,h⟩ := fr
      have le := h.length_le
      rw [length_flatten_replicate, hz, Nat.mul_zero] at le
      rw [hz]
      omega
    have lt : u.length < k*a.length := by
      by_contra! ge
      have pr := (List.take_prefix (k*a.length) u).isInfix
      have len : (u.take (k*a.length)).length = k*a.length := by
        rw [List.length_take, min_eq_left ge]
      obtain ⟨j,eq⟩ := Sec72.eq_rotate_pow_of_frac (Sec72.fracPower_infix fr pr) len
      have hit := pr.trans sub
      rw [eq] at hit
      exact free (a.rotate j) (by intro h; apply hz; rw [← List.length_rotate (n:=j), h];rfl) hit
    rw [Nat.mul_assoc] at hi
    omega

theorem separate {T : TowerFull 2 n 10 0 ⊤} (hn : 125 ≤ n) (ret : Retains T q)
    (spec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (bound : 2*k ≤ q) :
    Set.InjOn (Binary.image n) {w : Wd 2 | FreeGroup.IsReduced w ∧ Avoids k w} := by
  rintro u ⟨hu,fu⟩ v ⟨hv,fv⟩ eq
  have h : (FreeGroup.mk u)⁻¹ * FreeGroup.mk v ∈ Subgroup.normalClosure (powers 2 n) :=
    QuotientGroup.eq.mp eq
  rw [← Direct.kernel_union (ordinary T (by omega)) (by decide) (by omega) spec] at h
  obtain ⟨r,hr⟩ := h
  have e := (T.ih8 r le_top u v).mp hr
  rwa [T.ih6 r le_top _ (canonical ret bound hu fu r),
    T.ih6 r le_top _ (canonical ret bound hv fv r)] at e

end Burnside253.Direct
