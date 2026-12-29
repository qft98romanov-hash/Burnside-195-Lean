-- Adapted from Burnside367.Global and M. Matveeva's Final5, Dec 2026.
-- GPL-3.0-only. The invariant need hold only on the chosen sequence.
import Burnside253.Extend
import Burnside253.Seed

namespace Burnside253
open BurnsideOdd BurnsideOdd.Ind Step

abbrev Invariant (n : ℕ) := ∀ j : ℕ, TowerFull 2 n 10 0 (j : ℕ∞) → Prop
variable {n w d : ℕ} (p : Parameters n w d) (I : Invariant n)

abbrev Good (k : ℕ) :=
  {T : TowerFull 2 n 10 0 ((k+1 : ℕ) : ℕ∞) // Selection.UpTo T (k+1) ∧ I (k+1) T}

/-- The open existence problem at a finite stage. -/
def Next (p : Parameters n w d) (I : Invariant n) : Prop :=
  ∀ k (s : Good I k), ∃ (D : RankData 2) (H : Input s.1 D w),
    I (k+1+1) (finish p s.1 s.2.1 D H)

theorem extend_stage (k : ℕ) (s : Good I k) (h : Next p I) :
    ∃ u : Good I (k+1), u.1.ExtendsBelow s.1 (k+1+1) := by
  obtain ⟨D,H,h'⟩ := h k s
  exact ⟨⟨_,finish_spec p s.1 s.2.1 D H (by omega),h'⟩,finish_extends p s.1 s.2.1 D H⟩

variable (first : Good I 0) (H : Next p I)

noncomputable def stages : (k : ℕ) → Good I k
  | 0 => first
  | k+1 => (extend_stage p I k (stages k) H).choose


theorem coherent : ∀ k j, j ≤ k →
    (stages p I first H k).1.ExtendsBelow (stages p I first H j).1 (j+1+1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact TowerFull.ExtendsBelow.refl _ _
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · have h1 := TowerFull.ExtendsBelow.trans
        (extend_stage p I k (stages p I first H k) H).choose_spec (ih j (by omega))
      rw [show min (k+1+1) (j+1+1) = j+1+1 by omega] at h1
      exact h1
    · obtain rfl : j = k + 1 := by omega
      exact TowerFull.ExtendsBelow.refl _ _

noncomputable def limitTower : TowerFull 2 n 10 0 ⊤ :=
  build ⊤ (fun i => (stages p I first H i).1.Rel i) (fun i => (stages p I first H i).1.Can i)
    (fun i => (stages p I first H i).1.can i) (fun i => (stages p I first H i).1.dec i)
    (fun k _ => (stages p I first H k).1.restrict (rk_pred le_rfl))
    (fun k _ j hj => (coherent p I first H k j hj).rel_eq (by omega))
    (fun k _ j hj => (coherent p I first H k j hj).can_set_eq (by omega))
    (fun k _ j hj => (coherent p I first H k j hj).can_eq (by omega))
    (fun k _ j hj => (coherent p I first H k j hj).dec_eq (by omega))

theorem limit_extends (k : ℕ) :
    (limitTower p I first H).ExtendsBelow (stages p I first H k).1 (k+1) := by
  intro j hj
  have h := coherent p I first H k j (by omega) j (by omega)
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem limit_spec (r : ℕ) (hne : r ≠ 2) :
    (limitTower p I first H).toTower.RelSpecAt r :=
  ((limit_extends p I first H r).relSpecAt_iff (Nat.lt_succ_self r)).mpr
    (Selection.UpTo.compatible (le_trans (by decide) p.lower) le_rfl
      (stages p I first H r).2.1 (Nat.le_succ _) hne)

theorem infinite_of_next (seed : Good I 0) (step : Next p I) : Infinite (Burnside 2 n) :=
  infinite_of_tower (limitTower p I seed step) (le_trans (by decide) p.lower) (by decide) (limit_spec p I seed step)

/-- A simpler sufficient condition, without extra invariants. -/
def Local (n w : ℕ) : Prop :=
  ∀ (k : ℕ) (T : TowerFull 2 n 10 0 ((k+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (k+1) → ∃ D, Input T D w

include p in
theorem infinite_of_local (ho : n % 2 = 1) (h : Local n w) : Infinite (Burnside 2 n) := by
  obtain ⟨T,ht⟩ := First.exists_one n (le_trans (by decide) p.lower) ho
  have hst : Selection.UpTo T 1 :=
    ⟨fun _ => ht 1 le_rfl, fun j hj h => False.elim (by omega)⟩
  apply infinite_of_next p (fun _ _ => True) ⟨T,hst,trivial⟩
  intro k s
  obtain ⟨D,hD⟩ := h k s.1 s.2.1
  exact ⟨D,hD,trivial⟩

theorem at253 (h : Local 253 168) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 253}) :=
  infinite_of_local (d := 85) (by constructor <;> decide) (by decide) h

theorem at251 (h : Local 251 167) : Infinite (Burnside 2 251) :=
  infinite_of_local (d := 84) (by constructor <;> decide) (by decide) h

theorem at249 (h : Local 249 166) : Infinite (Burnside 2 249) :=
  infinite_of_local (d := 83) (by constructor <;> decide) (by decide) h

theorem odd_family (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Local n ((n+83)/2)) : Infinite (Burnside 2 n) :=
  infinite_of_local (d := (n-83)/2) (by constructor <;> omega) ho h

end Burnside253

