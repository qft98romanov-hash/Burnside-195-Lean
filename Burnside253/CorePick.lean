-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Register49
import Burnside253.CornerInitial
import Burnside253.FlexInit
import Burnside253.TrackInitial

/-! Initial states indexed by the actual ordered list of marks.
The one-based geometric labels and the one-based chain positions
share the same zero-based entry of Marks.all. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem initial_policy {hn : 1 ≤ n} (lb : 144 ≤ n) (hx : Flexible T hn W)
    {choose : Label m → Prop} (policy : Anchors.Policy (nextRoots T hn) W choose) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid T hn N p ∅ O ∧
      ∃ ix : Index (nextRoots T hn) N p O, ix.Chosen choose := by
  obtain ⟨N,p,O,rfl,ix,chosen,ord⟩ := Index.make policy
  have low (i) (hi : On N i) := ix.width_lower hi
  have qualify (i : ℕ) (hi : On N i) : Qualified T hn O.w (p i) (O.s i) :=
    hx.qualified lb ix ord i hi
  refine ⟨N,p,O,rfl,⟨ord,hx.1,fun j hj => le_trans (low j hj) (Nat.le_add_right _ _),
    by simp,?_,?_,hx.future lb ix ord,fun _ => qualify,?_⟩,ix,chosen⟩
  · intro i hi _
    exact le_trans (qualify i hi).upper (Nat.le_add_right _ _)
  · intro i hi _ long
    exact le_trans ((qualify i hi).long long) (Nat.le_add_right _ _)
  · constructor
    · intro i hi
      simpa [debt] using low i hi
    · intro i hi _
      by_cases std : (O.s i).width + 72*p i ≤ n*p i
      · omega
      have sm := (qualify i hi).small ix ord hi std
      have := (qualify i hi).upper
      unfold allowance
      rw [ite_eq_left sm]
      omega
    · exact fun j hj => ord.start_room hj (ix.rich hj) (ix.safe j hj)
    · intro i hi _ F ord'
      exact (ord.start_stamp hi (ix.rich hi) (ix.safe i hi)).reroot (ord'.bar i hi)
    · simp

theorem initial_core {hn : 1 ≤ n} (lb : 144 ≤ n) (hx : Flexible T hn W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid T hn N p ∅ O ∧
      ∃ ix : Index (nextRoots T hn) N p O, ix.Core := by
  obtain ⟨N,p,O,rfl,v,ix,chosen⟩ := initial_policy lb hx (Anchors.required _ _)
  exact ⟨N,p,O,rfl,v,ix,chosen.core⟩

end Burnside253.Paths.Track
