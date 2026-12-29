-- SPDX-License-Identifier: GPL-3.0-only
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

theorem initial_flexible {hn : 1 ≤ n} (lb : 144 ≤ n) (hx : Flexible T hn W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid T hn N p ∅ O ∧
      Index (nextRoots T hn) N p O := by
  let E := nextRoots T hn
  obtain ⟨N,p,O,rfl,ix,_,ord⟩ := Index.make (Anchors.required E W)
  have low (i) (hi : On N i) := ix.width_lower hi
  have qualify (i : ℕ) (hi : On N i) : Qualified T hn O.w (p i) (O.s i) :=
    hx.qualified lb ix ord i hi
  refine ⟨N,p,O,rfl,⟨ord,hx.1,fun j hj => le_trans (low j hj) (Nat.le_add_right _ _),
    by simp,?_,?_,hx.future lb ix ord,fun _ => qualify,?_⟩,ix⟩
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
      rw [if_pos sm]
      omega
    · exact fun j hj => ord.start_room hj (ix.rich hj) (ix.safe j hj)
    · intro i hi _ F ord'
      exact (ord.start_stamp hi (ix.rich hi) (ix.safe i hi)).reroot (ord'.bar i hi)
    · simp

end Burnside253.Paths.Track
