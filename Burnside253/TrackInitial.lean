-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackRules
import Burnside253.Anchors

/-! Initial states indexed by the actual ordered list of marks.
The one-based geometric labels and the one-based chain positions
share the same zero-based entry of Marks.all. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem Index.coverage (ix : Index F N p O) : Coverage F N ∅ O := by
  apply Coverage.initial
  intro u hu len
  have full : Anchors.Full F O.w u :=
    Marked.of_long (Square.marked_bar hu) len
  obtain ⟨j,hj,s,_⟩ := ix.locate hu (.inl full)
  exact ⟨j,hj,s⟩

/-- A complete, ordered, and covered initial configuration. The upper
strip bound gives 2w ≤ (n+83)p. For n ≥ 229 this implies w+73p ≤ np,
including the equality case at n = 229. -/
theorem initial (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k) (hx : Strip T D 83 W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid T (by omega) N p ∅ O ∧
      Coverage (nextRoots T (by omega)) N ∅ O ∧ Index (nextRoots T (by omega)) N p O := by
  let E := nextRoots T (by omega)
  obtain ⟨N,p,O,rfl,ix,_,ord⟩ := Index.make (Anchors.required E W)
  have fit : Fits E.set (n+83) O.w := by
    unfold E
    rw [nextRoots_eq T D (by omega) sel]
    exact hx.2
  refine ⟨N,p,O,rfl,?_,ix.coverage,ix⟩
  refine valid_empty (by omega) ord hx.1 (fun _ hi => ix.rich hi) ix.safe ?_
  intro i hi _
  obtain ⟨u,mem,s,t⟩ := ix.label hi
  rw [s,t]
  have w := Marks.mark_fit fit mem
  have h := Nat.mul_le_mul_right u.line.p hn
  rw [Nat.add_mul] at w
  dsimp only [span]
  omega

end Burnside253.Paths.Track
