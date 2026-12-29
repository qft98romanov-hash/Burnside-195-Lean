-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerAdvance
import Burnside253.TrackInitial

/-! Initial states indexed by the actual ordered list of marks.
The one-based geometric labels and the one-based chain positions
share the same zero-based entry of Marks.all. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem initial_band {q : ℕ} (hn : q+144 ≤ n) (sel : D.Rel = Selection.nextRel T k) (hx : Strip T D q W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid227 T (by omega) N p ∅ O ∧
      Coverage (nextRoots T (by omega)) N ∅ O ∧ Index (nextRoots T (by omega)) N p O := by
  let E := nextRoots T (by omega)
  obtain ⟨N,p,O,rfl,ix,_,ord⟩ := Index.make (Anchors.required E W)
  have fit : Fits E.set (n+q) O.w := by
    unfold E
    rw [nextRoots_eq T D (by omega) sel]
    exact hx.2
  have upper (i) (hi : On N i) : 2*(O.s i).width ≤ (n+q)*p i := by
    obtain ⟨u,mem,s,t⟩ := ix.label hi
    rw [s,t]
    exact Marks.mark_fit fit mem
  refine ⟨N,p,O,rfl,⟨ord,hx.1,Reserve.start_band hn ord (fun _ hi => ix.rich hi) ix.safe upper,?_⟩,ix.coverage,ix⟩
  intro D sel i B hi _ step _
  have up := upper i hi
  have := (step.side.cost sel).1
  have bounds := Nat.mul_le_mul_right (p i) hn
  rw [Nat.add_mul] at up bounds
  omega

theorem initial227 (hn : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k) (hx : Strip T D 83 W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid227 T (by omega) N p ∅ O ∧
      Coverage (nextRoots T (by omega)) N ∅ O ∧ Index (nextRoots T (by omega)) N p O :=
  initial_band (q:=83) hn sel hx

end Burnside253.Paths.Track
