-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Anchors

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar Label)
variable {m N : ℕ} {O : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}

theorem Index.locate51 (ix : Index F N p O) {u : Label m}
    (hit : u ∈ Marks.all F.family O.w) (big : u.start+51*u.line.p ≤ u.stop) :
    ∃ i, On N i ∧ (O.s i).start = u.start ∧ (O.s i).stop = u.stop ∧ p i = u.line.p := by
  apply ix.locate hit
  left
  apply Marked.of_long (Square.marked_bar hit)
  simp only [Square.span,Marks.Mark.width]
  omega

end Burnside253.Paths.Track
