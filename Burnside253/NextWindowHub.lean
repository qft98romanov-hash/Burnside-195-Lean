-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubLarge
import Burnside253.NextWindowMarks
import Burnside253.TailChart

/-! Preservation of the two inherited ends in an actual computation of
a canonical product. The old middle and the prepared seam are separate. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L E R U M V X C : Wd m}

/-- Literal input, output and old-rank data for the last preparation
turn. The empty preparation is distinguished by the first alternative. -/
def Origin (T : TowerFull m n 10 0 (k : ℕ∞)) (L E R U M V : Wd m) : Prop :=
  (U=L ∧ M=E ∧ V=R) ∨
    ∃ P x D y Q a W, P++x <+: L ∧ y++Q <:+ R ∧ 0 < x.length ∧ 0 < y.length ∧
      U <+: P ∧ V <:+ Q ∧ Fits (roots (withRoots T) n) 62 D ∧
      P++(x++D++y)++Q ∈ T.Can k ∧ Selection.Root T k a ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++D++y) Q ∧
      (n-72)*a.length < (x++D++y).length ∧ (x++D++y).length ≤ n*a.length+75*a.length ∧
      TurnCompl n a (x++D++y) W ∧ T.can k (P++W++Q) = U++M++V ∧
      nextClass T (U++M++V) = nextClass T (P++(x++D++y)++Q)

/-- The product geometry available *before* the final cube is solved.
The word C is the result of solving the cube on U ++ M ++ V. -/
structure Prepared (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (L E R U M V C : Wd m) : Prop where
  origin : Origin T L E R U M V
  left : U <+: L
  right : V <:+ R
  seam : Seam (nextRoots T one) U M V
  band : Track.Flexible T one (U++M++V)
  cls : nextClass T (U++M++V) = nextClass T (L++E++R)
  output : Computed T (U++M++V) C
  fixed : C ∈ fixedWords T

end Burnside253.Paths.Hub
