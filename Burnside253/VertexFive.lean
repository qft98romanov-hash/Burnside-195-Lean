-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexSolve

/-! Five nonzero local comparisons suffice. The untouched width comes
from the initial list. The two widths with both neighbours turned are
determined by the additive identity for a cube. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72c LocalGeometry
open FreeGroup (invRev)
open Descending (Chain entry)
open Cube (patch)
variable {m n k N i j j' r q K u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {L a U : Wd m}
    {A : Chain} {S : Set (Wd m)} {g : Cube T D hn N p O}

/-- The middle turn alone and either neighbour with either middle bit. -/
def FiveAt (g : Cube T D hn N p O) (j j' : ℕ) : Prop :=
  g.w (patch j false true false) j = g.w (patch j' false true false) j' ∧
  (∀ b, g.w (patch j true b false) j = g.w (patch j' true b false) j') ∧
   ∀ b, g.w (patch j false b true) j = g.w (patch j' false b true) j'

/-- The only local comparisons needed at interior sites for the
23-copy argument. -/
def Five (g : Cube T D hn N p O) (A : Chain) (L a : Wd m) (q K : ℕ) : Prop :=
  ∀ i r, LongList N O p i r L a q K 19 →
    ∀ t, i < t → t < i+19*r → FiveAt g t (t+r) ∧ (entry A t).tie = (entry A (t+r)).tie

/-- Reconstruct the three missing widths from the initial width and
additivity. This comparison does not refer to the chain or the priorities. -/
theorem FiveAt.full (h : FiveAt g j j') (hj : On N j) (hj' : On N j')
    (width : (O.s j).width = (O.s j').width) (l b d : Bool) :
    g.w (patch j l b d) j = g.w (patch j' l b d) j' := by
  have center (v : Bool) : g.w (patch j false v false) j = g.w (patch j' false v false) j' := by
    cases v with
    | false => rw [Cube.base_patch,Cube.base_patch,Cube.w,Cube.w,g.start,width]
    | true => exact h.1
  cases l <;> cases d
  · exact center b
  · exact h.2.2 b
  · exact h.2.1 b
  · have add := g.additive hj b
    rw [center b,h.2.1 b,h.2.2 b] at add
    exact Nat.add_right_cancel (add.trans (g.additive hj' b).symm)

end Burnside253.Paths.Track
