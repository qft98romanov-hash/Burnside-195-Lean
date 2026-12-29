import Burnside253.SideFaceMirror
import Burnside253.ClearCellsTerminal
-- SPDX-License-Identifier: GPL-3.0-only

/-! The terminal marker grid admits the same two-sided alignment as
the rigid grid. A mark strictly between the two outer guards supplies
the old-class splice. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State)
open Windows.Terminal (grid)
open Square (Bar Span)
variable {m n k N i j r s c d z f π l u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {P Q a F G W Z : Wd m}

/-- If the left image reaches the window, it supplies the entire visible
flank. The first cut of an invisible flank is the window boundary. -/
theorem LeftFace.flank (face : LeftFace T one O Y z f c π d)
    (bar : Bar (nextRoots T one) Y.w u (Y.s z)) (start : (Y.s z).start ≤ l) :
    Outer (nextRoots T one) Y.w l (max l f) ∧
    Geometry.Side (nextRoots T one).family Y.w (max l f) (max l c) := by
  constructor
  · by_cases vis : l ≤ f
    · obtain ⟨_,y,cy,_,rd⟩ := bar
      rw [max_eq_right vis]
      exact .inl ⟨y,cy,rd.restrict start vis face.stop⟩
    rw [max_eq_left (not_le.mp vis).le]
    exact Outer.empty _ _ _
  · intro y cy a b lo hi
    have := y.pos
    exact face.output y cy a b (by omega) (by omega)

namespace Cube
variable (g : Cube T D one N p O) (ha : NewFree T W) (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) (mark : CyclicMark T one W a P Q i)
include g ha eq none mark

theorem terminal_strong :
    let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
    ∃ j r s, j ≤ N ∧ r+5 < H.size ∧
      F.length ≤ H.lo r ∧ H.hi (r+5) ≤ F.length+10*W.length ∧
      H.hi r ≤ H.lo (r+5) ∧
      (∀ t ∈ active N x, t ≤ j → ((g.v x).s t).stop ≤ H.lo r) ∧
      (∀ t ∈ active N x, j < t → H.hi (r+5) ≤ ((g.v x).s t).start) ∧
      StrongCopy g x j (H.hi r) (H.lo (r+5)-H.hi r) s ∧
      4 ≤ H.whole (H.hi r) (H.lo (r+5)) := by
  let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
  obtain ⟨j,r,_,hj,fit,lo,hi,ord,left,right,_,num⟩ :=
    g.terminal_indices ha eq none mark (mark.leftOK ha.1 eq) (mark.rightOK ha.1 eq)
  change H.hi (r+5) ≤ F.length+10*W.length at hi
  change H.hi r ≤ H.lo (r+5) at ord
  have first := next_cell H r
  have mid : H.hi (r+1) ≤ H.lo (r+2) := next_cell H (r+1)
  have mid' : H.hi (r+2) ≤ H.lo (r+3) := next_cell H (r+2)
  have mid'' : H.hi (r+3) ≤ H.lo (r+4) := next_cell H (r+3)
  have last : H.hi (r+4) ≤ H.lo (r+5) := next_cell H (r+4)
  have w0 : H.lo r+10*a.length ≤ H.hi r := Nat.add_le_add_left mark.start _
  have w1 : H.lo (r+1) ≤ H.hi (r+1) := Nat.le_add_right _ _
  have w2 : H.lo (r+2)+10*a.length ≤ H.hi (r+2) := Nat.add_le_add_left mark.start _
  have w3 : H.lo (r+3) ≤ H.hi (r+3) := Nat.le_add_right _ _
  have w4 : H.lo (r+4) ≤ H.hi (r+4) := Nat.le_add_right _ _
  have w5 : H.lo (r+5)+10*a.length ≤ H.hi (r+5) := Nat.add_le_add_left mark.start _
  have gate (k : ℕ) (le : H.hi k ≤ F.length+10*W.length) :
      ClearGate (nextRoots T one) (g.v x).w (H.lo k) (H.lo k+10*a.length) :=
    mark.mark_gate (r:=k) eq le
  obtain ⟨s,cp⟩ := g.strong_copy (w:=H.lo (r+5)-(H.lo r+10*a.length))
    (d:=H.lo (r+5)+10*a.length) hj (gate r (by omega)) (gate (r+2) (by omega))
    (by rw [Nat.add_sub_of_le (by omega)];exact gate (r+5) hi) (by omega) (by omega)
    left (fun t ht jt => w5.trans (right _ ht jt))
  exact ⟨j,r,_,hj,fit,lo,hi,ord,left,right,
    cp.trim (a:=H.hi r) (b:=H.lo (r+5)-H.hi r) w0 (by omega),num⟩

end Cube
end Burnside253.Paths.Track
