-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextOneRange

/-! Trimming a single phase of eight or nine strict sites leaves
two central sites. The bar and the step each exceed 63 periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


def marginSize (w d p : ℕ) : ℕ :=
  if 63*p < w ∧ 63*p < d then 31*p else 21*p

namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss


/-- Eight strict sites force both outer margins to contain a block
of 31 periods after alignment. For nine sites one side suffices. -/
theorem eight_nine_aux (il : Index (nextRoots T one) K v Y)
    (large : 53*v t < (Y.s t).width) (stride : 53*v t < W.length) :
    let h := (Y.s t).start-F.length
    let d := F.length+10*W.length-(Y.s u).stop
    let z := W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t)
    (u=t+7 → z ≤ h ∧ z ≤ d) ∧ (u=t+8 → z ≤ h ∨ z ≤ d) := by
  dsimp only
  obtain ⟨_,left,_,right,sum⟩ := ss.margins
  have width := ss.phase_width il
  constructor
  · intro e
    rw [show u-t=7 by omega] at sum
    unfold marginSize
    split <;> omega
  · intro e
    rw [show u-t=8 by omega] at sum
    unfold marginSize
    split <;> omega

theorem eight_nine (il : Index (nextRoots T one) K v Y)
    (large : 73*v t < (Y.s t).width) :
    let h := (Y.s t).start-F.length
    let d := F.length+10*W.length-(Y.s u).stop
    let z := W.length-(Y.s t).width+32*v t
    (u=t+7 → z ≤ h ∧ z ≤ d) ∧ (u=t+8 → z ≤ h ∨ z ≤ d) :=
  by
    dsimp only
    obtain ⟨_,left,_,right,sum⟩ := ss.margins
    have width := ss.phase_width il
    constructor
    · intro e
      rw [show u-t=7 by omega] at sum
      omega
    · intro e
      rw [show u-t=8 by omega] at sum
      omega

/-- Count the surviving consecutive sites after excising two to
four positions from each side, using the four-site margin test. -/
theorem two_central (il : Index (nextRoots T one) K v Y)
    (large : 53*v t < (Y.s t).width) (stride : 53*v t < W.length) (len : t+7 ≤ u) (left right : ℕ)
    (lo : left ≤ 4) (hi : right ≤ 4)
    (l4 : left = 4 → (Y.s t).start-F.length < W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t))
    (r4 : right = 4 → F.length+10*W.length-(Y.s u).stop < W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t)) :
    t + max 2 left + 1 + max 2 right ≤ u := by
  obtain ⟨eight,nine⟩ := ss.eight_nine_aux il large stride
  by_cases a : u=t+7
  · have := eight a
    omega
  by_cases b : u=t+8
  · have := nine b
    omega
  omega

end StrictShift
end Burnside253.Paths.Track
