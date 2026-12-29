-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackCube

/-! The two-coordinate form of the table is a theorem about actual
widths in all states. No choice of tie priorities is assumed. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
open Descending (State SetB)
def Cube.mark {O : Config m} (g : Cube T D hn N p O) (x : State) (i j : ℕ) : Prop :=
  Marked (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) j

namespace Cube
variable {O : Config m} (g : Cube T D hn N p O)

theorem updL (hi : On N i) (l b r u : Bool) :
    Function.update (patch i l b r) (i-1) u = patch i u b r := by
  have := hi.1
  funext j
  by_cases h : j = i-1
  · simp [patch,h,show i-1 ≠ i by omega]
  · simp [patch,h]

theorem updR (i : ℕ) (l b r u : Bool) :
    Function.update (patch i l b r) (i+1) u = patch i l b u := by
  funext j
  by_cases h : j = i+1
  · simp [patch,h,show i+1 ≠ i-1 by omega]
  · simp [patch,h]

theorem base_patch (i : ℕ) : patch i false false false = zero := by
  funext j; simp [patch,zero]

theorem flatL (off : ¬On N (i-1)) (b r : Bool) :
    g.v (patch i false b r) = g.v (patch i true b r) := by
  apply g.agree;intro j hj
  have ne : j ≠ i-1 := by rintro rfl;contradiction
  simp [patch,ne]

theorem flatR (off : ¬On N (i+1)) (l b : Bool) :
    g.v (patch i l b false) = g.v (patch i l b true) := by
  apply g.agree;intro j hj
  have ne : j ≠ i+1 := by rintro rfl;contradiction
  simp [patch,ne]

theorem additive (hi : On N i) (b : Bool) :
    g.w (patch i true b true) i + g.w (patch i false b false) i =
    g.w (patch i true b false) i + g.w (patch i false b true) i := by
  by_cases hl : On N (i-1)
  swap
  · unfold w;rw [g.flatL hl b true,g.flatL hl b false,add_comm]
  by_cases hr : On N (i+1)
  swap
  · unfold w;rw [g.flatR hr true b,g.flatR hr false b]
  have pos := hi.1
  have left (r : Bool) : patch i false b r (i-1) = false := by simp [patch,show i-1 ≠ i by omega]
  have right (l : Bool) : patch i l b false (i+1) = false := by simp [patch,show i+1 ≠ i-1 by omega]
  have l (r : Bool) := g.next hl (left r)
  have r (l : Bool) := g.next hr (right l)
  simp only [updL hi] at l
  simp only [updR] at r
  have f := active_plus hl (left false)
  have e (u : Bool) := active_plus hr (right u)
  simp only [updL hi] at f
  simp only [updR] at e
  have vb := g.valid (patch i true b false)
  have vc := g.valid (patch i false b true)
  have ve := g.valid (patch i true b true)
  rw [f] at vb
  rw [e] at vc
  rw [e,f] at ve
  exact g.rules.cross (g.valid _) vb vc ve (l false) (r false) (r true) (l true)
    hl hr (by simp [left]) (by simp [right]) hi (by omega) (by omega)

open scoped Classical in
noncomputable def entryFrame (i : ℕ) (tie : SetB → SetB → Bool) : Marks.Frame where
  leftSelf := 0
  rightSelf := -(g.w (patch i false true false) i : ℤ)
  leftNeighbour b := if b then
    (g.w (patch i true b false) i : ℤ) - g.w (patch i false b false) i
    else (g.w (patch i false b false) i : ℤ) - g.w (patch i true b false) i
  rightNeighbour b := if b then -(g.w (patch i false b true) i : ℤ)
    else (g.w (patch i false b true) i : ℤ)
  tie := tie
  bonus := decide (n = 195)
  tag l b r := decide (g.mark (patch i l b r) i 87)

theorem frame_width (hi : On N i) (a : Square.Label m) (size : a.width = (O.s i).width)
    (tie : SetB → SetB → Bool) (l b r : Bool) :
    (g.entryFrame i tie).F a l b r = (g.w (patch i l b r) i : ℤ) := by
  have base : g.w (patch i false false false) i = a.width := by
    rw [base_patch,w,g.start,size]
  have u := g.additive hi false
  have v := g.additive hi true
  cases l <;> cases b <;> cases r <;>
    simp only [entryFrame,Marks.Frame.F,Marks.Frame.left,Marks.Frame.right,
      Bool.false_eq_true,↓reduceIte] <;> omega

end Cube
end Burnside253.Paths.Track
