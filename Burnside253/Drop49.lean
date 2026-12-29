-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Back49

/-! An omitted clean 47-period label has width below 51 periods. A
witness on either side makes a whole row strictly shorter than 72. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar)
open Descending (State)
variable {m n k i j N H : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {O Y : Config m} {p q : ℕ → ℕ} {x : State}

namespace Cube
variable (g : Cube T D hn N p O)

theorem change_one (hi : On N i) (ne : i ≠ j) (x : State) (b : Bool) :
    g.w (Function.update x j b) i ≤ g.w x i + 21*p i := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j b) = g.v x := g.agree fun t ht =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    unfold w; rw [eq];omega
  have e := g.pair hj x
  have bound : g.w (Function.update x j false) i ≤ g.w (Function.update x j true) i + 21*p i ∧
      g.w (Function.update x j true) i ≤ g.w (Function.update x j false) i + 21*p i := by
    unfold w
    rcases lt_or_gt_of_ne ne with before|after
    · have f := e.left i hi before
      have a := f.gain
      have l := f.loss
      unfold cost at a l
      split at a <;> split at l <;> omega
    · have f := e.right i hi after
      have a := Front.gain f
      have l := Front.loss f
      simp only [cost,Span.width_reflect] at a l
      split at a <;> split at l <;> omega
  cases bit : x j <;> cases b <;> rw [← bit,Function.update_eq_self] at bound <;>
    try rw [← bit,Function.update_eq_self]
  all_goals omega

theorem blocked_row (mix : PairMix T) (hi : On N i)
    (small : g.w x i < 51*p i)
    (block : Cut49.BlocksLeft (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) ∨
             Cut49.BlocksRight (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i))
    (y : State) (same : y i = x i) : g.w y i < 72*p i := by
  have pos := hi.1
  rcases block with left|right
  · let z := Function.update x (i-1) (y (i-1))
    have bound : g.w z i ≤ g.w x i :=
      g.blocked_bound mix hi (fun _ => left) (fun bad => by omega) (by omega) _
    have rest := g.change_one hi (by omega : i ≠ i+1) z (y (i+1))
    have eq : g.w (Function.update z (i+1) (y (i+1))) i = g.w y i := by
      rw [g.reduce hi _,g.reduce hi y]
      simp only [z,Function.update_self,Function.update_of_ne (show i-1 ≠ i+1 by omega),
        Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i ≠ i-1 by omega),same]
    omega
  · let z := Function.update x (i+1) (y (i+1))
    have bound : g.w z i ≤ g.w x i :=
      g.blocked_bound mix hi (fun bad => by omega) (fun _ => right) (by omega) _
    have rest := g.change_one hi (by omega : i ≠ i-1) z (y (i-1))
    have eq : g.w (Function.update z (i-1) (y (i-1))) i = g.w y i := by
      rw [g.reduce hi _,g.reduce hi y]
      simp only [z,Function.update_self,Function.update_of_ne (show i+1 ≠ i-1 by omega),
        Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i ≠ i-1 by omega),same]
    omega

theorem dropped_row (mix : PairMix T) (hi : On N i)
    (f : Cube T D hn H q Y) (iy : Index (nextRoots T hn) H q Y) (word : (g.v x).w = Y.w)
    (avoid : ∀ j, On H j → (Y.s j).start ≠ ((g.v x).s i).start)
    (mark : Marked (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) 47)
    (y : State) (same : y i = x i) : g.w y i < 72*p i := by
  have ord := (f.valid zero).toOrdered
  rw [f.start] at ord
  obtain ⟨j,gap⟩ := ord.gap avoid
  rw [word] at mark
  obtain ⟨small,heavy⟩ := Cut49.omitted iy gap mark
  rw [← word] at heavy
  exact g.blocked_row mix hi small heavy y same
end Cube
#print axioms Cube.dropped_row
end Burnside253.Paths.Track
