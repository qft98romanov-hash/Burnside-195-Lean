-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriorityCut

/-! Three symmetries of the two-row comparison. -/
namespace Burnside253.Priority
open BurnsideOdd
variable {m : ℕ} {a : Wd m} {n : ℕ} {N : ℤ} (code : Wd m → ℕ)

theorem score_shift (a : Wd m) (N z o : ℤ) :
    score code (phase a o) N (z-2*o) = score code a N z := by
  rw [score,score,move_f,show z-2*o+N=z+N-2*o by omega,move_b]

theorem winner_shift (a : Wd m) (N z o : ℤ) :
    winner code (phase a o) N (z-2*o) = winner code a N z := by
  rw [winner,winner,score_shift,show z-2*o+N=z+N-2*o by omega,score_shift]

theorem score_period (h : N = (n:ℤ)*a.length) (z : ℤ) :
    score code a N (z+2*N) = score code a N z := by
  rw [score,score,periodic_f a z h,show z+2*N+N=z+N+2*N by omega,periodic_b a _ h]

theorem winner_period (h : N = (n:ℤ)*a.length) (z : ℤ) :
    winner code a N (z+2*N) = winner code a N z := by
  rw [winner,winner,score_period code h,show z+2*N+N=z+N+2*N by omega,score_period code h]

theorem score_flip (h : N = (n:ℤ)*a.length) (z o : ℤ) :
    score code (flipAt a o) N (2*o-z) = score code a N (z+N) := by
  have e := periodic_f a (z-N) h
  rw [show z-N+2*N=z+N by omega] at e
  rw [score,score,flip_f,show 2*o-z+N=2*o-(z-N) by omega,flip_b,← e,
    show z+N+N=z+2*N by omega,periodic_b a _ h,min_comm]

theorem winner_flip (inj : Function.Injective code) (ha : Primitive a) (hc : CycRed a)
    (p : 2 ≤ a.length) (odd : n%2 = 1) (h : N = (n:ℤ)*a.length) (z o : ℤ) :
    winner code (flipAt a o) N (2*o-z) = !(winner code a N z) := by
  rw [winner,winner,score_flip code h,show 2*o-z+N=2*o-(z-N) by omega,score_flip code h,
    sub_add_cancel]
  have ne := separate code inj ha hc p odd h z
  rcases ne.lt_or_gt with lt|gt
  · simp [lt,lt.not_gt]
  · simp [gt,gt.not_gt]

theorem winner_inverse (h : N = (n:ℤ)*a.length) (z o : ℤ) :
    winner code (flipAt a o) N (2*o-N-z) = winner code a N z := by
  rw [winner,winner,show 2*o-N-z=2*o-(z+N) by omega,
    show 2*o-(z+N)+N=2*o-z by omega,score_flip code h,score_flip code h,
    show z+N+N=z+2*N by omega,score_period code h]

end Burnside253.Priority
