-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriorityPhase

/-! Tie resolution on a circle of n copies of an oriented primitive
word. The order is given by an arbitrary injective natural code. -/
namespace Burnside253.Priority
open BurnsideOdd
open FreeGroup (invRev)
variable {m : ℕ} {a : Wd m} {n : ℕ} {z o N : ℤ}

def forward (a : Wd m) (z : ℤ) := phase a ((z+1)/2)
def backward (a : Wd m) (z : ℤ) := invRev (phase a (z/2))

theorem move_f (a : Wd m) (o z : ℤ) :
    forward (phase a o) (z-2*o) = forward a z := by
  unfold forward
  rw [phase_add,show o+(z-2*o+1)/2=(z+1)/2 by omega]

theorem move_b (a : Wd m) (o z : ℤ) :
    backward (phase a o) (z-2*o) = backward a z := by
  unfold backward
  rw [phase_add,show o+(z-2*o)/2=z/2 by omega]

def flipAt (a : Wd m) (o : ℤ) := invRev (phase a o)

theorem flip_f (a : Wd m) (o z : ℤ) :
    forward (flipAt a o) (2*o-z) = backward a z := by
  unfold forward backward flipAt
  rw [phase_neg,phase_add,show o+ -((2*o-z+1)/2)=z/2 by omega]

theorem flip_b (a : Wd m) (o z : ℤ) :
    backward (flipAt a o) (2*o-z) = forward a z := by
  unfold forward backward flipAt
  rw [phase_neg,FreeGroup.invRev_invRev,phase_add,show o+ -((2*o-z)/2)=(z+1)/2 by omega]

theorem periodic_f (a : Wd m) (z : ℤ) (h : N = (n:ℤ)*a.length) :
    forward a (z+2*N) = forward a z := by
  unfold forward
  apply phase_mod
  rw [show (z+2*N+1)/2 = (z+1)/2+N by omega,h,Int.add_mul_emod_self_right]

theorem periodic_b (a : Wd m) (z : ℤ) (h : N = (n:ℤ)*a.length) :
    backward a (z+2*N) = backward a z := by
  unfold backward
  rw [show (z+2*N)/2=z/2+N by omega,h]
  exact congrArg invRev (phase_mod (Int.add_mul_emod_self_right ..))


theorem no_cross (ha : Primitive a) (hc : CycRed a) (z t : ℤ) :
    forward a z ≠ backward a t :=
  Paths.Hub.rotate_ne_invRev ha hc (((z+1)/2) % (a.length:ℤ)).toNat ((t/2) % (a.length:ℤ)).toNat

theorem distinct_f (ha : Primitive a) (p : 2 ≤ a.length) (odd : n%2 = 1)
    (h : N = (n:ℤ)*a.length) (z : ℤ) : forward a z ≠ forward a (z+N) := by
  intro e
  unfold forward at e
  have t := phase_eq ha e
  exact half_separate (by omega : 2 ≤ (a.length:ℤ)) (by omega : (n:ℤ)%2 = 1)
    (by omega) (by omega) t

theorem distinct_b (ha : Primitive a) (p : 2 ≤ a.length) (odd : n%2 = 1)
    (h : N = (n:ℤ)*a.length) (z : ℤ) : backward a z ≠ backward a (z+N) := by
  intro e
  have e' := congrArg invRev e
  simp only [backward,FreeGroup.invRev_invRev] at e'
  have t := phase_eq ha e'
  exact half_separate (by omega : 2 ≤ (a.length:ℤ)) (by omega : (n:ℤ)%2 = 1)
    (by omega) (by omega) t

variable (code : Wd m → ℕ)

def score (a : Wd m) (N z : ℤ) :=
  min (code (forward a z)) (code (backward a (z+N)))

def winner (a : Wd m) (N z : ℤ) : Bool :=
  decide (score code a N (z+N) < score code a N z)

theorem separate (inj : Function.Injective code) (ha : Primitive a) (hc : CycRed a)
    (p : 2 ≤ a.length) (odd : n%2 = 1)
    (h : N = (n:ℤ)*a.length) (z : ℤ) : score code a N z ≠ score code a N (z+N) := by
  unfold score
  rw [show z+N+N=z+2*N by omega,periodic_b _ _ h]
  have x := inj.ne (distinct_f ha p odd h z)
  have y := inj.ne (distinct_b ha p odd h z)
  have u := inj.ne (no_cross ha hc z z)
  have v := inj.ne (no_cross ha hc (z+N) (z+N))
  omega

end Burnside253.Priority
