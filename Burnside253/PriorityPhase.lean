-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ChooseRotate
import Burnside253.HubDisjoint

/-! A cyclic phase indexed by a signed coordinate, for the tie rule. -/
namespace Burnside253.Priority
open BurnsideOdd
open FreeGroup (invRev)
variable {m : ℕ} {a : Wd m} {x y : ℤ}

def phase (a : Wd m) (x : ℤ) := a.rotate (x % (a.length:ℤ)).toNat

theorem phase_nat (a : Wd m) (i : ℕ) : phase a i = a.rotate i := by
  rw [phase,← Int.natCast_emod,Int.toNat_natCast,List.rotate_mod]

theorem phase_mod (h : x % (a.length:ℤ) = y % (a.length:ℤ)) :
    phase a x = phase a y := by rw [phase,phase,h]

theorem phase_add (a : Wd m) (x y : ℤ) :
    phase (phase a x) y = phase a (x+y) := by
  by_cases nil : a.length = 0
  · rw [List.length_eq_zero_iff.mp nil];simp [phase]
  have xp := Int.emod_nonneg x (show (a.length:ℤ) ≠ 0 by omega)
  have yp := Int.emod_nonneg y (show (a.length:ℤ) ≠ 0 by omega)
  unfold phase
  rw [List.length_rotate,List.rotate_rotate,← phase_nat]
  apply phase_mod
  rw [Nat.cast_add,Int.ofNat_toNat,Int.ofNat_toNat,max_eq_left xp,max_eq_left yp]
  exact (Int.add_emod ..).symm

theorem phase_neg (a : Wd m) (x : ℤ) : phase (invRev a) x = invRev (phase a (-x)) := by
  by_cases nil : a.length = 0
  · rw [List.length_eq_zero_iff.mp nil];rfl
  let d := ((-x) % (a.length:ℤ)).toNat
  have nonneg := Int.emod_nonneg (-x) (show (a.length:ℤ) ≠ 0 by omega)
  have lt := Int.emod_lt_of_pos (-x) (show (0:ℤ) < a.length by omega)
  have dl : d ≤ a.length := by unfold d;omega
  have eq : phase (invRev a) x = (invRev a).rotate (a.length-d) := by
    rw [← phase_nat]
    apply phase_mod
    rw [FreeGroup.invRev_length,Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.ofNat_sub dl]
    have e := Int.emod_add_mul_ediv (-x) a.length
    have hd : (d:ℤ) = -x % (a.length:ℤ) := by unfold d;omega
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-((-x) / (a.length:ℤ))-1,?_⟩
    rw [mul_sub,mul_neg,mul_one]
    omega
  rw [eq]
  change _ = invRev (a.rotate d)
  rw [List.rotate_eq_drop_append_take dl,FreeGroup.invRev_append]
  let s := a.take d
  let t := a.drop d
  have w : invRev a = invRev t ++ invRev s := by
    rw [← FreeGroup.invRev_append,List.take_append_drop]
  have size : a.length-d = (invRev t).length := by rw [FreeGroup.invRev_length,List.length_drop]
  rw [w,size,List.rotate_append_length_eq]


private theorem shift_ne (h : Primitive a) {i j : ℕ} (lt : i < j) (le : j < a.length) :
    a.rotate i ≠ a.rotate j := by
  intro e
  apply h.minimal_period_shift i (j-i) (by omega) (by omega)
  intro t
  rw [show i+(t+(j-i))=t+j by omega,show i+t=t+i by omega,← Sec72.pw_rotate,
    ← Sec72.pw_rotate,e]

theorem phase_eq (h : Primitive a) (e : phase a x = phase a y) :
    x % (a.length:ℤ) = y % (a.length:ℤ) := by
  have pos : (0:ℤ) < a.length := by exact_mod_cast h.length_pos
  have lx := Int.emod_nonneg x pos.ne'
  have ly := Int.emod_nonneg y pos.ne'
  have ux := Int.emod_lt_of_pos x pos
  have uy := Int.emod_lt_of_pos y pos
  rcases lt_trichotomy (x % (a.length:ℤ)) (y % (a.length:ℤ)) with lt|eq|gt
  · unfold phase at e
    exact False.elim (shift_ne h (by omega) (by omega) e)
  · exact eq
  · unfold phase at e
    exact False.elim (shift_ne h (by omega) (by omega) e.symm)

theorem half_separate {p n : ℤ} (hp : 2 ≤ p) (ho : n % 2 = 1)
    (l : n*p-1 ≤ 2*(y-x)) (r : 2*(y-x) ≤ n*p+1) : x%p ≠ y%p := by
  intro e
  obtain ⟨d,hd⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm)
  have f : 2*(y-x) = (2*d)*p := by rw [hd,mul_comm p d,← mul_assoc]
  rcases le_or_gt (2*d) n with lt|gt
  · have g := Int.mul_le_mul_of_nonneg_right (show 2*d ≤ n-1 by omega) (show 0 ≤ p by omega)
    rw [sub_mul,one_mul] at g
    omega
  · have g := Int.mul_le_mul_of_nonneg_right (show n+1 ≤ 2*d by omega) (show 0 ≤ p by omega)
    rw [add_mul,one_mul] at g
    omega

end Burnside253.Priority
