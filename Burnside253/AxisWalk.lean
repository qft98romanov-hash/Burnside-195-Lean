-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriorityPhase

/-! Multiplicative displacement along a periodic word at signed coordinates. -/
namespace Burnside253.Priority
open BurnsideOdd
open FreeGroup (invRev)
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

noncomputable def walk (a : Wd m) : ℤ → FreeGroup (Fin m) ⧸ T.toTower.N k :=
  let step := fun z => T.toTower.cls k ((phase a z).take 1)
  let back := Nat.rec (motive := fun _ => FreeGroup (Fin m) ⧸ T.toTower.N k)
    1 (fun j g => g * (step (Int.negSucc j))⁻¹)
  fun z => match z with
    | .ofNat i => Nat.rec (motive := fun _ => FreeGroup (Fin m) ⧸ T.toTower.N k)
        1 (fun j g => g * step (Int.ofNat j)) i
    | .negSucc i => back (i+1)

theorem walk_zero (a : Wd m) : walk T a 0 = 1 := rfl

theorem walk_succ (a : Wd m) (z : ℤ) :
    walk T a (z+1) = walk T a z * T.toTower.cls k ((phase a z).take 1) := by
  cases z with
  | ofNat i => rfl
  | negSucc i =>
    have eq : walk T a (.negSucc i) = walk T a (Int.negSucc i+1) *
        (T.toTower.cls k ((phase a (.negSucc i)).take 1))⁻¹ := by
      cases i <;> rfl
    rw [eq,inv_mul_cancel_right]


/-- Right multiplication by each letter fixes both forward and reverse
continuation from any starting value. -/
theorem walk_unique (a : Wd m) (f : ℤ → FreeGroup (Fin m) ⧸ T.toTower.N k)
    (step : ∀ z, f (z+1) = f z * T.toTower.cls k ((phase a z).take 1)) (z : ℤ) :
    f z = f 0 * walk T a z := by
  have move (i : ℤ) :
      f (i+1) = f 0 * walk T a (i+1) ↔ f i = f 0 * walk T a i := by
    rw [step,walk_succ,← mul_assoc,mul_left_inj]
  refine Int.inductionOn' (motive:=fun i => f i = f 0 * walk T a i) z 0 ?_ ?_ ?_
  · rw [walk_zero,mul_one]
  · exact fun i _ ih => (move i).mpr ih
  · intro i _ ih
    apply (move (i-1)).mp
    rwa [sub_add_cancel]

theorem walk_add (a : Wd m) (x y : ℤ) :
    walk T a (x+y) = walk T a x * walk T (phase a x) y := by
  have step (z : ℤ) : walk T a (x+(z+1)) =
      walk T a (x+z) * T.toTower.cls k ((phase (phase a x) z).take 1) := by
    rw [← add_assoc,walk_succ,phase_add]
  simpa only [add_zero] using walk_unique T (phase a x) (fun z => walk T a (x+z)) step y

private theorem phase_letter_inv (a : Wd m) (x : ℤ) :
    (phase (invRev a) x).take 1 = invRev ((phase a (-(x+1))).take 1) := by
  have last (b : Wd m) : (invRev (phase b 1)).take 1 = invRev (b.take 1) := by
    have e : phase b 1 = b.rotate 1 := phase_nat b 1
    rw [e]
    cases b with
    | nil => rfl
    | cons y b =>
      rw [List.rotate_eq_drop_append_take (by simp),FreeGroup.invRev_append]
      have l : (invRev ((y::b).take 1)).length = 1 := by
        rw [FreeGroup.invRev_length];simp
      exact l ▸ List.take_left
  rw [phase_neg,show -x = -(x+1)+1 by omega,← phase_add,last]

theorem walk_inv (a : Wd m) (x : ℤ) :
    walk T (invRev a) x = walk T a (-x) := by
  have step (z : ℤ) : walk T a (-(z+1)) =
      walk T a (-z) * T.toTower.cls k ((phase (invRev a) z).take 1) := by
    have e := walk_succ T a (-(z+1))
    rw [show -(z+1)+1 = -z by omega] at e
    rw [phase_letter_inv,T.toTower.cls_invRev,e,mul_inv_cancel_right]
  simpa only [neg_zero,walk_zero,one_mul] using
    (walk_unique T (invRev a) (fun z => walk T a (-z)) step x).symm

end Burnside253.Priority
