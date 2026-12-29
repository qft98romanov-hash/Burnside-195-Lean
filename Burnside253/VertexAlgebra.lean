-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackCube
import Burnside253.PairScript

/-! Periodicity of a block of edited readings. The correction M at a cut
is the class of the full output times the inverse class of the output
with edits to the left of the cut switched off. -/
namespace Burnside253.Paths.Track
section Algebra
variable {G : Type*} [Group G] {i j r : ℕ}

def jump (u b : G) (x : Bool) : G :=
  if x then u * b⁻¹ * u⁻¹ else 1

theorem jump_translate (u b : G) (x : Bool) (a : G) :
    jump (a*u) b x * a = a * jump u b x := by
  cases x <;> simp [jump]
  group

theorem constant_displacement (M : ℕ → G) (z : G) (r : ℕ)
    (lo : i ≤ j)
    (transport : ∀ l, i ≤ l → l < j →
      ((M (l+r))⁻¹ * M (l+r+1)) * z = z * ((M l)⁻¹ * M (l+1))) :
    M (j+r) * z * (M j)⁻¹ = M (i+r) * z * (M i)⁻¹ := by
  induction j, lo using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [← ih (fun l il lj => transport l il (by omega))]
    have tr := transport j h (by omega)
    rw [show j+1+r = j+r+1 by omega]
    calc
      _ = M (j+r) * (((M (j+r))⁻¹ * M (j+r+1)) * z) * (M (j+1))⁻¹ := by group
      _ = _ := by rw [tr]; group

theorem ten_displacements (M P : ℕ → G) (z : G) (i r : ℕ)
    (transport : ∀ l, i ≤ l → l < i+9*r →
      ((M (l+r))⁻¹ * M (l+r+1)) * z = z * ((M l)⁻¹ * M (l+1)))
    (pre : ∀ j, j ≤ 9 → P (i+j*r+r) = z * P (i+j*r))
    (j : ℕ) (hj : j ≤ 10) :
    M (i+j*r) * P (i+j*r) = (M (i+r) * z * (M i)⁻¹)^j * (M i * P i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have eq := constant_displacement (i:=i) (j:=i+j*r) M z r (by omega)
      (fun l il lj => transport l il (lt_of_lt_of_le lj
        (Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega : j ≤ 9)) _)))
    rw [Nat.succ_mul,← Nat.add_assoc,pre j (by omega),pow_succ',mul_assoc,
      ← ih (by omega)]
    conv => rhs; lhs; rw [← eq]
    group
end Algebra
end Burnside253.Paths.Track
