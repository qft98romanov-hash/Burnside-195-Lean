-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Geometry
import BurnsideOdd.Section3
import BurnsideOdd.TowerFull

/-! Positions and two fixed blocks in the actual tower. -/
namespace Burnside253.Geometry

open BurnsideOdd
variable {m n τ δ i : ℕ} {R : ℕ∞} (T : TowerFull m n τ δ R) (hi : (i : ℕ∞) ≤ R)
include hi

theorem no_equal_later_prefix {w : Wd m} (hw : w ∈ T.Can i) {a b : ℕ}
    (hab : a < b) (hb : b ≤ w.length) :
    T.can i (w.take a) ≠ T.can i (w.take b) := by
  intro he
  let u := (w.take b).drop a
  have hu : w.take a ++ u = w.take b := by
    have h := List.take_append_drop a (w.take b)
    rw [List.take_take, Nat.min_eq_left (by omega)] at h
    exact h
  have hsub : u <:+: w :=
    ⟨w.take a, w.drop b, by rw [hu, List.take_append_drop]⟩
  have hne : u ≠ [] := by
    intro hz
    have := congrArg List.length hu
    rw [hz, List.length_append, List.length_take, List.length_take, List.length_nil] at this
    omega
  apply T.ih9 i hi w u hw hsub hne
  have h := (T.ih8 i hi _ _).mpr he
  rw [← hu, ← FreeGroup.mul_mk, inv_mul_cancel_left] at h
  exact h

theorem canonical_simple {w : Wd m} (hw : w ∈ T.Can i) : Simple (T.can i) w := by
  intro a b ha hb he
  rcases lt_trichotomy a b with h | h | h
  · exact (no_equal_later_prefix T hi hw h hb he).elim
  · exact h
  · exact (no_equal_later_prefix T hi hw h ha he.symm).elim

/-- One block to which IH 11 applies. -/
def Marker (T : TowerFull m n τ δ R) (i : ℕ) (X : Wd m) : Prop :=
  ∃ a : Wd m, Primitive a ∧ CycRed a ∧
    (∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j) ∧
    X = (List.replicate τ a).flatten

theorem splice_marker {X L₁ R₁ L₂ R₂ : Wd m} (hX : Marker T i X)
    (h₁ : L₁ ++ X ++ R₁ ∈ T.Can i) (h₂ : L₂ ++ X ++ R₂ ∈ T.Can i) :
    L₁ ++ X ++ R₂ ∈ T.Can i := by
  obtain ⟨a,hp,hc,hr,rfl⟩ := hX
  exact T.ih11 i hi a _ _ _ _ hp hc hr h₁ h₂ τ le_rfl

theorem fixed_prefix {X L₁ R₁ L₂ R₂ : Wd m} (hX : Marker T i X)
    (h₁ : L₁ ++ X ++ R₁ ∈ T.Can i) (h₂ : L₂ ++ X ++ R₂ ∈ T.Can i)
    (hL : T.can i L₁ = T.can i L₂) : L₁ = L₂ := by
  have he : T.can i (L₁ ++ X ++ R₂) = T.can i (L₂ ++ X ++ R₂) := by
    rw [List.append_assoc, List.append_assoc, ← T.toTower.can_append_left hi,
        hL, T.toTower.can_append_left hi]
  rw [T.ih6 i hi _ (splice_marker T hi hX h₁ h₂), T.ih6 i hi _ h₂] at he
  exact List.append_cancel_right (List.append_cancel_right he)

/-- Uniqueness of the literal middle in sb:unique. Neither middle is
assumed canonical. An equality of classes alone suffices between markers. -/
theorem fixed_middle {X Y L₁ M₁ R₁ L₂ M₂ R₂ : Wd m} (hX : Marker T i X) (hY : Marker T i Y)
    (h₁ : L₁ ++ X ++ M₁ ++ Y ++ R₁ ∈ T.Can i)
    (h₂ : L₂ ++ X ++ M₂ ++ Y ++ R₂ ∈ T.Can i)
    (hM : T.can i M₁ = T.can i M₂) : M₁ = M₂ := by
  have h₃ : L₁ ++ X ++ M₂ ++ Y ++ R₂ ∈ T.Can i := by
    have hx₁ : L₁ ++ X ++ (M₁ ++ Y ++ R₁) ∈ T.Can i := by
      simpa only [List.append_assoc] using h₁
    have hx₂ : L₂ ++ X ++ (M₂ ++ Y ++ R₂) ∈ T.Can i := by
      simpa only [List.append_assoc] using h₂
    simpa only [List.append_assoc] using splice_marker T hi hX hx₁ hx₂
  have hc : T.can i (L₁ ++ X ++ M₁) = T.can i (L₁ ++ X ++ M₂) := by
    rw [← T.toTower.can_append_right hi, hM, T.toTower.can_append_right hi]
  exact List.append_cancel_left (fixed_prefix T hi hY h₁ h₃ hc)

end Burnside253.Geometry
