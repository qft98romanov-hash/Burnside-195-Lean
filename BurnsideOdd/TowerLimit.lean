-- Modified for the 253 project, Dec 2026. See CHANGES.md. GPL-3.0-only.
import BurnsideOdd.Tower

namespace BurnsideOdd

namespace Tower

variable {m n τ δ : ℕ}

theorem exists_argmin (g : ℕ → ℕ) : ∃ r, ∀ i, g r ≤ g i := by
  classical
  have h : ∃ v, ∃ i, g i = v := ⟨g 0, 0, rfl⟩
  obtain ⟨r, hr⟩ := Nat.find_spec h
  refine ⟨r, fun i => ?_⟩
  rw [hr]
  exact Nat.find_min' h ⟨i, rfl⟩

def Stable (T : Tower m n τ δ ⊤) (A : Wd m) (r : ℕ) : Prop :=
  ∀ i, r ≤ i → T.can i A = T.can r A

theorem stable_mem (T : Tower m n τ δ ⊤) {A : Wd m} {r : ℕ} (h : T.Stable A r) :
    ∀ i, T.can r A ∈ T.Can i := by
  intro i
  rcases Nat.le_total r i with h1 | h1
  · rw [← h i h1]
    exact T.can_mem i le_top A
  · exact T.can_mono_mem h1 le_top (T.can_mem r le_top A)

theorem stable_of_can_mem (T : Tower m n τ δ ⊤) {A : Wd m} {r : ℕ}
    (h : ∀ i, T.can r A ∈ T.Can i) : T.Stable A r := by
  have key : ∀ k, T.can (r + k) A = T.can r A := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : T.can (r + k + 1) A = T.can (r + k + 1) (T.can (r + k) A) :=
        T.can_succ (r + k) le_top A
      rw [ih, T.ih6 (r + k + 1) le_top _ (h (r + k + 1))] at e
      exact e
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = r + k := ⟨i - r, by omega⟩
  exact key k

theorem cubeFree_of_length_lt {α : Type*} {w : List α} (h : w.length < 3) : CubeFree w := by
  intro u hu hin
  have h1 := hin.length_le
  have h2 : 0 < u.length := List.length_pos_iff.mpr hu
  simp only [List.length_append] at h1
  omega

theorem mk_flatten_replicate (k : ℕ) (a : Wd m) :
    FreeGroup.mk (List.replicate k a).flatten = FreeGroup.mk a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ih, pow_succ']

end Tower

end BurnsideOdd
