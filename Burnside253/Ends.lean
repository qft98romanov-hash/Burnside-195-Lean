-- Adapted from Burnside367, Dec 2026. GPL-3.0-only. See CHANGES.md.
import BurnsideOdd.TowerLimit

/-!
# Two reductions in §13.4

All equalities of words below are literal list equalities. The only passage to
a group in this file uses the actual rank quotient by `T.N i`.
-/

namespace Burnside253

open BurnsideOdd

/-- Once the cross-splice at 10 and each one-copy extension at 11 are
canonical, the full conclusion of IH 11 holds for this period. -/
theorem splice10 {α : Type*} (C : Set (List α)) (a : List α)
    (cross : ∀ L₁ R₁ L₂ R₂ : List α,
      L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ C →
      L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ C →
      L₁ ++ (List.replicate 10 a).flatten ++ R₂ ∈ C)
    (extend : ∀ L R : List α, L ++ (List.replicate 10 a).flatten ++ R ∈ C →
      L ++ (List.replicate 11 a).flatten ++ R ∈ C)
    {L₁ R₁ L₂ R₂ : List α}
    (u : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ C)
    (v : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ C) :
    ∀ N, 10 ≤ N → L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ C := by
  intro N hN
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 10 := ⟨N - 10, by omega⟩
  clear hN
  induction j with
  | zero => exact cross L₁ R₁ L₂ R₂ u v
  | succ j ih =>
    rw [flatten_replicate_add, ← List.append_assoc] at ih
    rw [show j + 1 + 10 = j + 11 by omega, flatten_replicate_add, ← List.append_assoc]
    exact extend _ _ ih

/-- A common sequence of tails forces literal powers. We compare lengths at
a shortest tail, so no order on infinite sequences is needed. -/
theorem suffix_powers {α : Type*} (P P' : List α) (Q : ℕ → List α) (M₀ : ℕ)
    (step : ∀ M, M₀ ≤ M → P ++ Q (M+1) = P' ++ Q M) :
    ∃ Y, P' = P ++ Y ∧
      ∀ M, M₀ ≤ M → Q M = (List.replicate (M - M₀) Y).flatten ++ Q M₀ := by
  obtain ⟨s, hs⟩ := Tower.exists_argmin (fun i => (Q (M₀ + i)).length)
  have hmin : (Q (M₀+s)).length ≤ (Q (M₀+s+1)).length := hs (s+1)
  have e := step (M₀+s) (by omega)
  have hlen := congrArg List.length e
  simp only [List.length_append] at hlen
  have hp : P <+: P' ++ Q (M₀+s) := ⟨_, e⟩
  obtain ⟨Y, hY⟩ := List.prefix_of_prefix_length_le hp (List.prefix_append _ _) (by omega)
  refine ⟨Y, hY.symm, ?_⟩
  have inc (M : ℕ) (hM : M₀ ≤ M) : Q (M+1) = Y ++ Q M := by
    have h := step M hM
    rw [← hY, List.append_assoc] at h
    exact List.append_cancel_left h
  intro M hM
  obtain ⟨d, rfl⟩ : ∃ d, M = M₀ + d := ⟨M - M₀, by omega⟩
  rw [Nat.add_sub_cancel_left]
  clear hM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, inc _ (by omega), ih, List.replicate_succ,
      List.flatten_cons, List.append_assoc]

variable {m n τ δ : ℕ} {R : ℕ∞}

/-- Reduction (П) for one word. It suffices to have the common tails at
two consecutive powers. The resulting block is nonempty and is conjugate to
the input in the rank quotient, in the precise orientation of IH 13. -/
theorem canonical_powers_of_suffix (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    {a : Wd m} (ha : FreeGroup.mk a ^ n ∉ T.N i)
    {P P' : Wd m} {Q : ℕ → Wd m} {M₀ : ℕ}
    (pairs : ∀ M, M₀ ≤ M →
      T.can i (List.replicate M a).flatten = P ++ Q M ∧
      T.can i (List.replicate (M+1) a).flatten = P' ++ Q M) :
    ∃ Y : Wd m, P' = P ++ Y ∧ Y ≠ [] ∧
      (∀ M, M₀ ≤ M → T.can i (List.replicate M a).flatten =
        P ++ (List.replicate (M-M₀) Y).flatten ++ Q M₀) ∧
      (FreeGroup.mk P)⁻¹ * FreeGroup.mk a * FreeGroup.mk P * (FreeGroup.mk Y)⁻¹ ∈ T.N i := by
  obtain ⟨Y, hY, hQ⟩ := suffix_powers P P' Q M₀ fun M hM =>
    (pairs (M+1) (by omega)).1.symm.trans (pairs M hM).2
  let f := QuotientGroup.mk' (T.N i)
  have val (M : ℕ) :
      f (FreeGroup.mk (T.can i (List.replicate M a).flatten)) = f (FreeGroup.mk a) ^ M := by
    have e : f ((FreeGroup.mk (List.replicate M a).flatten)⁻¹ *
        FreeGroup.mk (T.can i (List.replicate M a).flatten)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (T.can_equiv hi _)
    rw [map_mul, map_inv, Tower.mk_flatten_replicate, map_pow] at e
    exact (inv_mul_eq_one.mp e).symm
  have e₀ := val M₀
  have e₁ := val (M₀+1)
  rw [(pairs M₀ le_rfl).1, ← FreeGroup.mul_mk, map_mul] at e₀
  rw [(pairs M₀ le_rfl).2, hY, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    map_mul, map_mul, pow_succ', ← e₀] at e₁
  have conj : f (FreeGroup.mk a) =
      f (FreeGroup.mk P) * f (FreeGroup.mk Y) * (f (FreeGroup.mk P))⁻¹ := by
    calc
      _ = (f (FreeGroup.mk a) * (f (FreeGroup.mk P) * f (FreeGroup.mk (Q M₀)))) *
        (f (FreeGroup.mk (Q M₀)))⁻¹ * (f (FreeGroup.mk P))⁻¹ := by group
      _ = _ := by rw [← e₁]; group
  refine ⟨Y, hY, ?_, ?_, ?_⟩
  · intro hnil
    apply ha
    apply (QuotientGroup.eq_one_iff _).mp
    change f (FreeGroup.mk a ^ n) = 1
    rw [map_pow, conj, hnil, show FreeGroup.mk ([] : Wd m) = 1 from rfl,
      map_one, mul_one, mul_inv_cancel, one_pow]
  · intro M hM
    rw [(pairs M hM).1, hQ M hM, List.append_assoc]
  · apply (QuotientGroup.eq_one_iff _).mp
    change f ((FreeGroup.mk P)⁻¹ * FreeGroup.mk a * FreeGroup.mk P * (FreeGroup.mk Y)⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, conj]
    group

end Burnside253
