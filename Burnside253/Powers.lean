-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.
import BurnsideOdd.Section72c
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72c
variable {m n : ℕ} {R : ℕ∞}

/-- Extract a primitive root. Its powers are prefixes of powers of the given word. -/
theorem bounded_root (T : Tower m n 10 0 R) {i κ : ℕ} {a : Wd m}
    (hc : a ∈ T.Cycl i) (ha : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hb : ∀ N, Bounded T (i+1) κ (List.replicate N a).flatten) :
    ∃ (ρ : Wd m) (k : ℕ), Primitive ρ ∧ 1 ≤ k ∧ a = (List.replicate k ρ).flatten ∧
      FreeGroup.mk ρ ^ n ∉ relN T.Rel (i+1) ∧
      (∃ W ∈ T.Can i, (List.replicate 10 ρ).flatten <:+: W) ∧
      ∀ N, Bounded T (i+1) κ (List.replicate N ρ).flatten := by
  obtain ⟨ρ, k, hρ, hk, hkρ⟩ := S41.exists_primitive_root _ a le_rfl (ne_nil_of_pow_not_mem ha)
  have hp (N : ℕ) : (List.replicate N ρ).flatten <:+: (List.replicate N a).flatten := by
    rw [hkρ, S41.pow_mul]
    exact (TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right _ hk)).isInfix
  obtain ⟨L, U, hw⟩ := cycl_witness T hc
  refine ⟨ρ, k, hρ, hk, hkρ, ?_, ⟨_, hw, (hp 10).trans ⟨L, U, rfl⟩⟩, ?_⟩
  · intro h
    apply ha
    rw [hkρ, Tower.mk_flatten_replicate, ← pow_mul, Nat.mul_comm k n, pow_mul]
    exact Subgroup.pow_mem _ h k
  · exact fun N => bounded_infix (hb N) (hp N)

/-- Reindex an eventual canonical form along the multiples of any positive k.
The extra copies before the new starting index are absorbed into the left end. -/
theorem shape_along_multiples (f : Wd m → Wd m) {a Y L U : Wd m} {b M₀ : ℕ}
    (hb : b ≤ M₀)
    (shape : ∀ M, M₀ ≤ M → f (List.replicate M a).flatten =
      L ++ (List.replicate (M-b) Y).flatten ++ U)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ L' : Wd m, ∀ K, M₀ ≤ K →
      f (List.replicate K (List.replicate k a).flatten).flatten =
        L' ++ (List.replicate (K-M₀) (List.replicate k Y).flatten).flatten ++ U := by
  refine ⟨L ++ (List.replicate (M₀*k-b) Y).flatten, ?_⟩
  intro K hK
  have e : K*k - b = (M₀*k-b) + (K-M₀)*k := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right k hK
    have := Nat.le_mul_of_pos_right M₀ hk
    omega
  rw [S41.pow_mul, S41.pow_mul, shape _ (hK.trans (Nat.le_mul_of_pos_right _ hk)),
    e, flatten_replicate_add]
  simp only [List.append_assoc]

/-- Pure powers, with an upper bound of κ + 10 after the two end repairs. -/
theorem controlled_ends (T : Tower m n 10 0 R) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) {i : ℕ} (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) {ρ : Wd m}
    (hρ : Primitive ρ) (hne : FreeGroup.mk ρ ^ n ∉ relN T.Rel (i+1))
    (hwit : ∃ W ∈ T.Can i, (List.replicate 10 ρ).flatten <:+: W)
    {κ : ℕ} (hκ : 32 ≤ κ)
    (hbd : ∀ N, Bounded T (i+1) κ (List.replicate N ρ).flatten) :
    ∃ L U : Wd m, ∀ N, 10 ≤ N →
      T.can i (List.replicate (N+20) ρ).flatten = L ++ (List.replicate N ρ).flatten ++ U ∧
      L ++ (List.replicate N ρ).flatten ++ U ∈ T.Can i ∧
      Bounded T (i+1) (κ+10) (L ++ (List.replicate N ρ).flatten ++ U) := by
  obtain ⟨W, hW, hw⟩ := hwit
  have hred : FreeGroup.IsReduced (ρ ++ ρ) := by
    apply (T.mem_can_isReduced (rk_pred hi) hW).infix
    rw [← S41.pow_two]
    exact (TowerFull.pow_prefix_le (by decide : 2 ≤ 10)).isInfix.trans hw
  have hrel (l : ℕ) (hl : l ≤ i+1) : (List.replicate n ρ).flatten ∉ T.Rel l := by
    intro h
    apply hne
    rw [← Tower.mk_flatten_replicate]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨l, hl, h⟩)
  obtain ⟨L, U, hLU⟩ := hw
  rw [← hLU] at hW
  obtain ⟨E, V, P, D, fE, fD, hV, hP, hmid, hcan⟩ :=
    pow_form T h7 h11 h12 hi hρ hred hrel hW
  have h3 := T.ih3At (by omega : 1 ≤ i+1) hi
  refine ⟨E ++ V, P ++ D, ?_⟩
  intro N hN
  obtain ⟨e, h⟩ := hcan N hN
  refine ⟨e, h, ?_⟩
  simpa only [List.append_assoc] using
    bounded_mid T h3 (ne_nil_of_pow_not_mem hne) hne
      fE fD hV hP (hmid N) (hbd _) hκ (by omega)

/-- §13.1. Persist the same literal period at the next rank, including the
case in which that period is itself a proper power. -/
theorem fixed_period (T : Tower m n 10 0 R) {κ : ℕ} (hκ : 32 ≤ κ) (hn : 2*κ+124 ≤ n) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) {i : ℕ} (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) {a : Wd m}
    (hc : a ∈ T.Cycl i) (ha : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hb : ∀ N, Bounded T (i+1) κ (List.replicate N a).flatten) :
    ∃ (γ : ℕ) (Lw Rw : Wd m), ∀ K, γ ≤ K →
      T.can (i+1) (List.replicate K a).flatten =
        Lw ++ (List.replicate (K-γ) a).flatten ++ Rw := by
  obtain ⟨ρ, k, hρ, hk, hkρ, hne, hwit, hbd⟩ := bounded_root T hc ha hb
  obtain ⟨L, U, hcan⟩ := controlled_ends T h7 h11 h12 hi hρ hne hwit hκ hbd
  have shape (M : ℕ) (hM : 30 ≤ M) :
      T.can (i+1) (List.replicate M ρ).flatten =
        L ++ (List.replicate (M-20) ρ).flatten ++ U := by
    obtain ⟨e, h, hbound⟩ := hcan (M-20) (by omega)
    rw [show M-20+20 = M by omega] at e
    rw [T.can_succ i hi, e]
    apply T.ih6 (i+1) hi
    apply T.ih4 i hi _ h
    intro b u hbr hu hin
    have hl := hbound b u hbr hu hin
    have hmul := Nat.mul_le_mul_right b.length hn
    rw [Nat.add_mul,Nat.mul_assoc] at hmul
    rw [Nat.add_mul] at hl
    omega
  obtain ⟨L', he⟩ := shape_along_multiples (T.can (i+1)) (by decide : 20 ≤ 30) shape hk
  rw [hkρ]
  exact ⟨30, L', U, he⟩

theorem fixed_period53 (T : Tower m n 10 0 R) (hn : 230 ≤ n) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) {i : ℕ} (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) {a : Wd m}
    (hc : a ∈ T.Cycl i) (ha : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hb : ∀ N, Bounded T (i+1) 53 (List.replicate N a).flatten) :
    ∃ (γ : ℕ) (Lw Rw : Wd m), ∀ K, γ ≤ K →
      T.can (i+1) (List.replicate K a).flatten =
        Lw ++ (List.replicate (K-γ) a).flatten ++ Rw :=
  fixed_period T (by decide : 32 ≤ 53) hn h7 h11 h12 hi hc ha hb

end Burnside253
