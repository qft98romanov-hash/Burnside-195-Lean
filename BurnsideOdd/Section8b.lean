-- Modified for the 253 project, Dec 2026. See CHANGES.md. GPL-3.0-only.
import BurnsideOdd.Section41
import BurnsideOdd.Section3
import Mathlib.Data.Set.Finite.List

namespace BurnsideOdd

namespace S8b

theorem exists_bound {β : Type*} {S : Set β} (hS : S.Finite) (P : β → ℕ → Prop)
    (h : ∀ b ∈ S, ∃ j, P b j) : ∃ r, ∀ b ∈ S, ∃ j, j ≤ r ∧ P b j := by
  classical
  obtain ⟨r, hr⟩ :=
    (hS.image (fun b => if hb : ∃ j, P b j then Classical.choose hb else 0)).bddAbove
  refine ⟨r, fun b hb => ?_⟩
  have hex := h b hb
  refine ⟨_, hr (Set.mem_image_of_mem _ hb), ?_⟩
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem conj_pow_mem_iff {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal] (g x : G)
    (k : ℕ) : (g * x * g⁻¹) ^ k ∈ N ↔ x ^ k ∈ N := by
  rw [conj_pow]
  constructor
  · intro h
    have h2 := hN.conj_mem _ h g⁻¹
    have e : g⁻¹ * (g * x ^ k * g⁻¹) * g⁻¹⁻¹ = x ^ k := by group
    rwa [e] at h2
  · intro h
    exact hN.conj_mem _ h g

theorem pow_mem_of_equiv {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {y z : G} {k : ℕ}
    (h : y⁻¹ * z ∈ N) (hz : z ^ k ∈ N) : y ^ k ∈ N := by
  have h1 : (y : G ⧸ N) = (z : G ⧸ N) := QuotientGroup.eq.mpr h
  rw [← QuotientGroup.eq_one_iff] at hz ⊢
  rw [QuotientGroup.mk_pow] at hz ⊢
  rw [h1]
  exact hz

theorem mk_conj {m : ℕ} (X W : Wd m) :
    FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) =
      FreeGroup.mk X * FreeGroup.mk W * (FreeGroup.mk X)⁻¹ := by
  rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]

end S8b

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace TowerFull

def Lemma724Pow (T : TowerFull m n τ δ R) : Prop :=
  ∀ (i : ℕ), ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ (X W : Wd m),
    X ++ W ++ FreeGroup.invRev X ∈ T.Can i → CycRed W →
    FreeOf n T.Rel (3 * τ) (i + 1) W → FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) →
    ∀ (γ : ℕ) (Tw S At : Wd m),
      (∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw ++ (List.replicate (K - γ) At).flatten ++ S) →
      (∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
          relN T.Rel i) →
      ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
        T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
          Tw' ++ (List.replicate (K - γ') At).flatten ++ S'

theorem lemma724Pow_of (T : TowerFull m n τ δ R) (h : T.Lemma724) : T.Lemma724Pow :=
  fun i hi X W hA hW hf hWn γ Tw S At hd hc => (h i hi X W hA hW hf hWn γ Tw S At hd hc).2

theorem pow_occ_big (T : TowerFull m n τ δ ⊤) {a : Wd m} (hp : Primitive a) (hcr : CycRed a)
    (hno : ∀ j, (List.replicate n a).flatten ∉ T.Rel j) {i : ℕ}
    (hocc : ∃ A ∈ T.Can i, (List.replicate τ a).flatten <:+: A) {N : ℕ} (hN : τ ≤ N) :
    ∃ B ∈ T.Can i, (List.replicate N a).flatten <:+: B := by
  obtain ⟨A, hA, s, t, hst⟩ := hocc
  rw [← hst] at hA
  exact ⟨_, T.pow_mem_can (rk_top i) hp hcr (fun j _ => hno j) hA hN, s, t, rfl⟩

theorem lemma_8_5_aux (T : TowerFull m n τ δ ⊤) (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (hτ : 2 ≤ τ)
    (hn : 1 ≤ n) : ∀ (L : ℕ) (a : Wd m), a.length ≤ L → Primitive a →
      (∀ i, ∃ A ∈ T.Can i, (List.replicate τ a).flatten <:+: A) →
      ∃ r, (List.replicate n a).flatten ∈ T.Rel r := by
  intro L
  induction L with
  | zero =>
    intro a hL hp _
    have := hp.length_pos
    omega
  | succ L ih =>
    intro a hL hp hocc
    by_contra hno'
    have hno : ∀ j, (List.replicate n a).flatten ∉ T.Rel j := fun j hj => hno' ⟨j, hj⟩
    obtain ⟨A0, hA0, hin0⟩ := hocc 0
    have hcr : CycRed a := T.toTower.isReduced_append_self_of_pow hτ (rk_top 0) hin0 hA0
    have hpos := hp.length_pos
    rcases Nat.lt_or_ge a.length 2 with h1 | h2
    ·
      have hl : a.length = 1 := by omega
      apply hno 1
      rw [(hspec 1 (by decide)).1 rfl]
      exact ⟨a, rfl, S41.cycRed_pow hcr n, hl⟩
    ·
      obtain ⟨r₀, hr₀⟩ := S8b.exists_bound (List.finite_length_le (Fin m × Bool) a.length)
        (fun b j => CycRed b → Primitive b → CycContains a (List.replicate τ b).flatten →
          1 ≤ j ∧ (List.replicate n b).flatten ∈ T.Rel j)
        (by
          intro b _
          by_cases hc : CycRed b ∧ Primitive b ∧ CycContains a (List.replicate τ b).flatten
          · obtain ⟨-, hpb, hcc⟩ := hc
            have hbl := hcc.length_le
            rw [length_flatten_replicate] at hbl
            have hbpos := hpb.length_pos
            have m1 : 2 * b.length ≤ τ * b.length := Nat.mul_le_mul_right _ hτ
            have hbL : b.length ≤ L := by omega
            have hoccb : ∀ i, ∃ B ∈ T.Can i, (List.replicate τ b).flatten <:+: B := by
              intro i
              obtain ⟨A, hA, hin⟩ := hocc i
              have p : (List.replicate 2 a).flatten <+: (List.replicate τ a).flatten :=
                S41.pow_prefix_pow a hτ
              rw [S41.pow_two] at p
              exact ⟨A, hA, (hcc.infix_double.trans p.isInfix).trans hin⟩
            obtain ⟨j, hj⟩ := ih b hbL hpb hoccb
            refine ⟨j, fun _ _ _ => ⟨?_, hj⟩⟩
            rcases Nat.eq_zero_or_pos j with h0 | h0
            · exfalso
              rw [h0, T.ih3_zero] at hj
              exact S41.pow_ne_nil (List.length_pos_iff.mp hbpos) hn
                (Set.mem_singleton_iff.mp hj)
            · exact h0
          · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩)
      apply hno (r₀ + 3)
      rw [T.toTower.relSpec_ge3 r₀ (hspec (r₀ + 3) (by omega))]
      refine ⟨a, rfl, ?_, hp, ?_⟩
      · refine (T.toTower.mem_cycl_succ (r₀ + 1) _).mpr
          ⟨S41.cycRed_pow hcr n, ?_, a, n, hn, hp, rfl, fun j _ => hno j⟩
        rw [S41.pow_mul]
        exact T.pow_occ_big hp hcr hno (hocc (r₀ + 1 + 1)) (Nat.le_mul_of_pos_right τ hn)
      · intro b hcb hpb hcc
        have hbl := hcc.length_le
        rw [length_flatten_replicate] at hbl
        have m1 : 1 * b.length ≤ τ * b.length := Nat.mul_le_mul_right _ (by omega)
        obtain ⟨j, hj, hP⟩ := hr₀ b (show b.length ≤ a.length by omega)
        obtain ⟨hj1, hjr⟩ := hP hcb hpb hcc
        exact ⟨j, hj1, by omega, hjr⟩

theorem lemma_8_5 (T : TowerFull m n τ δ ⊤) (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (hτ : 2 ≤ τ)
    (hn : 1 ≤ n) : T.toTower.Lemma85 :=
  fun a hp hocc => T.lemma_8_5_aux hspec hτ hn a.length a le_rfl hp hocc

end TowerFull
end BurnsideOdd
