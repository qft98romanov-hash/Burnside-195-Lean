-- Adapted from Burnside367.Descent and Powers, Dec 2026. GPL-3.0-only.
import Burnside253.Wrap
import Burnside253.Line
import Burnside253.Ends

namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Packing
variable {m n i k d : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

/-- Only the old IH13 is used. No new-rank canonical form is required. -/
theorem short_period (hn : 110 ≤ n) (hk : k + d = n) (hd : 31 ≤ d) (gap : 82 + d < k)
    (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i)
    (old : IH13At T i) : ShortPeriod T i k := by
  classical
  intro X hX
  let f (Y : Wd m) := score (Rt T (i+1)) (T.can i Y)
  let P (k : ℕ) := ∃ Y, Conj (relN T.Rel (i+1)) X Y ∧ f Y = k
  have ex : ∃ k, P k := ⟨_,X,conj_refl' X,rfl⟩
  obtain ⟨Y,hXY,hy⟩ := Nat.find_spec ex
  have hY : FreeGroup.mk Y ^ n ∉ relN T.Rel (i+1) := fun h => hX (conj_pow_mem hXY h)
  have hYi : FreeGroup.mk Y ^ n ∉ relN T.Rel i :=
    fun h => hY (T.N_mono (Nat.le_succ i) h)
  obtain ⟨j₀,M,W,Z,A,hj₀,hcan,ha⟩ := old Y hYi
  have hYA := conj_mono (T.N_mono (Nat.le_succ i)) (show Conj (relN T.Rel i) Y A from ha)
  have hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i+1) := fun h => hY (conj_pow_mem hYA h)
  have hc := cycl_of_ihUpper T hi hj₀ hcan (fun h => hAn (T.N_mono (Nat.le_succ i) h))
  have hXA := conj_trans hXY hYA
  refine ⟨A,hc,hXA,?_⟩
  intro N a u hu hf hin
  by_contra! bad
  obtain ⟨q,b,hb,hcase⟩ := rotation_cases T h3 hAn hu hf hin bad
  have hshape : ∀ j, M ≤ j → T.can i (List.replicate j Y).flatten =
      (W ++ (List.replicate (M-j₀) A).flatten) ++ (List.replicate (j-M) A).flatten ++ Z := by
    intro j hj
    rw [hcan j hj, show j-j₀ = (M-j₀)+(j-M) by omega, flatten_replicate_add]
    simp only [List.append_assoc]

  have est := period_estimate T hn hi h3 hshape q
  have line : NormalLine T i := fun hb hk hA hin => line_bound T hn h7 h12 hi h3 h9 h5 hb hk hA hin
  have raw : RawLine T i := fun hb t => raw_bound T hn h3 h5 hb t
  have nextWord : ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      f W + (k-d-82) ≤ f Y := by
    rcases hcase with ⟨B,he⟩ | ⟨he,hl⟩
    · exact full_turn T h7 h12 hi h3 line hk hd gap hc hb he est
    · exact wrap_turn T h7 h12 hi h3 raw hk hd gap hc hb he hl est
  obtain ⟨D, hD, drop⟩ := nextWord
  have hXD := conj_trans (conj_trans hXA (conj_rot A q)) hD
  have how := Nat.find_min' ex (show P (f D) from ⟨D,hXD,rfl⟩)
  omega

/-- The two-row identity for old canonical words in the stated domain. -/
def TwoRows (i w : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → L ++ (List.replicate N a).flatten ++ U ∈ T.Can i ∧
      Bounded T (i+1) w (L ++ (List.replicate N a).flatten ++ U)) →
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (s : ℕ), 10 ≤ s ∧ ∀ M, s ≤ M →
      T.can (i+1) (L ++ (List.replicate M a).flatten ++ U) = P ++ Q M ∧
      T.can (i+1) (L ++ (List.replicate (M+1) a).flatten ++ U) = P' ++ Q M

theorem lift_rows (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (hk : 32 ≤ k) (rows : TwoRows T i (k+10))
    (a : Wd m) (ha : Primitive a) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hw : ∃ W ∈ T.Can i, (List.replicate 10 a).flatten <:+: W)
    (hbd : ∀ N, Bounded T (i+1) k (List.replicate N a).flatten) :
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (M₀ : ℕ), ∀ M, M₀ ≤ M →
      T.can (i+1) (List.replicate M a).flatten = P ++ Q M ∧
      T.can (i+1) (List.replicate (M+1) a).flatten = P' ++ Q M := by
  obtain ⟨L,U,h⟩ := controlled_ends T h7 h11 h12 hi ha hne hw hk hbd
  obtain ⟨P,P',Q,s,hs,hrow⟩ := rows a L U ha hne (fun j hj => (h j hj).2)
  refine ⟨P,P',fun M => Q (M-20),s+20,?_⟩
  intro M hM
  have red (j : ℕ) (hj : 10 ≤ j) :
      T.can (i+1) (List.replicate (j+20) a).flatten =
      T.can (i+1) (L ++ (List.replicate j a).flatten ++ U) := by
    rw [T.can_succ i hi, (h j hj).1]
  have h1 := red (M-20) (by omega)
  have h2 := red (M-20+1) (by omega)
  rw [show M-20+20=M by omega] at h1
  rw [show M-20+1+20=M+1 by omega] at h2
  rw [h1,h2]
  exact hrow _ (by omega)

theorem ih13_of_rows (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (hk' : 32 ≤ k)
    (desc : ShortPeriod T i k) (rows : TwoRows T i (k+10)) : IH13At T (i+1) := by
  have pairs := lift_rows T h7 h11 h12 hi hk' rows
  intro X hX
  obtain ⟨B, hc, hXB, hb⟩ := desc X hX
  have hB : FreeGroup.mk B ^ n ∉ relN T.Rel (i+1) :=
    fun h => hX (conj_pow_mem hXB h)
  obtain ⟨a, k, ha, hk, hka, hne, hw, hbd⟩ := bounded_root T hc hB hb
  obtain ⟨P, P', Q, M₀, hp⟩ := pairs a ha hne hw hbd
  obtain ⟨Y, -, -, hshape, hcon⟩ := canonical_powers_of_suffix T hi hne hp
  have hAY : Conj (relN T.Rel (i+1)) a Y := by
    refine ⟨(FreeGroup.mk P)⁻¹, ?_⟩
    rw [inv_inv]
    exact hcon
  have hBY : Conj (relN T.Rel (i+1)) B (List.replicate k Y).flatten := by
    rw [hka]
    exact conj_pow' hAY k
  have hXY := conj_trans hXB hBY
  have hY : FreeGroup.mk (List.replicate k Y).flatten ^ n ∉ relN T.Rel (i+1) :=
    fun h => hX (conj_pow_mem hXY h)
  obtain ⟨L', he⟩ := shape_along_multiples (T.can (i+1)) le_rfl hshape hk
  rw [← hka] at he
  obtain ⟨γ, W, Z, hcan⟩ := shape_of_conj T h7 h11 h12 hi he hY hXB
  exact ⟨γ, γ, W, Z, _, le_rfl, hcan, hXY⟩


end Burnside253
