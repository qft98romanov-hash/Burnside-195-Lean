-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.
import BurnsideOdd.Section72c

/-!
# Canonicalizing a subword, §12.2 (17.D)

Adapted for the integer potential from M. Matveeva, BurnsideOdd/Section72l.lean,
`cancel_common'` and `can_sub_split`, commit 45336ab361e6a1723b88e46ee911ce49f8bb3781.
GPL-3.0-only. The equalities for the words are kept, but the estimates use only
the two costs for a cut, monotonicity, and vanishing on words free of 20th powers.
No axiom about canonicalization at the next rank is assumed.
-/

namespace Burnside253

open BurnsideOdd BurnsideOdd.S72

variable {m n : ℕ} {R : ℕ∞}

/-- Across a single boundary, an occurrence of 20 full periods would
force 10 periods on at least one side, possibly with a rotated root. -/
theorem short_pair (T : Tower m n 10 0 R) {i : ℕ} (h3 : T.IH3At (i + 1))
    {U V : Wd m} (hU : Sec72.Free (Rt T (i + 1)) 10 U)
    (hV : Sec72.Free (Rt T (i + 1)) 10 V) : Sec72.Free (Rt T (i + 1)) 20 (U ++ V) := by
  intro a ha h
  obtain ⟨x, y, e, hx, hy⟩ := infix_append_split h
  have hx' := Sec72.Free.bnd (rt_rot T h3) ha hU x hx
    ⟨20, [], y, by rw [e, List.nil_append]⟩
  have hy' := Sec72.Free.bnd (rt_rot T h3) ha hV y hy
    ⟨20, x, [], by rw [e, List.append_nil]⟩
  have l := congrArg List.length e
  rw [length_flatten_replicate, List.length_append] at l
  omega

private theorem cancel_common' {X₀ Y₀ W A' G₁ Z G₂ B' : Wd m}
    (hX : X₀ ++ FreeGroup.invRev W = A' ++ G₁ ++ Z)
    (hY : W ++ Y₀ = FreeGroup.invRev Z ++ G₂ ++ B')
    (hred : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      (A' ++ G₁) ++ (G₂ ++ B')) :
    A' ++ G₁ <+: X₀ ∧ G₂ ++ B' <:+ Y₀ := by
  have hmk : FreeGroup.mk ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.mk (X₀ ++ Y₀) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hr : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.reduce (X₀ ++ Y₀) := by
    rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk]
  have hle : (FreeGroup.reduce (X₀ ++ Y₀)).length ≤ (X₀ ++ Y₀).length :=
    (FreeGroup.Red.sublist FreeGroup.reduce.red).length_le
  rw [hr] at hred
  have l1 := congrArg List.length hred
  have l2 := congrArg List.length hX
  have l3 := congrArg List.length hY
  simp only [List.length_append, FreeGroup.invRev_length] at l1 l2 l3 hle
  have hWZ : W.length ≤ Z.length := by omega
  have hs1 : FreeGroup.invRev W <:+ A' ++ G₁ ++ Z := by rw [← hX]; exact List.suffix_append _ _
  have hs2 : Z <:+ A' ++ G₁ ++ Z := List.suffix_append _ _
  have hs : FreeGroup.invRev W <:+ Z :=
    List.suffix_of_suffix_length_le hs1 hs2 (by rw [FreeGroup.invRev_length]; exact hWZ)
  obtain ⟨Z₀, hZ₀⟩ := hs
  constructor
  · refine ⟨Z₀, ?_⟩
    rw [← hZ₀, ← List.append_assoc] at hX
    exact (List.append_cancel_right hX).symm
  · refine ⟨FreeGroup.invRev Z₀, ?_⟩
    rw [← hZ₀, FreeGroup.invRev_append, FreeGroup.invRev_invRev] at hY
    simp only [List.append_assoc] at hY
    have := List.append_cancel_left hY
    exact this.symm

/-- The estimate for any infix, including a word wholly swallowed by
the input triangle. The latter case requires cancellation of a common
prefix and a decomposition into two pairs of short words. -/
theorem subword_bound (T : Tower m n 10 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i + 1)) (φ : Wd m → ℕ)
    (mono : ∀ {U V : Wd m}, U <:+: V → φ U ≤ φ V)
    (pair : ∀ {E F}, Sec72.Free (Rt T (i+1)) 20 E → Sec72.Free (Rt T (i+1)) 20 F →
      φ (E ++ F) ≤ 20)
    (left : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 U → φ (U ++ V) ≤ φ V + 10)
    (right : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 V → φ (U ++ V) ≤ φ U + 10)
    (zero20 : ∀ {U}, Sec72.Free (Rt T (i + 1)) 20 U → φ U = 0)
    {A U : Wd m} (hA : A ∈ T.Can i) (hin : U <:+: A) : φ (T.can i U) ≤ φ U + 20 := by
  obtain ⟨L, Rr, he'⟩ := hin
  have he := he'.symm
  have hS : T.SideFree i := T.sideFree_zero i h3
  have sh : ∀ {D : Wd m}, T.Free i D → Sec72.Free (Rt T (i + 1)) 10 D :=
    fun hD => (tfree_iff T i _).mp hD
  have pairs : ∀ {E F : Wd m}, Sec72.Free (Rt T (i + 1)) 20 E →
      Sec72.Free (Rt T (i + 1)) 20 F → φ (E ++ F) ≤ φ U + 20 := by
    intro E F hE hF
    have b := pair hE hF
    omega
  obtain ⟨P₁, D₁, D₃, triD, e1, e2⟩ := h12 i hi A (L ++ U) hA ⟨Rr, he.symm⟩
  obtain ⟨fD₁, -, fD₃⟩ := hS D₁ [] D₃ triD
  rcases List.append_eq_append_iff.mp e1 with ⟨U₁, hP, hU'⟩ | ⟨c', hL, hD⟩
  ·
    have hmem : L ++ (U₁ ++ D₃) ∈ T.Can i := by
      have := T.can_mem i hi (L ++ U)
      rw [e2, hP, List.append_assoc] at this
      exact this
    obtain ⟨E₂, E₃, S'', triE, f1, f2⟩ := T.ih12_suffix h7 h12 (i := i)
      (by rw [Nat.add_zero]; exact hi) hmem (List.suffix_append _ _)
    obtain ⟨-, -, fE₃⟩ := hS [] E₂ E₃ triE
    have hc : T.can i U = T.can i (U₁ ++ D₃) := by
      apply (T.cls_eq_iff hi).mp
      have ht := T.triAt_cls triD
      rw [T.cls_nil, mul_one] at ht
      rw [hU', T.cls_append, T.cls_append, ht]
    rcases List.append_eq_append_iff.mp f1 with ⟨a', -, hD₃⟩ | ⟨c', hU₁, hV⟩
    · have hS' : Sec72.Free (Rt T (i + 1)) 10 S'' :=
        free_infix (sh fD₃) ⟨a', [], by rw [hD₃, List.append_nil]⟩
      rw [hc, f2, zero20 (short_pair T h3 (sh fE₃) hS')]
      exact Nat.zero_le _
    · have hc' : c' <:+: U := ⟨E₂, D₁, by rw [hU', hU₁]⟩
      have b₁ := left (V := c' ++ D₃) (sh fE₃)
      have b₂ := right (U := c') (sh fD₃)
      have b₃ := mono hc'
      rw [hc, f2, hV]
      omega
  ·
    obtain ⟨L₁, F₁, F₃, triF, g1, g2⟩ :=
      h12 i hi A L hA ⟨U ++ Rr, by rw [he, List.append_assoc]⟩
    obtain ⟨fF₁, -, fF₃⟩ := hS F₁ [] F₃ triF
    have hXm : FreeGroup.invRev (T.can i L) ∈ T.Can i :=
      T.invRev_mem_can h7 hi (T.can_mem i hi L)
    have hYm : T.can i (L ++ U) ∈ T.Can i := T.can_mem i hi _
    set d := T.dec i (FreeGroup.invRev (T.can i L)) (T.can i (L ++ U)) with hd
    obtain ⟨triG, hX', hY', hred, hcan⟩ := T.ih10 i hi _ _ hXm hYm
    obtain ⟨-, -, fG₃⟩ := hS _ _ _ triG
    have hc : T.can i U = T.can i (FreeGroup.invRev (T.can i L) ++ T.can i (L ++ U)) := by
      apply (T.cls_eq_iff hi).mp
      rw [T.cls_append, T.cls_invRev, T.cls_can hi, T.cls_can hi, T.cls_append]
      group
    have hL₁ : L₁ <+: L := ⟨F₁, g1.symm⟩
    have hP₁ : P₁ <+: L := ⟨c', hL.symm⟩
    rcases le_total L₁.length P₁.length with hl | hl
    · obtain ⟨Q, hQ⟩ := List.prefix_of_prefix_length_le hL₁ hP₁ hl
      have hF : F₁ = Q ++ c' := by
        have : L₁ ++ F₁ = L₁ ++ (Q ++ c') := by rw [← g1, hL, ← hQ, List.append_assoc]
        exact List.append_cancel_left this
      have sQ : Sec72.Free (Rt T (i + 1)) 10 Q :=
        free_infix (sh fF₁) ⟨[], c', by rw [hF, List.nil_append]⟩
      have hXe : FreeGroup.invRev (T.can i L) = FreeGroup.invRev F₃ ++ FreeGroup.invRev L₁ := by
        rw [g2, FreeGroup.invRev_append]
      have hYe : T.can i (L ++ U) = L₁ ++ (Q ++ D₃) := by rw [e2, ← hQ, List.append_assoc]
      obtain ⟨h1, h2⟩ := cancel_common' (X₀ := FreeGroup.invRev F₃) (W := L₁) (Y₀ := Q ++ D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have sA : Sec72.Free (Rt T (i + 1)) 10 d.A' :=
        free_infix (free_invRev (rt_inv T h3) (sh fF₃)) ((List.prefix_append _ _).trans h1).isInfix
      rw [hc, hcan]
      exact pairs (short_pair T h3 sA (sh fG₃))
        (free_infix (short_pair T h3 sQ (sh fD₃)) ((List.suffix_append _ _).trans h2).isInfix)
    · obtain ⟨Q', hQ'⟩ := List.prefix_of_prefix_length_le hP₁ hL₁ hl
      have hc' : c' = Q' ++ F₁ := by
        have : P₁ ++ c' = P₁ ++ (Q' ++ F₁) := by rw [← hL, g1, ← hQ', List.append_assoc]
        exact List.append_cancel_left this
      have sQ' : Sec72.Free (Rt T (i + 1)) 10 Q' :=
        free_infix (sh fD₁) ⟨[], F₁ ++ U, by rw [hD, hc']; simp⟩
      have hXe : FreeGroup.invRev (T.can i L) =
          (FreeGroup.invRev F₃ ++ FreeGroup.invRev Q') ++ FreeGroup.invRev P₁ := by
        rw [g2, ← hQ', FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]
      have hYe : T.can i (L ++ U) = P₁ ++ D₃ := e2
      obtain ⟨h1, h2⟩ := cancel_common' (X₀ := FreeGroup.invRev F₃ ++ FreeGroup.invRev Q')
        (W := P₁) (Y₀ := D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have s2 := short_pair T h3 (free_invRev (rt_inv T h3) (sh fF₃))
        (free_invRev (rt_inv T h3) sQ')
      rw [hc, hcan, List.append_assoc]
      exact pairs (free_infix s2 ((List.prefix_append _ _).trans h1).isInfix)
        (short_pair T h3 (sh fG₃) (free_infix (sh fD₃) ((List.suffix_append _ _).trans h2).isInfix))

/-- (17.E) The product in the previous rank is a prefix, one short
output side, and a suffix. Only one cut has the full cost. -/
theorem product_bound (T : Tower m n 10 0 R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) {c : ℕ} (φ : Wd m → ℕ)
    (mono : ∀ {U V : Wd m}, U <:+: V → φ U ≤ φ V)
    (cut : ∀ U V, φ (U ++ V) ≤ φ U + φ V + c)
    (right : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 V → φ (U ++ V) ≤ φ U + 10)
    (X Y : Wd m) : φ (T.can i (X ++ Y)) ≤ φ (T.can i X) + φ (T.can i Y) + (c+10) := by
  obtain ⟨A, D₁, D₂, D₃, B, Z, tri, hX, hY, -, h⟩ :=
    T.ih10_exists hi (T.can_mem i hi X) (T.can_mem i hi Y)
  have hD₃ := (T.sideFree_zero i h3 _ _ _ tri).2.2
  have hA : A <:+: T.can i X := ⟨[], D₁ ++ Z, by rw [hX, List.nil_append, List.append_assoc]⟩
  have hB : B <:+: T.can i Y := ⟨FreeGroup.invRev Z ++ D₂, [], by rw [hY, List.append_nil]⟩
  have c₁ := mono hA
  have c₂ := mono hB
  have c₃ := right (U := A) ((tfree_iff T i D₃).mp hD₃)
  have c₄ := cut (A ++ D₃) B
  rw [T.can_append_can hi] at h
  rw [h]
  omega

/-- The power estimate of (17.E). At exponent zero nonnegative
superadditivity at the empty word forces its cost to be zero. -/
theorem power_bound (T : Tower m n 10 0 R) (hn : 110 ≤ n) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) {c : ℕ} (φ : Wd m → ℕ)
    (mono : ∀ {U V : Wd m}, U <:+: V → φ U ≤ φ V)
    (cut : ∀ U V, φ (U ++ V) ≤ φ U + φ V + c)
    (right : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 V → φ (U ++ V) ≤ φ U + 10)
    (add : ∀ X Y, φ X + φ Y ≤ φ (X ++ Y))
    (A : Wd m) (j : ℕ) :
    φ (T.can i (List.replicate j A).flatten) ≤ j * (φ (T.can i A) + (c+10)) := by
  induction j with
  | zero =>
    have z := add [] []
    rw [List.nil_append] at z
    rw [List.replicate_zero, List.flatten_nil, T.can_nil hn hi, Nat.zero_mul]
    omega
  | succ j ih =>
    have c := product_bound T hi h3 φ mono cut right (List.replicate j A).flatten A
    rw [Sec72.flatten_replicate_succ, Nat.succ_mul]
    omega

/-- A rotated word repeated j times fits in j+1 copies of the original. -/
theorem rotation_infix {α : Type*} (A : List α) (q j : ℕ) :
    (List.replicate j (A.rotate q)).flatten <:+: (List.replicate (j + 1) A).flatten := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨A.take (q % A.length), A.drop (q % A.length), ?_⟩
  rw [← Sec72.pow_split, List.take_append_drop]

/-- (17.F) All rotations are controlled for *every* stabilized representation.
Choosing j = (γ + 1) times the upper slope, plus 1, avoids a real limit. -/
theorem period_bound (T : Tower m n 10 0 R) (hn : 110 ≤ n) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) {c : ℕ} (φ : Wd m → ℕ)
    (mono : ∀ {U V : Wd m}, U <:+: V → φ U ≤ φ V)
    (cut : ∀ U V, φ (U ++ V) ≤ φ U + φ V + c)
    (right : ∀ {U V}, Sec72.Free (Rt T (i + 1)) 10 V → φ (U ++ V) ≤ φ U + 10)
    (add : ∀ X Y, φ X + φ Y ≤ φ (X ++ Y))
    {A Tw At S : Wd m} {γ : ℕ}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K A).flatten =
      Tw ++ (List.replicate (K - γ) At).flatten ++ S) :
    ∀ q, φ (At.rotate q) ≤ φ (T.can i A) + (c+10) := by
  intro q
  have lo : ∀ j : ℕ, j * φ (At.rotate q) ≤ φ (List.replicate j (At.rotate q)).flatten := by
    intro j
    induction j with
    | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ j ih =>
      have h := add (List.replicate j (At.rotate q)).flatten (At.rotate q)
      rw [Sec72.flatten_replicate_succ, Nat.succ_mul]
      omega
  let B := φ (T.can i A) + (c+10)
  let j := (γ + 1) * B + 1
  have occ : (List.replicate j (At.rotate q)).flatten <:+:
      T.can i (List.replicate (γ + 1 + j) A).flatten := by
    rw [hcan (γ + 1 + j) (by omega), show γ + 1 + j - γ = j + 1 by omega]
    exact (rotation_infix At q j).trans ⟨Tw, S, rfl⟩
  have h : j * φ (At.rotate q) ≤ (γ + 1 + j) * B :=
    (lo j).trans ((mono occ).trans (power_bound T hn hi h3 φ mono cut right add A _))
  change φ (At.rotate q) ≤ B
  by_contra hbad
  have step : j * (B + 1) ≤ j * φ (At.rotate q) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul (γ + 1) j B] at h
  rw [Nat.mul_succ] at step
  have hj : j = (γ + 1) * B + 1 := rfl
  omega

end Burnside253
