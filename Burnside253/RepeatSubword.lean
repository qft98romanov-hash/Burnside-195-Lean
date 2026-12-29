-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.
import Burnside253.RepeatPack

/-!
# Canonicalizing a subword, §12.2 (17.D)

Adapted for the integer potential from M. Matveeva, BurnsideOdd/Section72l.lean,
`cancel_common'` and `can_sub_split`, commit 45336ab361e6a1723b88e46ee911ce49f8bb3781.
GPL-3.0-only. The equalities for the words are kept, but the estimates use only
the two costs for a cut, monotonicity, and vanishing on words free of 10th powers.
No axiom about canonicalization at the next rank is assumed.
-/

namespace Burnside253.Pack10

open BurnsideOdd BurnsideOdd.S72

variable {m n : ℕ} {R : ℕ∞}


def Pair10 (L : Set (Wd m)) (W : Wd m) : Prop :=
  ∃ X Y, Sec72.Free L 10 X ∧ Sec72.Free L 10 Y ∧ W <:+: X ++ Y

private theorem joined {L : Set (Wd m)} {U V : Wd m}
    (a : Sec72.Free L 10 U) (b : Sec72.Free L 10 V) : Pair10 L (U++V) :=
  ⟨U,V,a,b,List.infix_rfl⟩

private theorem trim {L : Set (Wd m)} {U V : Wd m}
    (a : Pair10 L U) (b : V <:+: U) : Pair10 L V := by
  obtain ⟨X,Y,h,k,t⟩ := a
  exact ⟨X,Y,h,k,b.trans t⟩

private theorem together {L : Set (Wd m)} (rot : ∀ a ∈ L, ∀ k, a.rotate k ∈ L)
    {E F : Wd m} (e : Pair10 L E) (f : Pair10 L F) : score L (E ++ F) ≤ 30 := by
  obtain ⟨X,Y,x,y,sub⟩ := e
  obtain ⟨Z,W,z,w,t⟩ := f
  have ef : score L E ≤ 10 := by
    apply (mono L sub).trans
    have a := right (X:=X) rot y
    rw [zero rot (by decide) x] at a
    exact a
  obtain ⟨U,V,rfl,hu,hv⟩ := infix_append_split t
  have aa := right (X:=E) rot (free_infix z hu)
  have bb := right (X:=E++U) rot (free_infix w hv)
  rw [← List.append_assoc]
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

theorem subword (T : Tower m n 10 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i + 1))
    {A U : Wd m} (hA : A ∈ T.Can i) (hin : U <:+: A) :
    score (Rt T (i+1)) (T.can i U) ≤ max 30 (score (Rt T (i+1)) U + 20) := by
  let φ := score (Rt T (i+1))
  change φ _ ≤ max 30 (φ U + 20)
  have rot := rt_rot T h3
  obtain ⟨L, Rr, he'⟩ := hin
  have he := he'.symm
  have hS : T.SideFree i := T.sideFree_zero i h3
  have sh : ∀ {D : Wd m}, T.Free i D → Sec72.Free (Rt T (i + 1)) 10 D :=
    fun hD => (tfree_iff T i _).mp hD

  have pairs : ∀ {E F : Wd m}, Pair10 (Rt T (i + 1)) E →
      Pair10 (Rt T (i + 1)) F → φ (E ++ F) ≤ max 30 (φ U + 20) := by
    intro E F hE hF
    exact le_trans (together rot hE hF) (le_max_left ..)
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
      rw [hc,f2]
      have a := right (X:=E₃) rot hS'
      rw [zero rot (by decide) (sh fE₃)] at a
      exact a.trans (by omega)
    · have hc' : c' <:+: U := ⟨E₂, D₁, by rw [hU', hU₁]⟩
      have b₁ := left (Y:=c' ++ D₃) rot (sh fE₃)
      have b₂ := right (X:=c') rot (sh fD₃)
      have b₃ := mono (Rt T (i+1)) hc'
      rw [hc, f2, hV]
      unfold φ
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
      exact pairs (joined sA (sh fG₃))
        (trim (joined sQ (sh fD₃)) ((List.suffix_append _ _).trans h2).isInfix)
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
      have s2 := joined (free_invRev (rt_inv T h3) (sh fF₃))
        (free_invRev (rt_inv T h3) sQ')
      rw [hc, hcan, List.append_assoc]
      exact pairs (trim s2 ((List.prefix_append _ _).trans h1).isInfix)
        (joined (sh fG₃) (free_infix (sh fD₃) ((List.suffix_append _ _).trans h2).isInfix))

end Burnside253.Pack10
