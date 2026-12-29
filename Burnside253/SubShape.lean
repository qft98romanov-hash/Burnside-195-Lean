-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LocalGeometry

/-! A geometric version of Burnside253.subword_bound. Adapted from
M. Matveeva, BurnsideOdd/Section72l.lean, via Burnside253/Subword.lean.
The inequalities for a potential are replaced by literal decompositions.
The interior is either an infix of the original word or the whole
canonical word with a uniform bound independent of the input. -/
namespace Burnside253.LocalGeometry
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72
variable {m n k : ℕ} {R : ℕ∞}

private theorem cancel_common_prefix {X₀ Y₀ W A' G₁ Z G₂ B' : Wd m}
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

/-- A subword either retains its middle with two short sides, or
normalization consumes the middle and leaves two pairs of short sides. -/
theorem subword_pieces (T : Tower m n 10 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i + 1))
    {A U : Wd m} (hA : A ∈ T.Can i) (hin : U <:+: A) :
    (∃ L V R : Wd m, T.can i U = L ++ V ++ R ∧
      Sec72.Free (Rt T (i+1)) 10 L ∧ V <:+: U ∧ Sec72.Free (Rt T (i+1)) 10 R) ∨
    (∃ X Y : Wd m, T.can i U = X ++ Y ∧ Sec72.Free (Rt T (i+1)) 20 X ∧
      Sec72.Free (Rt T (i+1)) 20 Y) := by
  obtain ⟨L, Rr, he'⟩ := hin
  have he := he'.symm
  have hS : T.SideFree i := T.sideFree_zero i h3
  have sh : ∀ {D : Wd m}, T.Free i D → Sec72.Free (Rt T (i + 1)) 10 D :=
    fun hD => (tfree_iff T i _).mp hD
  have pairs : ∀ {E F : Wd m}, Sec72.Free (Rt T (i + 1)) 20 E →
      Sec72.Free (Rt T (i + 1)) 20 F →
      ∃ X Y : Wd m, E ++ F = X ++ Y ∧ Sec72.Free (Rt T (i + 1)) 20 X ∧
        Sec72.Free (Rt T (i + 1)) 20 Y :=
    fun {E F} hE hF => ⟨E, F, rfl, hE, hF⟩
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
      exact Or.inl ⟨E₃, [], S'', by rw [hc, f2, List.append_nil],
        sh fE₃, ⟨[], U, by simp⟩, hS'⟩
    · have hc' : c' <:+: U := ⟨E₂, D₁, by rw [hU', hU₁]⟩
      exact Or.inl ⟨E₃, c', D₃, by rw [hc, f2, hV, List.append_assoc],
        sh fE₃, hc', sh fD₃⟩
  · right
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
      obtain ⟨h1, h2⟩ := cancel_common_prefix (X₀ := FreeGroup.invRev F₃) (W := L₁) (Y₀ := Q ++ D₃)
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
      obtain ⟨h1, h2⟩ := cancel_common_prefix (X₀ := FreeGroup.invRev F₃ ++ FreeGroup.invRev Q')
        (W := P₁) (Y₀ := D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have s2 := short_pair T h3 (free_invRev (rt_inv T h3) (sh fF₃))
        (free_invRev (rt_inv T h3) sQ')
      rw [hc, hcan, List.append_assoc]
      exact pairs (free_infix s2 ((List.prefix_append _ _).trans h1).isInfix)
        (short_pair T h3 (sh fG₃) (free_infix (sh fD₃) ((List.suffix_append _ _).trans h2).isInfix))

/-- Canonicalization at the old rank preserves the input cutoff
in the middle and charges at most ten periods at either end. -/
theorem subshape (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k) {A U : Wd m} {cap : ℕ}
    (hA : A ∈ T.Can k) (hin : U <:+: A) (fit : Fits (roots D n) (n+cap) A) :
    ∃ L V R, T.can k U = L ++ V ++ R ∧ Fits (roots D n) 20 L ∧
      Fits (roots D n) (n+cap) V ∧ Fits (roots D n) 20 R := by
  have h3 := selected_ih3 T D (by omega) sel
  rw [← setData_Can_of_le T D le_rfl] at hA
  rw [← setData_can_of_le T D le_rfl]
  have short {t : ℕ} {E : Wd m}
      (h : Sec72.Free (Rt (setData T D).toTower (k+1)) t E) :
      Fits (roots D n) (2*t) E := by
    rw [← rt_eq T D]
    intro a ha u hu hf
    have len := Sec72.Free.bnd (rt_rot _ h3) ha h u hu hf
    rw [Nat.mul_assoc]
    omega
  let S := setData T D
  rcases subword_pieces S.toTower S.ih7 S.ih12 le_rfl h3 hA hin with
    ⟨L,V,R,eq,l,sub,r⟩ | ⟨X,Y,eq,x,y⟩
  · exact ⟨L,V,R,eq,short l,fit.infix (sub.trans hin),short r⟩
  · have empty : Fits (roots D n) 20 [] := by
      intro a ha u hu hf
      have := hu.length_le
      rw [List.length_nil] at this
      omega
    exact ⟨[],X++Y,[],by rw [List.nil_append,List.append_nil,eq],empty,
      ((short x).append (short y)).mono (by omega),empty⟩

end Burnside253.LocalGeometry
