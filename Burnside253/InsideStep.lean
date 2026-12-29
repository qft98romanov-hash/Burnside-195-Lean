-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted from M. Matveeva's BurnsideOdd/Section72c.lean, 'shape_of_conj'.
-- December 2026. Left and right ends may be unrelated.
import Burnside253.InsideCut
import Burnside253.Global

/-! # Integrating the interior cut into rank induction

First deduce IH 13 on the reduced domain. Then use the stabilization
lemma at the new rank to recover the old interface at every parameter.
This direction uses no IH 13 at the new rank before it is proved. -/
namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
variable {m n i k d : ℕ} {R : ℕ∞}

/-- A stabilized literal period persists after multiplication on either
side by an arbitrary fixed word, with a possibly later starting index. -/
theorem context_shape (T : Tower m n 10 0 R) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    {a Y Lw Rw : Wd m} {γ : ℕ}
    (hc : ∀ M, γ ≤ M → T.can i (List.replicate M a).flatten =
      Lw ++ (List.replicate (M-γ) Y).flatten ++ Rw)
    (hne : FreeGroup.mk Y ^ n ∉ relN T.Rel i) (L U : Wd m) :
    ∃ (s : ℕ) (P Q : Wd m), ∀ M, s ≤ M →
      T.can i (L ++ (List.replicate M a).flatten ++ U) =
        P ++ (List.replicate (M-s) Y).flatten ++ Q := by
  obtain ⟨ρ, l, hρ, hl, e⟩ :=
    S41.exists_primitive_root _ Y le_rfl (ne_nil_of_pow_not_mem hne)
  have eq : ∀ N, (List.replicate N Y).flatten = (List.replicate (N*l) ρ).flatten :=
    fun N => by rw [e,S41.pow_mul]
  have rel : ∀ j, j ≤ i → (List.replicate n ρ).flatten ∉ T.Rel j := by
    intro j hj h
    apply hne
    rw [e]
    exact pow_mem_of_root hj h
  have ten := Nat.le_mul_of_pos_right 10 hl
  have can : Lw ++ (List.replicate 10 ρ).flatten ++
      ((List.replicate (10*l-10) ρ).flatten ++ Rw) ∈ T.Can i := by
    have h := T.can_mem i hi (List.replicate (γ+10) a).flatten
    rw [hc _ (by omega),show γ+10-γ=10 by omega,eq,
      show 10*l=10+(10*l-10) by omega,flatten_replicate_add] at h
    simpa only [List.append_assoc] using h
  have red : FreeGroup.IsReduced (ρ ++ ρ) := by
    rw [← S41.pow_two]
    exact (T.mem_can_isReduced hi can).infix
      ((S41.pow_prefix_pow ρ (by decide : 2 ≤ 10)).isInfix.trans (List.infix_append _ _ _))
  have lift (M : ℕ) (hM : γ ≤ M) :
      T.can i (L ++ (List.replicate M a).flatten ++ U) =
      T.can i ((L++Lw) ++ (List.replicate ((M-γ)*l) ρ).flatten ++ (Rw++U)) := by
    apply (T.cls_eq_iff hi).mp
    have z : (L++Lw) ++ (List.replicate ((M-γ)*l) ρ).flatten ++ (Rw++U) =
        L ++ T.can i (List.replicate M a).flatten ++ U := by
      rw [hc M hM,eq]
      simp only [List.append_assoc]
    rw [z]
    simp only [T.cls_append,T.cls_can hi]
  obtain ⟨j,W,Z,stable⟩ := stab T h7 h11 h12 hi hρ red rel can (L++Lw) (Rw++U)
  refine ⟨γ+j,W,(List.replicate (j*l-j) ρ).flatten ++ Z,?_⟩
  intro M hM
  have prod : (M-γ)*l = (M-(γ+j))*l+j*l := by
    rw [← Nat.add_mul];congr 1;omega
  have := Nat.le_mul_of_pos_right j hl
  rw [lift M (by omega), show (M-γ)*l = j+((M-(γ+j))*l+(j*l-j)) by omega,
    stable,flatten_replicate_add,eq]
  simp only [List.append_assoc]

/-- One consequence of IH 13 is the two-row statement with no size ceiling. -/
theorem any_rows (T : Tower m n 10 0 R) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (h13 : IH13At T (i+1)) (w : ℕ) : TwoRows T i w := by
  intro a L U _ hne _
  obtain ⟨K,M₀,A,B,Y,hK,h,hc⟩ := h13 a hne
  have hY : FreeGroup.mk Y ^ n ∉ relN T.Rel (i+1) := fun z =>
    hne (conj_pow_mem (show Conj (relN T.Rel (i+1)) a Y from hc) z)
  have shape (M : ℕ) (hM : M₀ ≤ M) :
      T.can (i+1) (List.replicate M a).flatten =
        (A ++ (List.replicate (M₀-K) Y).flatten) ++
          (List.replicate (M-M₀) Y).flatten ++ B := by
    rw [h M hM,show M-K=M₀-K+(M-M₀) by omega,flatten_replicate_add]
    simp only [List.append_assoc]
  obtain ⟨s,P,Q,sh⟩ := context_shape T h7 h11 h12 hi shape hY L U
  refine ⟨P,P++Y,fun M => (List.replicate (M-s) Y).flatten ++ Q,
    max 10 s, Nat.le_max_left _ _, ?_⟩
  intro M hM
  constructor
  · rw [sh _ (by omega), List.append_assoc]
  · rw [sh _ (by omega), show M+1-s = (M-s)+1 by omega,
      List.replicate_succ,List.flatten_cons]
    simp only [List.append_assoc]


/-- The new rank needs only the genuine normalized powers at bound k. -/
structure Input (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (k : ℕ) : Prop
    extends Step.Through12 T D where
  rows : Rows (setData T D).toTower i k

theorem new_period (p : Step.Parameters n k d)
    (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (h : Input T D k) :
    IH13At (setData T D).toTower (i+1) := by
  have hn : 110 ≤ n := le_trans (by decide) p.lower
  let U := Step.partialTower (le_trans (by decide) p.lower) T D h.toThrough12
  have desc := Step.descent_before_choice T D h.selected hn p.sum p.size p.margin
  have h5 : RootOverlap U.toTower i :=
    RootOverlap.ofSelection U.toTower (by omega) (Step.new_rel T D h.toThrough12)
  exact ih13_of_rows U.toTower hn U.h7 U.h11 U.h12 le_rfl h5
    ((setData T D).ih9 i le_rfl) (by have := p.margin; omega) desc h.rows

theorem input_of_rows (p : Step.Parameters n k d)
    (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (h : Input T D k) :
    Step.Input T D k := by
  let U := Step.partialTower (le_trans (by decide) p.lower) T D h.toThrough12
  exact ⟨h.toThrough12, any_rows U.toTower U.h7 U.h11 U.h12 le_rfl
    (new_period p T D h) (k+10)⟩

/-- With the old rank and the first twelve properties fixed, this identifies
the exact remaining statement for IH 13 at the selected rank. -/
theorem iff_period (p : Step.Parameters n k d)
    (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (h : Step.Through12 T D) :
    Rows (setData T D).toTower i k ↔ IH13At (setData T D).toTower (i+1) := by
  let U := Step.partialTower (le_trans (by decide) p.lower) T D h
  constructor
  · exact fun r => new_period p T D ⟨h,r⟩
  · intro h13
    exact rows_of_two (setData T D).toTower le_rfl le_rfl
      (any_rows U.toTower U.h7 U.h11 U.h12 le_rfl h13 k)

def Local (n k : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (j+1) → ∃ D, Input T D k

theorem infinite_of_local (p : Step.Parameters n k d)
    (ho : n % 2 = 1) (h : Local n k) : Infinite (Burnside 2 n) := by
  apply Burnside253.infinite_of_local p ho
  intro j T s
  obtain ⟨D,I⟩ := h j T s
  exact ⟨D,input_of_rows p T D I⟩

theorem odd_family (hn : 188 ≤ n) (ho : n % 2 = 1)
    (h : Local n ((n+83)/2)) : Infinite (Burnside 2 n) :=
  infinite_of_local (d := (n-83)/2) (by constructor <;> omega) ho h

theorem at235 (h : Local 235 159) : Infinite (Burnside 2 235) :=
  odd_family (by decide) (by decide) h

theorem at233 (h : Local 233 158) : Infinite (Burnside 2 233) :=
  odd_family (by decide) (by decide) h

theorem at231 (h : Local 231 157) : Infinite (Burnside 2 231) :=
  odd_family (by decide) (by decide) h

end Burnside253.Inside
