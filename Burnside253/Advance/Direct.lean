-- SPDX-License-Identifier: GPL-3.0-only
import BurnsideOdd.Section72c
import BurnsideOdd.Section8b
namespace Burnside253.Direct
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {α : Type*}

private theorem strip {A : List α} (ha : A ≠ []) (Z : List α) :
    ∃ j Q, Z = (List.replicate j A).flatten ++ Q ∧ ¬ A <+: Q := by
  by_cases e : A <+: Z
  · obtain ⟨W,hW⟩ := e
    have smaller : W.length < Z.length := by
      rw [← hW,List.length_append]
      have := List.length_pos_iff.mpr ha
      omega
    obtain ⟨j,Q,e,h⟩ := strip ha W
    exact ⟨j+1,Q,by rw [← hW,e,List.replicate_succ,List.flatten_cons,List.append_assoc],h⟩
  · exact ⟨0,Z,by simp,e⟩
termination_by Z.length

private theorem segment {X Y W P D Q : List α} (h : P ++ D ++ Q = X ++ Y ++ W)
    (l : X.length ≤ P.length) (r : W.length ≤ Q.length) : D <:+: Y := by
  have pre : X <+: P ++ D ++ Q := by rw [h,List.append_assoc]; exact List.prefix_append _ _
  have pre' : P <+: P ++ D ++ Q := by rw [List.append_assoc]; exact List.prefix_append _ _
  obtain ⟨F,eq⟩ := List.prefix_of_prefix_length_le pre pre' l
  have suf : W <:+ P ++ D ++ Q := by rw [h]; exact List.suffix_append _ _
  obtain ⟨G,eq'⟩ := List.suffix_of_suffix_length_le suf (List.suffix_append _ _) r
  refine ⟨F,G,?_⟩
  rw [← eq,← eq'] at h
  rw [← List.append_assoc] at h
  have e := List.append_cancel_right h
  simp only [List.append_assoc] at e ⊢
  exact List.append_cancel_left e

/-- The growth of a long power by 2τ+1 copies forces τ literal copies
either in the triangle side or in the unchanged right factor. -/
theorem extract {A P Z X D B : List α} {τ : ℕ} (ha : A ≠ [])
    (pre : X <+: P ++ Z)
    (out : P ++ (List.replicate (2*τ+1) A).flatten ++ Z = X ++ D ++ B) :
    (List.replicate τ A).flatten <:+: D ∨ (List.replicate τ A).flatten <:+: B := by
  obtain ⟨j,Q,rfl,stop⟩ := strip ha Z
  let H := P ++ (List.replicate j A).flatten
  let V := (List.replicate τ A).flatten
  change X <+: P ++ ((List.replicate j A).flatten ++ Q) at pre
  rw [← List.append_assoc] at pre
  change X <+: H ++ Q at pre
  have eq : H ++ A ++ V ++ (V ++ Q) = X ++ D ++ B := by
    rw [←out]
    have move : (List.replicate (2*τ+1) A).flatten ++ (List.replicate j A).flatten =
        (List.replicate j A).flatten ++ (List.replicate (2*τ+1) A).flatten := by
      rw [←flatten_replicate_add,←flatten_replicate_add,Nat.add_comm (2*τ+1)]
    unfold H V
    conv_rhs => rw [List.append_assoc,← List.append_assoc _ _ Q,move,
      List.replicate_succ,List.flatten_cons,show 2*τ=τ+τ by omega,flatten_replicate_add]
    simp only [List.append_assoc]
  by_cases big : (V ++ Q).length ≤ B.length
  · right
    have h : B <:+ H ++ A ++ V ++ (V ++ Q) := by rw [eq];exact List.suffix_append _ _
    exact (List.prefix_append V Q).isInfix.trans
      (List.suffix_of_suffix_length_le (List.suffix_append _ _) h big).isInfix
  left
  apply segment eq _ (by omega)
  by_contra! bad
  have h : X <+: H ++ A ++ V ++ (V ++ Q) := by
    rw [eq,List.append_assoc]; exact List.prefix_append _ _
  have a : H ++ A <+: H ++ A ++ V ++ (V ++ Q) := by
    rw [List.append_assoc (H ++ A)]; exact List.prefix_append _ _
  obtain ⟨W,hW⟩ := (List.prefix_of_prefix_length_le a h bad.le).trans pre
  rw [List.append_assoc] at hW
  exact stop ⟨W,List.append_cancel_left hW⟩

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ⊤)

/-- At rank i, a primitive period witnessing the eventual powers of U
can be read off a single canonical word of exponent 2τ+1. -/
theorem witness (i : ℕ) (U : Wd m) (hn : FreeGroup.mk U ^ n ∉ T.toTower.N i) :
    ∃ A a : Wd m, ∃ k : ℕ, Conj (T.toTower.N i) U A ∧ Primitive a ∧
      A = (List.replicate k a).flatten ∧
      (List.replicate τ a).flatten <:+: T.can i (List.replicate (2*τ+1) U).flatten := by
  obtain ⟨K,M,W,Z,A,hK,disp,conj⟩ := T.ih13 i le_top U hn
  have hc : Conj (T.toTower.N i) U A := conj
  have ha : FreeGroup.mk A ^ n ∉ T.toTower.N i := fun h => hn (conj_pow_mem hc h)
  have ne := ne_nil_of_pow_not_mem ha
  obtain ⟨a,k,hp,hk,he⟩ := S41.exists_primitive_root _ A le_rfl ne
  refine ⟨A,a,k,hc,hp,he,?_⟩
  let b := 2*τ+1
  obtain ⟨X,D₁,D₂,D₃,B,Y,tri,hX,hB,-,prod⟩ := T.toTower.ih10_exists (rk_top i)
    (T.toTower.can_mem i le_top (List.replicate M U).flatten)
    (T.toTower.can_mem i le_top (List.replicate b U).flatten)
  rw [T.toTower.can_append_can (rk_top i),←flatten_replicate_add,disp _ (by omega),
    show M+b-K=M-K+b by omega,flatten_replicate_add,←List.append_assoc W] at prod
  rw [disp M le_rfl] at hX
  have pre : X <+: W ++ (List.replicate (M-K) A).flatten ++ Z :=
    ⟨D₁++Y, by rw [hX,List.append_assoc]⟩
  have sub : (List.replicate τ a).flatten <+: (List.replicate τ A).flatten := by
    rw [he,S41.pow_mul]
    exact S41.pow_prefix_pow _ (Nat.le_mul_of_pos_right _ hk)
  rcases extract ne pre prod with hD|h
  · have f := tri.2.2.1.2
    exfalso
    apply f a hp _ (sub.isInfix.trans hD)
    intro j _ hj mem
    apply ha
    rw [he]
    exact pow_mem_of_root (by omega) mem
  · change (List.replicate τ a).flatten <:+: T.can i (List.replicate b U).flatten
    rw [hB]
    exact (sub.isInfix.trans h).trans List.infix_append_right

/-- It is enough that the canonical (2τ+1)-st power be permanent from
one rank onwards. No transfer of the eventual periods is needed. -/
theorem power (hτ : 2 ≤ τ) (hn : 1 ≤ n)
    (spec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r)
    (U : Wd m) (i : ℕ)
    (fixed : ∀ j, T.can i (List.replicate (2*τ+1) U).flatten ∈ T.Can j) :
    ∃ r, FreeGroup.mk U ^ n ∈ T.toTower.N r := by
  by_cases done : FreeGroup.mk U ^ n ∈ T.toTower.N i
  · exact ⟨i,done⟩
  obtain ⟨A,a,k,hc,hp,he,hit⟩ := witness T i U done
  obtain ⟨r,hr⟩ := T.lemma_8_5 spec hτ hn a hp (fun j => ⟨_,fixed j,hit⟩)
  refine ⟨max i r,conj_pow_mem (conj_mono (T.toTower.N_mono (Nat.le_max_left i r)) hc) ?_⟩
  rw [he]
  exact pow_mem_of_root (Nat.le_max_right i r) hr

#print axioms Burnside253.Direct.power
end Burnside253.Direct
