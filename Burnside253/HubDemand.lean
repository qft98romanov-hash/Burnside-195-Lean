-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubCriterion
import Burnside253.VertexList

/-! # Initial configurations from a demand, before the language is chosen

Corollary 3.7 on the old rank gives a word with twenty literal copies
and identifies both end classes. Splicing at the two ten-copy halves
gives every exponent at least ten. The selected relators suffice for
the estimate at the ends and for indexing the actual initial word. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i w K : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R} {a : Wd m}

/-- Version of the power shape requiring no tower at i+1. -/
private theorem old_shape (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : (i : ℕ∞) ≤ R) (prim : Primitive a) (red : CycRed a)
    (fresh : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j)
    {F G : Wd m} (occ : F ++ (List.replicate 10 a).flatten ++ G ∈ T.Can i) :
    ∃ L U, ∀ q, 10 ≤ q → T.can i (List.replicate (q+20) a).flatten =
      L ++ (List.replicate q a).flatten ++ U := by
  obtain ⟨U,L,hu,hl,_,_,cut⟩ := T.cor_3_7 h7 h11 h12 i hi prim red fresh
  have big := h11 i hi a F G F G prim red fresh occ occ 40 (by decide)
  have middle := cut F [] G 20 20 (by decide) (by decide) (by
    rw [List.append_nil,List.append_assoc F,← rp_add]; exact big)
  rw [List.append_nil,List.append_nil,← rp_add] at middle
  let X := (List.replicate 10 a).flatten
  have both : L ++ X ++ X ++ U ∈ T.Can i := by
    rw [← middle]; exact T.can_mem i hi _
  have left : L ++ X ++ (X++U) ∈ T.Can i := by
    rw [← List.append_assoc]; exact both
  refine ⟨L,U,?_⟩
  intro q hq
  have can := h11 i hi a L (X++U) (L++X) U prim red fresh left both q hq
  apply T.can_eq_of_cls_mem hi can
  rw [T.cls_append,T.cls_append,hl,hu,T.cls_pow,T.cls_pow,T.cls_pow,
      ← pow_add,← pow_add,show 10+q+10=q+20 by omega]

/-- A sample yields the entire normalized family at the old rank. Only
IH3 and root overlap refer to the selected list at the next rank. -/
theorem Sample.old_family (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hw : 21 ≤ w) (hk : 42 ≤ K) (s : Sample T i w K a) :
    ∃ L U, ∀ q, 10 ≤ q → T.can i (List.replicate (q+20) a).flatten =
      L ++ (List.replicate q a).flatten ++ U ∧
      Bounded T (i+1) w (L ++ (List.replicate q a).flatten ++ U) := by
  have bd := cube h3 s.live (by omega : 2 ≤ w) s.size
  obtain ⟨b,hb,_,pre,suf⟩ := s.mark
  let P := (List.replicate 21 b).flatten
  have hf : FracPower b P := ⟨21,List.infix_refl _⟩
  have pre' : P <+: a := (S41.pow_prefix_pow b (by omega : 21 ≤ K-21)).trans pre
  obtain ⟨A,hA,F,G,rfl⟩ := s.old
  have red : CycRed a := T.isReduced_append_self_of_pow (by decide : 2 ≤ 10)
    hi (List.infix_append F _ G) hA
  have fresh : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j := by
    intro j hj h
    apply s.live
    rw [← Tower.mk_flatten_replicate]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨j,by omega,h⟩)
  obtain ⟨L,U,h⟩ := old_shape h7 h11 h12 hi s.prim red fresh hA
  refine ⟨L,U,?_⟩
  intro q hq
  refine ⟨h q hq,?_⟩
  rw [← h q hq]
  have can := h11 i hi _ _ _ _ _ s.prim red fresh hA hA (q+20) (by omega)
  have start := S41.pow_prefix_pow a (by omega : 1 ≤ q+20)
  rw [S41.pow_one] at start
  have stop : a <:+ (List.replicate (q+20) a).flatten :=
    ⟨(List.replicate (q+19) a).flatten,Sec72.flatten_replicate_succ _ _ |>.symm⟩
  exact normalize T hn hi h7 h12 h3 h5 h9 can (List.infix_append F _ G)
    hb hf (length_flatten_replicate _ _) (pre'.trans start) (suf.trans stop)
    (by conv => rhs; rw [length_flatten_replicate]
        exact Nat.mul_le_mul (by omega : 2 ≤ q+20) pre'.length_le)
    hw (bd _)

end Burnside253.Pair

