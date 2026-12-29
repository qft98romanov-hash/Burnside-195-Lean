-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawReturnFirst

/-! Extension to the actual right cut of the surviving complementary
segment. The suffix of the comparison prefix and all newly attached
letters belong to the designated maximal image. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open FreeGroup (invRev)
variable {m n k x m₀ : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {L U R a S X G Y Z I P Q A B C V H : Wd m}
local notation "cv" => T.toTower.cls k

/-- Remove the two tails from the first product. -/
theorem Ready.same_first (_h : Ready T D L U R a S)
    (cls : cv Z = cv (L++(invRev (List.replicate n a).flatten).take x))
    (can : Z++(invRev (List.replicate n a).flatten).drop x++invRev L ∈ T.Can k) :
    T.can k (L++invRev (List.replicate n a).flatten++invRev L) =
      Z++(invRev (List.replicate n a).flatten).drop x++invRev L := by
  apply T.toTower.can_eq_of_cls_mem le_rfl can
  rw [T.toTower.cls_append k (Z++_) _,T.toTower.cls_append k Z _,
    cls,←T.toTower.cls_append,←T.toTower.cls_append,List.append_assoc L ((invRev (List.replicate n a).flatten).take x),List.take_append_drop]

/-- A common suffix up to the end of V belongs entirely to the
maximal image. The right extension Q is aligned before invoking
maximality, so the comparison uses the prescribed occurrence. -/
private theorem image_suffix (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a)
    (pow : A++V++B = (List.replicate n a).flatten)
    (lv : 11*a.length ≤ V.length)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y)
    (old : H <:+ A++V) (out : H <:+ X++P++V) :
    H.length ≤ P.length+V.length := by
  by_contra! bad
  have common : P++V <:+ X++P++V := ⟨X,(List.append_assoc ..).symm⟩
  obtain ⟨K,hk⟩ := List.suffix_of_suffix_length_le common out (by rw [List.length_append];omega)
  obtain ⟨X',hx⟩ := out
  have split : X = X'++K := by
    rw [←hk,←List.append_assoc X' K,List.append_assoc X] at hx
    exact (List.append_cancel_right hx).symm
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,_,ext,_,_⟩ := align hn rt ((at_root sel hn).mp hb) pow lv fr
  obtain ⟨J,hj⟩ := old
  obtain ⟨J',hj'⟩ := ext
  have f : FracPower a (K++(P++V++Q)++[]) := by
    refine ⟨n+N,J,J',?_⟩
    rw [flatten_replicate_add,←pow,List.append_assoc (A++V),←hj',←hj,←hk]
    simp only [List.append_assoc,List.append_nil]
  have nil := (hm.2 K [] X' Y split (List.nil_append _).symm
    ⟨a,(at_root sel hn).mpr rt,f⟩).1
  rw [←hk,nil,List.nil_append,List.length_append] at bad
  omega

/-- Literal suffix when the partial interval is followed by the rest
of a prefix. No endpoint is required to be strictly internal. -/
private theorem cut_suffix (pw : C = A++B) (le : m₀ ≤ x) (bound : x ≤ A.length) :
    Transport.part C m₀ x ++ A.drop x <:+ A := by
  have part : C.take m₀ ++ Transport.part C m₀ x = C.take x := by
    refine List.append_cancel_right (show _ ++ C.drop x = _ ++ C.drop x from ?_)
    rw [Transport.join C le,List.take_append_drop]
  refine ⟨C.take m₀,?_⟩
  rw [←List.append_assoc,part,pw,List.take_append_of_le_length bound,List.take_append_drop]

/-- Return the literal prefix through the same cut as the old first
product, together with its position inside the maximal turned image. -/
theorem Ready.extension_more (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y)
    (short : x + U.length + 10*a.length ≤ n*a.length)
    (cls : cv Z = cv (L++(invRev (List.replicate n a).flatten).take x))
    (can : Z++(invRev (List.replicate n a).flatten).drop x++invRev L ∈ T.Can k)
    (sub : Transport.part (invRev (List.replicate n a).flatten) m₀ x <:+ Z)
    (le : m₀ ≤ x) :
    ∃ t, n*a.length < t + U.length + 10*a.length ∧ t ≤ n*a.length ∧
      Z++Transport.part (invRev (List.replicate n a).flatten) x t <+: X++G ∧
      X.length+(x-m₀) ≤ Z.length := by
  obtain ⟨A,V,B,P,Q,pow,out,first,_,loss,_,big⟩ := h.first sel corr
  let C := invRev (List.replicate n a).flatten
  have sz : C.length = n*a.length := by unfold C;rw [FreeGroup.invRev_length,
    length_flatten_replicate]
  have length := congrArg List.length pow
  change C.length = _ at length
  rw [sz,List.length_append,List.length_append] at length
  let t := (A++V).length
  have lt : t = A.length+V.length := List.length_append
  have enough : x ≤ (A++V).length := by change x ≤ t;omega
  have old := h.same_first cls can
  rw [first] at old
  have attached : Z++(A++V).drop x = X++P++V := by
    have rest := (List.append_cancel_right old).symm
    rw [pow,List.drop_append_of_le_length enough,←List.append_assoc Z] at rest
    exact List.append_cancel_right rest
  have attach : Transport.part C x t = (A++V).drop x := by
    unfold Transport.part C
    rw [pow,List.drop_append_of_le_length enough,
      show t-x = ((A++V).drop x).length by rw [List.length_drop],List.take_left]
  refine ⟨t,by omega,by omega,?_,?_⟩
  · change Z++Transport.part C x t <+: _
    rw [attach,attached,out]
    exact ⟨Q,by simp only [List.append_assoc]⟩
  have hm := corr.1
  rw [out] at hm
  have pw : A++V++B = (List.replicate n (invRev a)).flatten :=
    pow.symm.trans (S41.invRev_pow ..)
  have left := cut_suffix pow le enough
  have right : Transport.part C m₀ x ++ (A++V).drop x <:+ X++P++V := by
    obtain ⟨K,pr⟩ := sub
    refine ⟨K,?_⟩
    rw [←List.append_assoc,←attached]
    exact congrArg (· ++ (A++V).drop x) pr
  have bound := image_suffix h.pos sel (h.root.inverse le_rfl) pw
    (by rw [FreeGroup.invRev_length];exact big) hm left right
  have size := congrArg List.length attached
  change (Transport.part C m₀ x ++ (A++V).drop x).length ≤ _ at bound
  rw [List.length_append,Transport.size (show x ≤ C.length by omega)] at bound
  simp only [List.length_append] at size
  omega

theorem Ready.extension (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y)
    (short : x + U.length + 10*a.length ≤ n*a.length)
    (cls : cv Z = cv (L++(invRev (List.replicate n a).flatten).take x))
    (can : Z++(invRev (List.replicate n a).flatten).drop x++invRev L ∈ T.Can k)
    (sub : Transport.part (invRev (List.replicate n a).flatten) m₀ x <:+ Z)
    (le : m₀ ≤ x) :
    Z <+: X++G ∧ X.length+(x-m₀) ≤ Z.length := by
  obtain ⟨_,_,_,pre,inside⟩ := h.extension_more sel corr short cls can sub le
  exact ⟨(List.prefix_append _ _).trans pre,inside⟩

end Burnside253.Paths
