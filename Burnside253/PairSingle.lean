-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairWindow

/-! # One endpoint in the old quotient

The loop and the two contexts may be supplied by unrelated old words.
No retained vertex on the new output needs to be located. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {a B X Y Q : Wd m} {C : Set (Wd m)}

theorem Loop.initial (h : Loop C B Y) : B <+: Y++B := by
  obtain ⟨H,A,W,_,e⟩ := h
  simp only [List.append_assoc] at e
  have eq := List.append_cancel_left e
  have pre : B <+: Y++B++W := ⟨A,by rw [eq,List.append_assoc]⟩
  exact List.prefix_of_prefix_length_le pre (List.prefix_append _ _) (by simp)

theorem Loop.initial_pow (h : Loop C B Y) (j : ℕ) (Q : Wd m) :
    B <+: (List.replicate j Y).flatten ++ B ++ Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨Z,eq⟩ := ih
    apply h.initial.trans
    refine ⟨Z,?_⟩
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc Y B,eq]
    simp only [List.append_assoc]

/-- Three independent old contexts, one trace of a single turn, and
one old class equality for the new output. No claimed position in X. -/
def Single (T : Tower m n 10 0 R) (i : ℕ) (a X : Wd m) : Prop :=
  ∃ b r L U P Q Y V D, b ∈ Rt T (i+1) ∧ Trace (T.Rel (i+1)) (a.rotate r) V ∧
    Loop (T.Can i) (List.replicate 10 b).flatten Y ∧
    L ++ (List.replicate 10 b).flatten ++ U ∈ T.Can i ∧
    P ++ (List.replicate 10 b).flatten ++ Q ∈ T.Can i ∧
    T.cls i Y = (T.cls i D)⁻¹ * T.cls i V * T.cls i D ∧
    T.cls i X = T.cls i L * T.cls i Y ^ 10 * T.cls i (List.replicate 10 b).flatten *
      T.cls i Q

theorem Single.marked (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (can : X ∈ T.Can i) (h : Single T i a X) :
    Marked T i a X := by
  obtain ⟨b,r,L,U,P,Q,Y,V,D,hb,path,loop,left,right,eq,e⟩ := h
  let B := (List.replicate 10 b).flatten
  have gate := gate_root h11 hi h3 hb
  have id : X = L ++ (List.replicate 10 Y).flatten ++ B ++ Q := by
    have val : T.cls i X = T.cls i (L ++ (List.replicate 10 Y).flatten ++ B ++ Q) := by
      rw [e,T.cls_append,T.cls_append,T.cls_append,T.cls_pow i 10 Y]
    have both := (T.cls_eq_iff hi).mp val
    rw [T.ih6 i hi _ can,T.ih6 i hi _ (gate.iterate loop left right 10)] at both
    exact both
  have vertex (j : ℕ) (hj : j ≤ 10) :
      Vertex T i X b (L++FreeGroup.invRev D) V D j := by
    refine ⟨L ++ (List.replicate j Y).flatten,?_,?_⟩
    · obtain ⟨Z,hz⟩ := loop.initial_pow (10-j) Q
      refine ⟨Z,?_⟩
      rw [id,List.append_assoc (L++_) _ Z,hz]
      have t : (List.replicate 10 Y).flatten =
          (List.replicate j Y).flatten ++ (List.replicate (10-j) Y).flatten := by
        rw [← flatten_replicate_add,Nat.add_sub_of_le hj]
      rw [t]
      simp only [B,List.append_assoc]
    · have cp : ((T.cls i D)⁻¹ * T.cls i V * (T.cls i D)⁻¹⁻¹)^j =
          (T.cls i D)⁻¹ * T.cls i V^j * (T.cls i D)⁻¹⁻¹ := conj_pow
      rw [inv_inv] at cp
      rw [T.cls_append,T.cls_pow,T.cls_append,T.cls_invRev,eq,cp]
      simp only [mul_assoc]
  exact ⟨r,b,_,V,D,hb,path,vertex 0 (by decide),vertex 1 (by decide),vertex 10 le_rfl⟩

theorem Single.witness (h7 : T.H7) (h11 : T.H11)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (can : X ∈ T.Can (i+1)) (h : Single T i a X) :
    Witness T (i+1) a :=
  (h.marked h11 (rk_pred hi) (T.ih3At (by omega) hi)
    (T.can_mono_mem (Nat.le_succ i) hi can)).witness h7 h11 hi can

end Burnside253.Pair

