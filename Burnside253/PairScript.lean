-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairPump

/-! # One output and three retained vertices

The edit trace records raw insertions. Equality of OLD vertices is all
that is needed at translates 0, 1 and 10 of a single marker. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i t : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {a b V H X D : Wd m}

/-- No old reductions are imposed between insertions. -/
inductive Trace (S : Set (Wd m)) : Wd m → Wd m → Prop where
  | text (U) : Trace S U U
  | insert {U} (h : U ∈ S) : Trace S [] (FreeGroup.invRev U)
  | append {L U V W} : Trace S L U → Trace S V W → Trace S (L++V) (U++W)

theorem Trace.atRoot (h3 : T.IH3At (i+1)) (hb : b ∈ Rt T (i+1)) (phase : ℕ) :
    Trace (T.Rel (i+1)) []
      (FreeGroup.invRev (List.replicate n (b.rotate phase)).flatten) :=
  Trace.insert (rt_rot T h3 b hb phase)

theorem Trace.power {S : Set (Wd m)} (path : Trace S a V) (j : ℕ) :
    Trace S (List.replicate j a).flatten (List.replicate j V).flatten := by
  induction j with
  | zero => exact .text []
  | succ j ih =>
    rw [List.replicate_succ,List.flatten_cons,List.replicate_succ,List.flatten_cons]
    exact .append path ih

theorem Trace.value (h : Trace (T.Rel (i+1)) a V) :
    T.cls (i+1) V = T.cls (i+1) a := by
  induction h with
  | text => rfl
  | @insert U hu =>
    have e : T.cls (i+1) U = 1 := (T.cls_eq_one_iff _ _).mpr
      (Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i+1,le_rfl,hu⟩))
    rw [T.cls_invRev,T.cls_nil,e,inv_one]
  | append _ _ left right => rw [T.cls_append,T.cls_append,left,right]

theorem Trace.conjugate {r : ℕ} (h : Trace (T.Rel (i+1)) (a.rotate r) V) :
    Conj (relN T.Rel (i+1)) a V := by
  obtain ⟨g,hg⟩ := conj_quot (conj_rot (N := relN T.Rel (i+1)) a r)
  exact conj_of_quot g (h.value.trans hg)

theorem gate_root (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (hb : b ∈ Rt T (i+1)) :
    Gate (T.Can i) (List.replicate 10 b).flatten := by
  obtain ⟨_,_,hp,red,fresh⟩ := T.root_facts h3 hb
  exact gate_of_fresh h11 hi hp red fresh

/-- H is a prefix of the formal path, V one edited turn around the
cycle, D the common displacement from its start to the retained block.
All three vertices are read on a single new output X. -/
def Vertex (T : Tower m n 10 0 R) (i : ℕ) (X b H V D : Wd m) (j : ℕ) : Prop :=
  ∃ P, Cut X (List.replicate 10 b).flatten P ∧
    T.cls i P = T.cls i H * T.cls i V ^ j * T.cls i D

/-- The marker b may also be the reverse of the originally selected
root, in an arbitrary phase. -/
def Marked (T : Tower m n 10 0 R) (i : ℕ) (a X : Wd m) : Prop :=
  ∃ r b H V D, b ∈ Rt T (i+1) ∧ Trace (T.Rel (i+1)) (a.rotate r) V ∧
    Vertex T i X b H V D 0 ∧ Vertex T i X b H V D 1 ∧ Vertex T i X b H V D 10

theorem Marked.witness (h7 : T.H7) (h11 : T.H11)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (can : X ∈ T.Can (i+1))
    (h : Marked T i a X) : Witness T (i+1) a := by
  obtain ⟨r,b,H,V,D,hb,path,⟨L,z,e₀⟩,⟨U,s,e₁⟩,⟨P,f,e₁₀⟩⟩ := h
  have gate := gate_root h11 (rk_pred hi) (T.ih3At (by omega) hi) hb
  let W := FreeGroup.invRev D ++ V ++ D
  have e : T.cls i W = (T.cls i D)⁻¹ * T.cls i V * T.cls i D := by
    unfold W
    rw [T.cls_append,T.cls_append,T.cls_invRev]
  have eq (j : ℕ) : T.cls i H * T.cls i V ^ j * T.cls i D = T.cls i L * T.cls i W ^ j := by
    have cp : ((T.cls i D)⁻¹ * T.cls i V * (T.cls i D)⁻¹⁻¹)^j =
        (T.cls i D)⁻¹ * T.cls i V^j * (T.cls i D)⁻¹⁻¹ := conj_pow
    rw [inv_inv] at cp
    rw [e,e₀,pow_zero,mul_one,cp]
    group
  have con : Conj (relN T.Rel (i+1)) V W := by
    refine conj_of_quot (FreeGroup.mk D)⁻¹ ?_
    rw [map_inv,inv_inv]
    change T.cls (i+1) W = (T.cls (i+1) D)⁻¹ * T.cls (i+1) V * T.cls (i+1) D
    unfold W
    rw [T.cls_append,T.cls_append,T.cls_invRev]
  exact Pair.witness h7 hi gate can z s f (e₁.trans (by simpa using eq 1))
    (e₁₀.trans (eq 10)) (conj_trans path.conjugate con)

end Burnside253.Pair

