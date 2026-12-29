-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawReturnEdge

/-! Return with a replacement prefix. One letter of the common gate
survives, even when it immediately precedes the marked occurrence. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {L U R a S X G Y Z I P Q A B C V H b M : Wd m}
local notation "cv" => T.toTower.cls k

private theorem return_kept (eq : A++B = Q++I++C) (free : ¬ I <:+: B) :
    Q.length < A.length ∧ Q++I.take 1 <+: A := by
  have first : Q.length < A.length := by
    by_contra! le
    have sub : A <+: Q := List.prefix_of_prefix_length_le
      (show A <+: Q++I++C from ⟨B,eq⟩)
      ((List.prefix_append _ I).trans (List.prefix_append _ _)) le
    obtain ⟨J,hj⟩ := sub
    rw [←hj,List.append_assoc A J,List.append_assoc A] at eq
    exact free ⟨J,C,(List.append_cancel_left eq).symm⟩
  have small : Q++I.take 1 <+: Q++I++C := by
    refine ⟨I.drop 1++C,?_⟩
    rw [List.append_assoc Q,←List.append_assoc (I.take 1),List.take_append_drop,
      List.append_assoc]
  exact ⟨first,List.prefix_of_prefix_length_le small (show A <+: _ from ⟨B,eq⟩)
    (by rw [List.length_append,List.length_take];omega)⟩

/-- A separator lying before the designated *output* image forces
the unchanged prefix up to its first letter in the input. -/
theorem Ready.old_gate (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y)
    (rt : Selection.Root T k b) (gate : Q++ten b <+: X) :
    Q.length < L.length ∧ Q++(ten b).take 1 <+: L := by
  obtain ⟨C,hc⟩ := gate
  obtain ⟨_,L',D₁,D₂,D₃,_,_,_,_,_,P,_,cut,eq,_⟩ := corr
  have free : ¬ ten b <:+: D₃ := (selected_axioms h.pos sel).side_runs D₃
    ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩ b ((at_root sel h.pos).mpr rt)
  rw [←hc,List.append_assoc (Q++ten b)] at eq
  obtain ⟨lt,pre⟩ := return_kept eq free
  rw [cut.hL]
  exact ⟨lt.trans_le (by rw [List.length_append];omega),pre.trans (List.prefix_append _ _)⟩

private theorem return_noextra {J : Wd m}
    (ne : 0 < I.length)
    (old : ∀ (c : Fin m × Bool) P Z, Q++I++C = P++[c] → J = invRev [c]++Z → False) :
    ∀ (c : Fin m × Bool) P Z, M++I++C = P++[c] → J = invRev [c]++Z → False := by
  intro c P Z hp hj
  rw [List.append_assoc] at hp
  have last : [c] <:+ I++C := List.suffix_of_suffix_length_le
    (show [c] <:+ M++(I++C) from ⟨_,hp.symm⟩) (List.suffix_append _ _)
    (by rw [List.length_append,List.length_singleton];omega)
  obtain ⟨K,hk⟩ := last
  exact old c (Q++K) Z (by rw [List.append_assoc Q,List.append_assoc Q,hk]) hj

private theorem replace_cls {J : Wd m}
    (first : T.can k (L++invRev (List.replicate n a).flatten++invRev L) = Q++V++I)
    (aug : L++(List.replicate n a).flatten++U++R = invRev I++J) :
    T.can k ((M++V++I)++(invRev I++J)) =
      T.can k (M++invRev Q++(L++U++R)) := by
  have shift : cv (M++V++I) = cv M * (cv Q)⁻¹ * cv (L++invRev (List.replicate n a).flatten++invRev L) := by
    rw [←T.toTower.cls_can le_rfl (L++_++invRev L),first]
    simp only [T.toTower.cls_append]
    group
  apply (T.toTower.cls_eq_iff le_rfl).mp
  rw [T.toTower.cls_append,shift,←aug]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

/-- One letter survives both before and after the change of prefix.
The gate and the turning site are allowed to be adjacent. -/
theorem Ready.return_prefix (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y)
    (rt : Selection.Root T k b) (gate : Q++ten b <+: X)
    (old : ∃ H, M++ten b++H ∈ T.Can k) :
    Q.length < L.length ∧ Q++(ten b).take 1 <+: L ∧
      M++(ten b).take 1 <+: T.can k (M++invRev Q++(L++U++R)) := by
  obtain ⟨lt,pre⟩ := h.old_gate sel corr rt gate
  refine ⟨lt,pre,?_⟩
  obtain ⟨I,J,first,aug,bound⟩ := h.return_edge sel corr
  obtain ⟨C,hc⟩ := gate
  rw [←hc] at first bound
  have mem : Q++ten b++(C++I) ∈ T.Can k := by
    rw [←List.append_assoc,←first]
    exact T.toTower.can_mem k le_rfl _
  obtain ⟨H,base⟩ := old
  have sep : Marker T k (ten b) := ⟨b,rt.prim,rt.red,rt.fresh,rfl⟩
  have mix := splice_marker T le_rfl sep base mem
  rw [←List.append_assoc] at mix
  have more := h.augmented
  rw [aug] at more
  have size : 0 < (ten b).length := by
    rw [ten,length_flatten_replicate];have := rt.prim.length_pos;omega
  have no := return_noextra (M:=M) size bound
  let T' := setData T D
  have left : M++ten b++C++I ∈ T'.Can k := by
    rwa [setData_Can_of_le T D le_rfl]
  have right : invRev I++J ∈ T'.Can k := by
    rwa [setData_Can_of_le T D le_rfl]
  obtain ⟨A,D₁,D₂,D₃,B,tri,cut,_,word⟩ := T'.toTower.ih10_step le_rfl left right no
  have side := T'.toTower.sideFree_zero k (selected_ih3 T D h.pos sel)
  have free : ¬ ten b <:+: D₁ := (side _ _ _ tri).1 b ((at_root sel h.pos).mpr rt)
  have kept := (return_kept cut.symm free).2
  have result := replace_cls (M:=M) (V:=ten b++C) (by simpa only [List.append_assoc] using first) aug
  change (setData T D).can k _ = _ at word
  rw [setData_can_of_le T D le_rfl,List.append_assoc M (ten b)] at word
  rw [←result,word]
  exact kept.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))

end Burnside253.Paths
