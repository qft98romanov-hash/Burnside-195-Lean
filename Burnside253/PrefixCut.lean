-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubEasy

/-! Prefix cuts (atri:prefix). Only one product triangle is needed, for
the normal forms of the two factors of the given canonical word. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {A P Q : Wd m}

def TailFree (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (P : Wd m) : Prop :=
  ∃ X V, X <+: P ∧ D.can P = X++V ∧ FreeMod n (setData T D).Rel 10 (k+1) V

namespace Basic
variable (c : Basic T D)
include c

/-- An output suffix of the triangle cannot reach past the original
right factor: its excess would be a trivial subword of a canonical word. -/
private theorem suffix_bound {B : Wd m} (sub : B <:+ P++Q) (out : B <:+ D.can Q) :
    B.length ≤ Q.length := by
  by_contra! lt
  have inner := List.suffix_of_suffix_length_le (List.suffix_append P Q) sub lt.le
  obtain ⟨L,hl⟩ := inner.trans out
  have ne : L ≠ [] := by
    intro nil
    rw [nil,List.nil_append] at hl
    rw [← hl] at out
    exact lt.not_ge out.length_le
  have can := Ind12.can_mem_r T D c.can_ext c.ih1 Q
  apply c.ih9 _ L can (show L <+: D.can Q from ⟨Q,hl⟩).isInfix ne
  let Z := (setData T D).toTower
  have e : Z.cls (k+1) (D.can Q) = Z.cls (k+1) Q :=
    QuotientGroup.eq.mpr ((c.ih8 _ _).mpr (c.ih6 _ can))
  rw [← hl,Z.cls_append] at e
  exact (Z.cls_eq_one_iff _ _).mp (mul_right_cancel (e.trans (one_mul _).symm))

/-- Use the longer of the two common prefixes witnessing freedom
of the two remainders. Both remainders can only shrink. -/
private theorem join_tails (h : TailFree T D P) {X U : Wd m}
    (cut : P = X++U) (sub : X <+: D.can P) (f : FreeMod n (setData T D).Rel 10 (k+1) U) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  obtain ⟨Y,V,⟨W,sw⟩,out,fv⟩ := h
  obtain ⟨Z,sz⟩ := sub
  have lu := congrArg List.length (cut.symm.trans sw.symm)
  have lv := congrArg List.length (sz.trans out)
  simp only [List.length_append] at lu lv
  rcases le_total X.length Y.length with le|le
  · have suf : W <:+ U :=
      List.suffix_of_suffix_length_le (show W <:+ P from ⟨Y,sw⟩) ⟨X,cut.symm⟩ (by omega)
    exact ⟨Y,W,V,Ind12.tri_of_common_prefix T D c.can_ext c.ih1 c.ih6 c.ih8
      (f.infix suf.isInfix) fv sw.symm out,sw.symm,out⟩
  · have suf : Z <:+ V :=
      List.suffix_of_suffix_length_le (show Z <:+ D.can P from ⟨X,sz⟩) ⟨Y,out.symm⟩ (by omega)
    exact ⟨X,U,Z,Ind12.tri_of_common_prefix T D c.can_ext c.ih1 c.ih6 c.ih8
      f (fv.infix suf.isInfix) cut sz.symm,cut,sz.symm⟩

theorem prefix_cut_at (ha : P++Q ∈ D.Can) (h : TailFree T D P)
    {d : Dec10 m} (t : d.Holds n 10 0 (setData T D).Rel D.can (k+1) (D.can P) (D.can Q)) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  let Z := (setData T D).toTower
  have eq (W : Wd m) : Z.cls (k+1) (D.can W) = Z.cls (k+1) W :=
    QuotientGroup.eq.mpr ((c.ih8 _ _).mpr
      (c.ih6 _ (Ind12.can_mem_r T D c.can_ext c.ih1 W)))
  have can : D.can (D.can P ++ D.can Q) = P++Q := by
    refine ((c.ih8 _ _).mp (QuotientGroup.eq.mp ?_)).trans (c.ih6 _ ha)
    change Z.cls (k+1) (D.can P ++ D.can Q) = Z.cls (k+1) (P++Q)
    rw [Z.cls_append,Z.cls_append,eq,eq]
  obtain ⟨tr,a,b,_,e⟩ := t
  rw [can] at e
  have hb := c.suffix_bound (show d.B' <:+ P++Q from ⟨_,e.symm⟩) ⟨_,b.symm⟩
  have hl := congrArg List.length e
  simp only [List.length_append] at hl
  have left : P <+: d.A' ++ d.D₃ :=
    List.prefix_of_prefix_length_le (List.prefix_append P Q) ⟨_,e.symm⟩ (by
      rw [List.length_append]; omega)
  have common : d.A' <+: D.can P := ⟨_,by rw [a,List.append_assoc]⟩
  rcases le_total P.length d.A'.length with le|le
  · have p := List.prefix_of_prefix_length_le left (List.prefix_append _ _) le
    exact c.join_tails h (List.append_nil P).symm (p.trans common) (Ind12.freeMod_nil_of tr.1)
  · obtain ⟨U,hu⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) left le
    obtain ⟨R,hr⟩ := left
    have inside : U <+: d.D₃ := by
      refine ⟨R,List.append_cancel_left (as:=d.A') ?_⟩
      rw [← List.append_assoc,hu,hr]
    exact c.join_tails h hu.symm common (tr.2.2.1.infix inside.isInfix)


variable (tri : ∀ A B, A ∈ D.Can → B ∈ D.Can →
  ∃ d : Dec10 m, d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B)
include tri

theorem prefix_cut (ha : A ∈ D.Can) (sub : P <+: A) (h : TailFree T D P) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  obtain ⟨Q,rfl⟩ := sub
  obtain ⟨_,t⟩ := tri _ _ (Ind12.can_mem_r T D c.can_ext c.ih1 P)
    (Ind12.can_mem_r T D c.can_ext c.ih1 Q)
  exact c.prefix_cut_at ha h t

/-- The old IH12 already handles every prefix whose previous normal
form stays canonical. -/
theorem prefix_cut_if (ha : A ∈ D.Can) (sub : P <+: A)
    (h : T.can k P ∉ D.Can → TailFree T D P) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  by_cases old : T.can k P ∈ D.Can
  · exact c.prefix_old ha sub old
  · exact c.prefix_cut tri ha sub (h old)

end Basic
end Burnside253.Paths.Hub
