-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridGuard

/-! Five consecutive rigid cells cannot be covered by two short arms
and a prepared seam. First force the entire seam into the copy. Its
narrowness then activates the two guards exactly when required. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
variable {m n k j r s c w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O Y : Config m} {S : Finset ℕ}
    {U M V W F G X Z A B C P Q : Wd m}

theorem ClearCopy.gridSlice (cp : ClearCopy O Y S j c w s) :
    GridSlice O.w Y.w c s (c+w) := by
  refine ⟨Nat.le_add_right _ _,cp.bound.le,?_,?_⟩
  · rw [Nat.add_sub_cancel_left];exact cp.oldBound.le
  · rw [Nat.add_sub_cancel_left]
    exact fun i hi => (cp.at_pos i hi.le).symm

/-- No one part of the seam can enclose a full copied cell. -/
theorem NoRigid.five (h : NoRigid (nextRoots T hn) A)
    (word : O.w = P++A++Q)
    (cp : ClearCopy O Y S j (F.length+r+2*W.length) (5*W.length) s)
    (eq : Y.w = F++ten W++G) (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (i : ℕ) (lt : i < 5) (lo : P.length ≤ s+i*W.length) :
    P.length+A.length < s+i*W.length+W.length := by
  by_contra! hi
  have cells := nine_shifts F G W hp phase
  unfold ten at eq
  rw [←eq] at cells
  have fit := Nat.mul_le_mul_right W.length (show i ≤ 4 by omega)
  obtain ⟨t,l,u,lit⟩ := cp.gridSlice.literal cells (List.infix_refl _)
    (j:=i+2) (by change i+2<9;omega)
    (by simp only [Grid.lo,shifts,Nat.add_mul];omega)
    (by simp only [Grid.hi,Grid.lo,shifts,Nat.add_mul];omega)
  simp only [Grid.hi,Grid.lo,shifts,Nat.add_mul,List.length_rotate] at l u
  have sub : Transport.part O.w P.length (P.length+A.length) = A := by
    rw [Transport.part,Nat.add_sub_cancel_left,word,List.append_assoc,List.drop_left,List.take_left]
  apply h rigid
  rw [← lit,Transport.part,Nat.add_sub_cancel_left,
    Transport.phase_eq O.w (show P.length ≤ t by omega)
      (show t+(W.rotate r).length ≤ P.length+A.length by rw [List.length_rotate];omega),sub]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem GridShape.impossible (shape : GridShape T hn X Z U M V)
    (word : O.w = U++M++V)
    (cp : ClearCopy O Y S j (F.length+r+2*W.length) (5*W.length) s)
    (eq : Y.w = F++ten W++G) (hp : 0 < W.length) (phase : r ≤ W.length)
    (stream : Stream32 T hn W) (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (left : U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length))
    (right : V.length < O.w.length-(s+5*W.length)+2*W.length ∧
      (GridGuard T hn (invRev Z) (invRev V) → V.length < O.w.length-(s+5*W.length)+W.length)) :
    False := by
  obtain ⟨A,B,C,parts,ha,hb,hc,guard⟩ := shape
  have cutA := ha.five (P:=U) (Q:=B++C++V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  have cutB := hb.five (P:=U++A) (Q:=C++V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  have cutC := hc.five (P:=U++A++B) (Q:=V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  simp only [List.length_append] at cutB cutC
  have width := congrArg List.length parts
  have total := congrArg List.length word
  simp only [List.length_append] at width total
  have old := cp.oldBound
  have l := left.1
  have r' := right.1
  have lo : s < U.length := by
    by_contra! bad
    have ea := cutA 0 (by decide) (by omega)
    have eb := cutB 1 (by decide) (by omega)
    have ec := cutC 2 (by decide) (by omega)
    omega
  have hi : U.length+M.length < s+5*W.length := by
    by_contra! bad
    have ea := cutA 2 (by decide) l.le
    have eb := cutB 3 (by decide) (by omega)
    have ec := cutC 4 (by decide) (by omega)
    omega
  have small := cp.gridSlice.narrow word stream eq (by omega) (by omega) lo.le (by omega)
  obtain ⟨gl,gr⟩ := guard small
  have endA : U.length+A.length < s+2*W.length := by
    by_cases nil : A = []
    · simpa [nil] using l
    have := left.2 (gl nil)
    have ea := cutA 1 (by decide) (by omega)
    omega
  have endB := cutB 2 (by decide) endA.le
  by_cases nil : C = []
  · rw [nil,List.length_nil] at width
    omega
  have := right.2 (gr nil)
  have endC := cutC 3 (by decide) (by omega)
  omega

end Burnside253.Paths.Track
