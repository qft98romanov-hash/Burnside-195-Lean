-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceSoftGrid

/-! Exact initial separators of two complete copied marks and the
position of the next old site relative to them. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
variable {m n k N i z j f c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m}
    {P Q a F G W U V A B : Wd m} {H : Grid}

/-- An initial part of a mark occurs at the exact translated start. -/
theorem GridSlice.initial_part (s : GridSlice A B c π d) (cells : Cells B P H)
    (pre : U <+: P) (hj : j < H.size) (lo : c ≤ H.lo j) (hi : H.hi j ≤ d) :
    Transport.part A (π+(H.lo j-c)) (π+(H.lo j-c)+U.length) = U := by
  have width := cells.width
  have len := pre.length_le
  have bound := s.oldBound
  unfold Grid.hi at hi
  obtain ⟨R,eq⟩ := pre
  apply List.ext_getElem?
  intro t
  by_cases ht : t < U.length
  · have occ := cells.at_pos j hj t (by omega)
    rw [←eq,List.getElem?_append_left ht] at occ
    rw [Transport.part,Nat.add_sub_cancel_left,List.getElem?_take_of_lt ht,List.getElem?_drop,
      Nat.add_assoc,s.copy _ (by omega),show c+(H.lo j-c+t)=H.lo j+t by omega,occ]
  rw [List.getElem?_eq_none (by rw [Transport.size (by omega)];omega),
    List.getElem?_eq_none (by omega)]

private theorem take_add (A : Wd m) (i j : ℕ) (le : i ≤ j) (fit : j ≤ A.length) :
    A.take j = A.take i ++ Transport.part A i j := by
  rw [Transport.take_eq A le le_rfl,←Transport.size (s:=i) fit,List.take_length]

theorem GridSlice.initial_two (s : GridSlice A B c π d) (cells : Cells B P H)
    (pre : U <+: P) (num : 2 ≤ H.whole c d) :
    ∃ L M R, A = L++U++M++U++R ∧ L.length = π+(H.lo (H.starts c)-c) ∧
      (L++U++M++U).length ≤ π+(H.hi (H.starts c+1)-c) := by
  unfold Grid.whole at num
  obtain ⟨h₁,l₁,r₁⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr
    ⟨le_rfl,by omega⟩
  obtain ⟨h₂,l₂,r₂⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+1)).mpr
    ⟨by omega,by omega⟩
  let a := π+(H.lo (H.starts c)-c)
  let b := π+(H.lo (H.starts c+1)-c)
  have wa := s.initial_part cells pre h₁ l₁ r₁
  have wb := s.initial_part cells pre h₂ l₂ r₂
  have next := next_cell H (H.starts c)
  have fit := s.oldBound
  have width := cells.width
  have size := pre.length_le
  unfold Grid.hi at r₁ r₂ next ⊢
  have ab : a+U.length ≤ b := by unfold a b;omega
  have bd : b+U.length ≤ A.length := by unfold b;omega
  have out := (Transport.join A (Nat.le_add_right b U.length)).symm
  rw [wb,take_add A (a+U.length) b ab (by omega),
    take_add A a (a+U.length) (by omega) (by omega),wa] at out
  refine ⟨_,_,_,out,?_,?_⟩
  · rw [List.length_take,min_eq_left (by omega)]
  simp only [List.length_append,List.length_take,Transport.size (show b ≤ A.length by omega)]
  unfold a b
  omega

namespace LeftFace
variable (h : LeftFace T one O Y z f c π d) (eq : Y.w = F++ten W++G)
    (mark : CyclicMark T one W a P Q i)
include h eq mark

theorem soft_pair (num : 2 ≤ (mark.sheet F.length).whole c d) :
    ∃ L b M R, O.w = L++ten b++M++ten b++R ∧ Selection.Root T k b ∧
      b.length = a.length ∧ L.length = π+((mark.sheet F.length).lo ((mark.sheet F.length).starts c)-c) ∧
      (L++ten b++M++ten b).length ≤ π+((mark.sheet F.length).hi ((mark.sheet F.length).starts c+1)-c) := by
  obtain ⟨b,sel,per,R,_,_,text⟩ := mark.phase_root
  obtain ⟨L,M,Q,e,lo,hi⟩ := h.slice.initial_two (mark.cells eq) (show ten b <+: P from ⟨R,text.symm⟩) num
  exact ⟨L,b,M,Q,e,sel,per,lo,hi⟩

theorem soft_two_inner (ix : Index (nextRoots T one) N p O) [Directed ix] (on : On N z)
    (stream : Stream32 T one W) (hw : Primitive W)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (num : 4 ≤ (mark.sheet F.length).whole c d) (after : On N (z+1)) :
    π+((mark.sheet F.length).hi ((mark.sheet F.length).starts c+1)-c) ≤ (O.s (z+1)).start := by
  let H := mark.sheet F.length
  change 4 ≤ H.whole c d at num
  unfold Grid.whole at num
  have low := ((H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2)).mpr
    ⟨by omega,by omega⟩).2.1
  have high := ((H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2+1)).mpr
    ⟨by omega,by omega⟩).2.2
  have late := ix.soft_start (j:=H.starts c+2) on after (by omega) h.absorbed h.slice
    stream eq lo hi mark hw low high
  have adj : H.hi (H.starts c+1) ≤ H.lo (H.starts c+2) := next_cell H (H.starts c+1)
  exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_right adj c) π) late.le

end LeftFace
end Burnside253.Paths.Track
