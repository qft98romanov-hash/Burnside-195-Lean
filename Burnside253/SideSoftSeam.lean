import Burnside253.SideFaceSoftPair
import Burnside253.SideGridSoftCut
-- SPDX-License-Identifier: GPL-3.0-only

/-! A seam with two free pieces and a fractional piece cannot
cover all four consecutive copied marks. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
variable {m n k i j c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m}
    {P Q a F G W A B C U M V L R X Z : Wd m}

namespace GridSlice
variable (sl : GridSlice O.w Y.w c π d)
    (mark : CyclicMark T one W a P Q i) (eq : Y.w = F++ten W++G)
    (word : O.w = L++A++R)
include sl mark eq word

theorem free_piece (small : Sec72.Free (nextRoots T one).set 10 A)
    (idx : j < (mark.sheet F.length).size) (lo : c ≤ (mark.sheet F.length).lo j)
    (hi : (mark.sheet F.length).hi j ≤ d)
    (start : L.length ≤ π+((mark.sheet F.length).lo j-c)) :
    L.length+A.length < π+((mark.sheet F.length).hi j-c) := by
  by_contra! last
  obtain ⟨b,sel,_,R',_,_,text⟩ := mark.phase_root
  obtain ⟨t,l,u,lit⟩ := sl.literal (mark.cells eq)
    (show ten b <:+: P from (show ten b <+: P from ⟨R',text.symm⟩).isInfix) idx lo hi
  have sub : Transport.part O.w L.length (L.length+A.length) = A := by
    rw [Transport.part,Nat.add_sub_cancel_left,word,List.append_assoc,List.drop_left,List.take_left]
  apply small b sel
  change ten b <:+: A
  rw [← lit,Transport.part,Nat.add_sub_cancel_left,
    Transport.phase_eq O.w (show L.length ≤ t by omega)
      (show t+(ten b).length ≤ L.length+A.length by omega),sub]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem frac_piece (hw : Primitive W) (endp : d ≤ F.length+10*W.length)
    (frac : SoftFraction T A)
    (lo : c ≤ (mark.sheet F.length).lo j) (hi : (mark.sheet F.length).hi (j+1) ≤ d)
    (start : L.length ≤ π+((mark.sheet F.length).lo j-c)) :
    L.length+A.length < π+((mark.sheet F.length).hi (j+1)-c) := by
  rcases frac with rfl|⟨b,sel,pw⟩
  · have gap := next_cell (mark.sheet F.length) j
    have pos := (mark.sheet F.length).pos
    unfold Grid.hi at gap ⊢
    rw [List.length_nil];omega
  obtain ⟨v,rd⟩ := (frac_iff sel.prim L A R).mp pw
  rw [←word] at rd
  exact lt_of_not_ge (sl.soft_blocked mark hw eq endp lo hi
    (show (nextRoots T one).family.current (lineOf b sel.prim v) from ⟨_,sel,v,rfl⟩) rd start)

end GridSlice

theorem SoftLayout.arm (layout : SoftLayout T one M)
    (sl : GridSlice O.w Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (eq : Y.w = F++ten W++G) (word : O.w = U++M++V)
    (hw : Primitive W) (endp : d ≤ F.length+10*W.length)
    (idx : j+3 < (mark.sheet F.length).size) (lo : c ≤ (mark.sheet F.length).lo j)
    (hi : (mark.sheet F.length).hi (j+3) ≤ d) :
    π+((mark.sheet F.length).lo j-c) < U.length ∨
      U.length+M.length < π+((mark.sheet F.length).hi (j+3)-c) := by
  by_cases left : π+((mark.sheet F.length).lo j-c) < U.length
  · exact .inl left
  right
  obtain ⟨A,B,C,parts,free,h⟩ := layout
  let H := mark.sheet F.length
  have n₀ := next_cell H j
  have n₁ : H.hi (j+1) ≤ H.lo (j+2) := next_cell H (j+1)
  have n₂ : H.hi (j+2) ≤ H.lo (j+3) := next_cell H (j+2)
  have le (i : ℕ) : H.lo i ≤ H.hi i := Nat.le_add_right ..
  have := le j
  have := le (j+1)
  have := le (j+2)
  have := le (j+3)
  change j+3 < H.size at idx
  change c ≤ H.lo j at lo
  change H.hi (j+3) ≤ d at hi
  have first := sl.free_piece (j:=j) (L:=U) (R:=B++C++V) mark eq
    (by simp only [word,parts,List.append_assoc]) free (by change j < H.size;omega) lo
    (by change H.hi j ≤ d;omega) (le_of_not_gt left)
  change U.length+A.length < π+(H.hi j-c) at first
  have wb : O.w = U++A++B++(C++V) := by simp only [word,parts,List.append_assoc]
  have wc : O.w = (U++A++B)++C++V := by simp only [word,parts,List.append_assoc]
  have sm : U.length+M.length = (U++A++B).length+C.length := by
    rw [parts];simp only [List.length_append];omega
  have sb : (U++A).length ≤ π+(H.lo (j+1)-c) := by rw [List.length_append];omega
  rw [sm]
  rcases h with ⟨fb,fc⟩|⟨fb,fc⟩
  · have b := sl.free_piece (j:=j+1) mark eq wb fb (by change j+1 < H.size;omega)
      (by change c ≤ H.lo (j+1);omega) (by change H.hi (j+1) ≤ d;omega) sb
    apply sl.frac_piece (j:=j+2) mark eq wc hw endp fc (by change c ≤ H.lo (j+2);omega) hi
    change _ < π+(H.hi (j+1)-c) at b
    change _ ≤ π+(H.lo (j+2)-c)
    rw [List.length_append];omega
  have b := sl.frac_piece (j:=j+1) mark eq wb hw endp fb
    (by change c ≤ H.lo (j+1);omega) (by change H.hi (j+2) ≤ d;omega) sb
  apply sl.free_piece mark eq wc fc idx (by change c ≤ H.lo (j+3);omega) hi
  change _ < π+(H.hi (j+2)-c) at b
  change _ ≤ π+(H.lo (j+3)-c)
  rw [List.length_append];omega

end Burnside253.Paths.Track

