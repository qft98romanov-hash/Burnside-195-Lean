-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGrid

/-! Extract literal tenfold separators inside the first two complete
cells of an arbitrary grid copy. Distinct phases at the two positions
are allowed by the API. In fact the same root works at both positions. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub

variable {m n k c π d i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {A B U V : Wd m} {H : Grid} {D : Roots (Fin m × Bool)}

namespace GridSlice

/-- Lift a literal subword of a cell to the source word. -/
theorem literal (s : GridSlice A B c π d) (cells : Cells B V H)
    (sub : U <:+: V) (hj : j < H.size) (lo : c ≤ H.lo j) (hi : H.hi j ≤ d) :
    ∃ t, π+(H.lo j-c) ≤ t ∧ t+U.length ≤ π+(H.hi j-c) ∧
      Transport.part A t (t+U.length) = U := by
  obtain ⟨L,R,eq⟩ := sub
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  have width := cells.width
  unfold Grid.hi at hi ⊢
  let t := π+(H.lo j-c+L.length)
  refine ⟨t,by unfold t;omega,by unfold t;omega,?_⟩
  apply List.ext_getElem?
  intro u
  by_cases hu : u < U.length
  · have occ := cells.at_pos j hj (L.length+u) (by omega)
    rw [←eq,at_middle _ _ _ hu] at occ
    rw [Transport.part,Nat.add_sub_cancel_left,List.getElem?_take_of_lt hu,List.getElem?_drop,
      show t+u = π+(H.lo j-c+L.length+u) by unfold t;omega,
      s.copy _ (by omega),show c+(H.lo j-c+L.length+u)=H.lo j+(L.length+u) by omega,occ]
  have := s.oldBound
  rw [List.getElem?_eq_none (by rw [Transport.size (by unfold t;omega)];omega),
    List.getElem?_eq_none (by omega)]

private theorem take_add (A : Wd m) (i j : ℕ) (le : i ≤ j) (fit : j ≤ A.length) :
    A.take j = A.take i ++ Transport.part A i j := by
  rw [Transport.take_eq A le le_rfl,←Transport.size (s:=i) fit,List.take_length]

theorem double (s : GridSlice A B c π d) (cells : Cells B V H)
    (sub : U <:+: V) (num : 2 ≤ H.whole c d) :
    ∃ P Q R, A = P++U++Q++U++R ∧ π ≤ P.length ∧
      (P++U).length ≤ π+(H.hi (H.starts c)-c) ∧
      (P++U++Q++U).length ≤ π+(H.hi (H.starts c+1)-c) := by
  unfold Grid.whole at num
  obtain ⟨h₁,l₁,r₁⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr
    ⟨le_rfl,by omega⟩
  obtain ⟨h₂,l₂,r₂⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+1)).mpr
    ⟨by omega,by omega⟩
  obtain ⟨a,la,ha,wa⟩ := s.literal cells sub h₁ l₁ r₁
  obtain ⟨b,lb,hb,wb⟩ := s.literal cells sub h₂ l₂ r₂
  have next := next_cell H (H.starts c)
  have fit := s.oldBound
  have out := (Transport.join A (Nat.le_add_right b U.length)).symm
  rw [wb,take_add A (a+U.length) b (by omega) (by omega),
    take_add A a (a+U.length) (by omega) (by omega),wa] at out
  refine ⟨_,_,_,out,?_,?_,?_⟩
  · rw [List.length_take];omega
  · rw [List.length_append,List.length_take];omega
  simp only [List.length_append,List.length_take,Transport.size (show b ≤ A.length by omega)]
  omega

theorem pair (s : GridSlice A B c π d) (cells : Cells B V H)
    (rigid : Rigid (nextRoots T one) V) (num : 2 ≤ H.whole c d) :
    ∃ P a Q b R, A = P++ten a++Q++ten b++R ∧ π ≤ P.length ∧
      (P++ten a).length ≤ π+(H.hi (H.starts c)-c) ∧
      (P++ten a++Q++ten b).length ≤ π+(H.hi (H.starts c+1)-c) ∧
      Selection.Root T k a ∧ Selection.Root T k b := by
  obtain ⟨a,ha,sub⟩ := rigid.separator
  obtain ⟨P,Q,R,eq,l,r,t⟩ := s.double cells sub num
  exact ⟨P,a,Q,a,R,eq,l,r,t,ha,ha⟩

end GridSlice
end Burnside253.Paths.Track

