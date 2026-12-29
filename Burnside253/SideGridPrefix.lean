-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridPair
import Burnside253.SideFace

/-! Bounds on the positions in the two complete indices. Only the
part through the last cell in use has to belong to their common
prefix. Positions of cells always refer to the output grid. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
variable {m n k N M z f c π d i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O X Y : Config m} {B U V W F G : Wd m}
    {H : Grid} {D : Roots (Fin m × Bool)}

theorem Index.grid_prefix (ix : Index D N p O) (iy : Index D M q X)
    [Directed ix] [Directed iy]
    (on : On N z) (pre : U <+: X.w) (src : U <+: O.w)
    (old : (O.s z).stop ≤ π) (side : Geometry.Side D.family O.w (O.s z).stop π)
    (fit : π < U.length) :
    On M z ∧ O.s z=X.s z ∧ p z=q z ∧ Geometry.Side D.family X.w (X.s z).stop π := by
  obtain ⟨L,ex⟩ := src
  obtain ⟨R,ey⟩ := pre
  obtain ⟨hz,span,per⟩ := ix.prefix_site iy ex.symm ey.symm on (old.trans_lt fit)
  refine ⟨hz,span,per,?_⟩
  rw [←span]
  intro x cx a t lo hi rd
  apply side _ cx a t lo hi
  intro i il
  have r := rd _ il
  rw [←ey,List.getElem?_append_left (by omega)] at r
  rw [←ex,List.getElem?_append_left (by omega)]
  exact r

namespace LeftFace
variable (h : LeftFace T one O Y z f c π d)
include h

theorem slice : GridSlice O.w Y.w c π d := ⟨h.order,h.bound,h.oldBound,h.copy⟩

theorem pair (cells : Cells Y.w V H) (rigid : Rigid (nextRoots T one) V)
    (num : 2 ≤ H.whole c d) :
    ∃ P a Q b R, O.w = P++ten a++Q++ten b++R ∧ π ≤ P.length ∧
      (P++ten a).length ≤ π+(H.hi (H.starts c)-c) ∧
      (P++ten a++Q++ten b).length ≤ π+(H.hi (H.starts c+1)-c) ∧
      Selection.Root T k a ∧ Selection.Root T k b :=
  h.slice.pair cells rigid num

variable (ix : Index (nextRoots T one) N p O) [fw : Directed ix] (iy : Index (nextRoots T one) M q X)
    (on : On N z) (pre : U <+: X.w) (src : U <+: O.w)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (cells : Cells Y.w V H) (rigid : Rigid (nextRoots T one) V)
include ix fw on stream eq lo hi cells rigid

theorem two_inner (num : 3 ≤ H.whole c d) (after : On N (z+1)) :
    π+(H.hi (H.starts c+1)-c) ≤ (O.s (z+1)).start := by
  obtain ⟨h₃,l₃,r₃⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2)).mpr
    ⟨by omega,by unfold Grid.whole at num;omega⟩
  have gap := ix.grid_start on after (by omega) h.absorbed h.slice stream eq lo hi
    cells rigid h₃ l₃ r₃
  have adj : H.hi (H.starts c+1) ≤ H.lo (H.starts c+2) := next_cell H (H.starts c+1)
  omega

variable [fy : Directed iy]
include iy pre src fy

theorem grid_outer (hj : j < H.size) (left : c ≤ H.lo j) (right : H.hi j ≤ d)
    (fit : π+(H.hi j-c) ≤ U.length) (after : On M i) (lt : z < i) :
    π+(H.lo j-c) < (X.s i).start := by
  have adv : c < H.hi j := by unfold Grid.hi;have := H.pos;omega
  obtain ⟨hz,_,_,absorb⟩ := ix.grid_prefix iy on pre src h.old h.absorbed (by omega)
  exact iy.grid_start hz after lt absorb (h.slice.of_prefix pre src adv.le right fit)
    stream eq lo (right.trans hi) cells rigid hj left le_rfl


theorem outer_start (num : 1 ≤ H.whole c d)
    (fit : π+(H.hi (H.starts c)-c) ≤ U.length) (after : On M (z+1)) :
    π+(H.lo (H.starts c)-c) < (X.s (z+1)).start := by
  obtain ⟨h₁,l₁,r₁⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr
    ⟨le_rfl,by unfold Grid.whole at num;omega⟩
  exact h.grid_outer ix iy on pre src stream eq lo hi cells rigid h₁ l₁ r₁ fit after (by omega)

theorem one_outer (num : 2 ≤ H.whole c d)
    (fit : π+(H.hi (H.starts c+1)-c) ≤ U.length) (after : On M (z+1)) :
    π+(H.hi (H.starts c)-c) ≤ (X.s (z+1)).start := by
  obtain ⟨h₂,l₂,r₂⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+1)).mpr
    ⟨by omega,by unfold Grid.whole at num;omega⟩
  have gap := h.grid_outer ix iy on pre src stream eq lo hi cells rigid h₂ l₂ r₂ fit after (by omega)
  have := next_cell H (H.starts c)
  omega

theorem one_outer_of_no_start (num : 1 ≤ H.whole c d)
    (fit : π+(H.hi (H.starts c)-c) ≤ U.length)
    (avoid : On M (z+1) → π < (X.s (z+1)).start →
      (X.s (z+1)).start < π+(H.hi (H.starts c)-c) → False)
    (after : On M (z+1)) :
    π+(H.hi (H.starts c)-c) ≤ (X.s (z+1)).start := by
  have late := h.outer_start ix iy on pre src stream eq lo hi cells rigid num fit after
  exact Nat.le_of_not_gt (avoid after (by omega))

end LeftFace
end Burnside253.Paths.Track


