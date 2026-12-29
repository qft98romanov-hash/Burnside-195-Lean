-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Selection
import BurnsideOdd.Section72

/-! Disjointness of the two cyclic orientations for choosing priorities. -/
namespace Burnside253
open BurnsideOdd

theorem Paths.Hub.rotate_ne_invRev {m : ℕ} {a : Wd m}
    (ha : Primitive a) (red : CycRed a) (i j : ℕ) :
    a.rotate i ≠ FreeGroup.invRev (a.rotate j) := by
  intro eq
  have adj : L515.CycRed TowerGlue.linv (a.rotate j) := by
    rintro k x y hx hy rfl
    exact S72.not_reduced_adj hx hy (S41.cycRed_rotate red j)
  have pos := (L515.primitive_rotate ha j).length_pos
  apply L515.not_winv_infix_pow TowerGlue.linv TowerGlue.linv_ne pos
    (L515.PwRed.of_cycRed adj) 2
  rw [TowerGlue.winv_linv,← eq,S41.pow_two]
  obtain ⟨u,h⟩ := (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩).symm.trans
    (show List.IsRotated a (a.rotate i) from ⟨i,rfl⟩)
  rw [← h]
  exact S41.rotate_infix_double _ _

theorem Selection.Root.length_ge_two {m n k : ℕ} {R : ℕ∞} {T : TowerFull m n 10 0 R}
    {a : Wd m} (ha : Selection.Root T k a) (hs : Selection.UpTo T k) (hk : 0 < k) :
    2 ≤ a.length := by
  by_contra! lt
  have pos := ha.prim.length_pos
  apply ha.fresh 1 hk
  rw [(hs.letters hk).1 rfl]
  exact ⟨a,rfl,S41.cycRed_pow ha.red n,by omega⟩

end Burnside253
