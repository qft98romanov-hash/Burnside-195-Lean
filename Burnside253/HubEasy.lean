-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubRank


/-! Parts of the repair conditions that hold for every Basic choice. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry Action
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {A B U V W P X Y : Wd m}

theorem free_next (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (f : FreeMod n T.Rel 10 k U) : FreeMod n (setData T D).Rel 10 (k+1) U := by
  refine ⟨f.1,?_⟩
  intro a prim fresh
  apply f.2 a prim
  intro j hj le
  rw [← setData_rel_of_le T D le]
  exact fresh j hj (by omega)

theorem tri_next (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (t : CanTriAt n 10 T.Rel k k U V W) :
    CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U V W :=
  ⟨free_next T D t.1,free_next T D t.2.1,free_next T D t.2.2.1,
    old_subgroup T D t.2.2.2⟩

namespace Basic
variable (c : Basic T D)
include c

theorem product_old (ha : A ∈ D.Can) (hb : B ∈ D.Can)
    (mem : T.can k (A++B) ∈ D.Can) :
    (T.dec k A B).Holds n 10 0 (setData T D).Rel D.can (k+1) A B := by
  obtain ⟨t,a,b,r,e⟩ := T.ih10 _ le_rfl _ _ (c.ih2 ha) (c.ih2 hb)
  exact ⟨tri_next T D t,a,b,r,(c.can_ext _).trans ((c.ih6 _ mem).trans e)⟩

theorem product_small (ha : A ∈ D.Can) (hb : B ∈ D.Can)
    (fit : Fits (roots D n) (n-44) (T.can k (A++B))) :
    (T.dec k A B).Holds n 10 0 (setData T D).Rel D.can (k+1) A B :=
  c.product_old ha hb (c.small _ ⟨T.toTower.can_mem _ le_rfl _,fit⟩)

theorem prefix_old (ha : A ∈ D.Can) (sub : P <+: A) (mem : T.can k P ∈ D.Can) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  obtain ⟨X,U,V,t,e,z⟩ := T.ih12 _ le_rfl _ _ (c.ih2 ha) sub
  exact ⟨_,_,_,tri_next T D t,e,(c.can_ext _).trans ((c.ih6 _ mem).trans z)⟩

end Basic
end Burnside253.Paths.Hub
