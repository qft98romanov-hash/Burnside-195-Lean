-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideTransfer
import Burnside253.SideGridPrefix
import Burnside253.SideFaceGlue

/-! A complete left arm cannot hold two whole rigid cells. One
cell is impossible when the fixed operand has no reader starting in it. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}


theorem SingleFace.kept {Z : Config m} (face : SingleFace T hn O Z i π)
    (e : O.w = P++ten b++U) (before : π ≤ P.length) :
    ∃ V, Z.w = V++ten b++U := by
  obtain ⟨K,eq,_⟩ := face.prefix
  refine ⟨K ++ P.drop π,?_⟩
  rw [eq,e,List.drop_append_of_le_length (by rw [List.length_append];omega),
    List.drop_append_of_le_length before]
  simp only [List.append_assoc]

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (bit : i ∈ active N (Incoming.solve A n))
    (face : LeftFace T hn O Y i σ c₀ π d)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c₀) (hi : d ≤ F.length+10*W.length)
    (cells : Cells Y.w V H) (rigid : Rigid (nextRoots T hn) V)
    (num : 3 ≤ H.whole c₀ d)
include h ix fw tg fixed pre src bit face stream eq lo hi cells rigid num

theorem full_two [Burnside253.Paths.Hub.Stable T] :
    U.length < π+(H.hi (H.starts c₀+1)-c₀) := by
  by_contra! fit
  obtain ⟨N',p',O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed hn fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre
  obtain ⟨on,win⟩ := mem_active.mp bit
  obtain ⟨P,b,Q,c,R,ex,old,one,two,hb,hc⟩ := face.pair cells rigid (by omega)
  have common : P++ten b++Q++ten c <+: O'.w :=
    (List.prefix_of_prefix_length_le (show P++ten b++Q++ten c <+: O.w from ⟨R,ex.symm⟩)
      src (two.trans fit)).trans pre
  obtain ⟨S,ey⟩ := common
  have target : O'.w = P++ten b++(Q++ten c++S) := by simp only [←ey,List.append_assoc]
  have off := h.transfer_last hf ix iy tg tf test on ex target hb hc
    (face.old.trans old)
    (fun alt => two.trans (face.two_inner ix on stream eq lo hi cells rigid num alt))
    (fun alt => one.trans (face.one_outer ix iy on pre src stream eq lo hi cells rigid
      (by omega) fit alt)) (.inl ⟨S,ey⟩)
  exact Bool.noConfusion (off.symm.trans win)

theorem full_one [Burnside253.Paths.Hub.Stable T] (single : SingleFace T hn O (g.v (patch i false true false)) i π)
    (avoid : ∀ s t, Marks.marked (nextRoots T hn).family X s t →
      π < s → s < π+(H.hi (H.starts c₀)-c₀) → False) :
    U.length < π+(H.hi (H.starts c₀)-c₀) := by
  by_contra! fit
  obtain ⟨N',p',O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed hn fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre avoid
  obtain ⟨on,win⟩ := mem_active.mp bit
  obtain ⟨P,b,Q,c,R,ex,old,one,two,hb,hc⟩ := face.pair cells rigid (by omega)
  have ex' : O.w = P++ten b++(Q++ten c++R) := by simp only [ex,List.append_assoc]
  have common : P++ten b <+: O'.w :=
    (List.prefix_of_prefix_length_le (show P++ten b <+: O.w from ⟨_,ex'.symm⟩)
      src (one.trans fit)).trans pre
  obtain ⟨S,ey⟩ := common
  have later (alt : On N' (i+1)) : (P++ten b).length ≤ (O'.s (i+1)).start := by
    apply one.trans
    apply face.one_outer_of_no_start ix iy on pre src stream eq lo hi cells rigid
      (by omega) fit _ alt
    intro on' lt early
    refine avoid _ (O'.s (i+1)).stop ?_ lt early
    obtain ⟨u,hit,span,_⟩ := iy.label on'
    rw [span]
    exact ⟨u,hit,rfl,(Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order).symm⟩
  have off := h.transfer_last hf ix iy tg tf test on ex ey.symm hb hc
    (face.old.trans old)
    (fun alt => two.trans (face.two_inner ix on stream eq lo hi cells rigid num alt))
    later (.inr (single.kept ex' old))
  exact Bool.noConfusion (off.symm.trans win)

end Records
end Burnside253.Paths.Track

