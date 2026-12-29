-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackAll

/-! Sweeping a shared word of offset 83 may cost 42 on the untouched
side. Every turn on this sweep remains visible in any sheet containing
its source, including at the full intermediate offset 125. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State)
open Sweep (Width Flip)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {hn : 229 ≤ n}

def LongPath (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  Relation.ReflTransGen (fun X Y => Strip T D 125 X ∧ Strip T D 125 Y ∧
    ChartWords.LongTurn T D X Y)

namespace Sheet
variable {x : State}

theorem closure125 (h : Sheet T D A w s hn) {Y : Wd m} (hx : Strip T D 125 (w x))
    (turn : ChartWords.LongTurn T D (w x) Y) : ∃ y, w y = Y := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := turn
  obtain ⟨z,⟨hit,l,r,p⟩,_⟩ := Marks.of_maxOcc (nextRoots_ctx T D (by omega) h.selected)
    eq occ ((at_root h.selected (by omega)).mpr root)
    ⟨n,(show U <+: _ from ⟨S,pow⟩).isInfix⟩ (by omega)
  have wd : z.width = U.length := by unfold Marks.Mark.width;omega
  obtain ⟨i,hi,st,_,le⟩ := h.cover x z hit (by omega)
  obtain ⟨L',U',R',a',S',eq',st',_,le',rt',_,pow',out'⟩ :=
    h.turn_at ((h.reads.width hx).mono (by omega)) hi
  have same := eq.symm.trans eq'
  rw [List.append_assoc,List.append_assoc] at same
  obtain ⟨rfl,tail⟩ := List.append_inj same (by omega)
  obtain ⟨rfl,rfl⟩ := List.append_inj tail (by omega)
  have ra := coincident root rt' ⟨S,pow⟩ ⟨S',pow'⟩ (by omega)
  subst a'
  have rs := List.append_cancel_left (pow.trans pow'.symm)
  subst S'
  exact ⟨_,out'.symm.trans out⟩

theorem source125 (h : Sheet T D A w s hn) {y : State}
    (hx : Width A n 125 x) (f : Flip A 190 x y) : ChartWords.LongTurn T D (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := f
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at (hx.mono (by omega)) hi
  rw [u,per] at big
  exact ⟨L,U,R,a,S,eq,root,occ,pow,by omega,out⟩

/-- Lift the entire path without specifying any alignment of indices
between the sheet running the sweep and the sheet following it. -/
theorem follow (h : Sheet T D A w s hn) {Y : Wd m}
    (path : LongPath T D (w x) Y) : ∃ y, w y = Y := by
  induction path with
  | refl => exact ⟨x,rfl⟩
  | tail _ e ih =>
    obtain ⟨y,hy⟩ := ih
    rw [← hy] at e
    exact h.closure125 e.1 e.2.2

theorem sweep83 (h : Sheet T D A w s hn) (hx : Strip T D 83 (w x)) :
    ∃ y, Core T D (w y) ∧ LongPath T D (w x) (w y) := by
  obtain ⟨y,hy,path⟩ := Sweep.core_keep_width h.good (by omega) (by decide) (h.reads.width hx)
  refine ⟨y,h.fit y 41 le_rfl hy,?_⟩
  clear hy
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail ih ⟨h.fit _ 125 (by decide) e.1,h.fit _ 125 (by decide) e.2.1,
      h.source125 e.1 e.2.2⟩

end Sheet

theorem LongPath.connected {X Y : Wd m} (hn : 229 ≤ n) (p : LongPath T D X Y) :
    Connected T D (n-40) X Y := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih =>
    obtain ⟨u,v,L,U,R,a,S,eq,root,occ,pow,big,out⟩ := e
    refine .trans _ _ _ ih (.rel _ _ ⟨widen u (by omega),widen v (by omega),
      L,U,R,a,S,eq,root,occ,pow,?_,out⟩)
    rw [show n-(n-22)=22 by omega]
    omega

end Burnside253.Paths
