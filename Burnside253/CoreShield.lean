-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HeavyGap
import Burnside253.Register49
import Burnside253.RichGap
import Burnside253.Drop49

/-! A 47-period reading shielded from all the active turns is either
registered or touches another long reading at one of its two ends. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k r a b d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I H J J' K M : Span}

/-- An intervening reading of length at least 47 periods. -/
def Rail (F : Roots (Fin m × Bool)) (X : Wd m) (M J : Span) : Prop :=
  ∃ a I, Bar F X a I ∧ M.start < I.start ∧ I.start < J.start ∧ Marked F X a I 47

theorem Rail.mirror (h : Rail (nextRoots T hn) X M J)
    (sel : D.Rel = Selection.nextRel T k)
    (m : Bar (nextRoots T hn) X r M) (j : Bar (nextRoots T hn) X b J) :
    Rail (nextRoots T hn) (invRev X) (J.reflect X.length) (M.reflect X.length) := by
  obtain ⟨_,_,i,l,u,sz⟩ := h
  exact ⟨_,_,i.mirror sel,(reflect_lt i j).mpr u,(reflect_lt m i).mpr l,sz.mirror (by decide) (i.mirror sel)⟩

theorem Rail.protect (h : Rail (nextRoots T hn) Y M J')
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mk : Marked (nextRoots T hn) Y r M 47) :
    Marked (nextRoots T hn) X r M 47 ∧ M.start < J.start := by
  obtain ⟨_,_,i,l,u,sz⟩ := h
  have m := of49 mk
  have wd := sz.width
  obtain ⟨old,lt⟩ := protected_front sel ed i m l u (by omega)
  exact ⟨Marked.unchanged sel ed m (l.trans u) old mk,lt⟩

/-- Transport the condition defining a compulsory 47-period occurrence.
A second occurrence between the target and the pivot prevents a large
contact from disappearing in the forward direction. -/
theorem Rail.essential (h : Rail (nextRoots T hn) Y M J')
    (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (mk : Marked (nextRoots T hn) X r M 47)
    (newM : Marked (nextRoots T hn) Y r M 47)
    (ess : Essential (nextRoots T hn) Y r M) : Essential (nextRoots T hn) X r M := by
  obtain ⟨d,K,newK,l,u,guard⟩ := h
  have sz := guard.width
  obtain ⟨H,oldK,same,lt,gain,full⟩ := Marked.pull sel ed newK u sz
  have order : M.start < H.start := l.trans_eq same.symm
  have oldM := of49 mk
  rcases ess with yes|clean
  · exact .inl (Marked.unchanged sel ed (of49 newM) (l.trans u) oldM yes)
  right
  intro a I mark rich
  have tag := rich_iff_mark.mp rich
  constructor
  · intro early
    obtain ⟨new,front⟩ := Corner.prefix_far ed sel mark oldM early (order.trans lt)
      (.inr (mk.weaken (d:=17)))
    have tag' := tag.copy_front new rfl (Marked.take_prefix front.full front.same)
      (by have := tag.width;omega) le_rfl
    exact (clean _ _ new (rich_iff_mark.mpr tag')).1 early
  intro early
  have room : 21*d + H.contact J ≤ H.width := by
    have hit := (oldK.contact (ed.bars sel hn).1 lt).1
    by_cases wide : K.width ≤ H.width
    · omega
    have bound := (cross_two mix ed sel oldK newK lt u same
      (fun i hi => (full _ (by omega)).symm)).1
    unfold Span.contact Span.stop at *
    omega
  rcases lt_or_ge I.start H.start with ltI|eq
  · obtain ⟨new,front⟩ := Corner.prefix_far ed sel mark oldK ltI lt (.inl room)
    have tag' := tag.copy_front new rfl (Marked.take_prefix front.full front.same)
      (by have := tag.width;omega) le_rfl
    exact (clean _ _ new (rich_iff_mark.mpr tag')).2 early
  have small := (clean _ _ newK (rich_iff_mark.mpr guard)).2 l
  unfold Span.contact at *
  omega

/-- A guard on the untouched side is unchanged. -/
theorem Rail.earlier (h : Rail (nextRoots T hn) Y I M)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mk : Marked (nextRoots T hn) Y r M 47) (lt : M.start < J'.start)
    (same : H.start = I.start) :
    Rail (nextRoots T hn) X H M := by
  obtain ⟨_,_,bar,before,after,sz⟩ := h
  have keep := (protected_marked sel ed (of49 mk) bar after lt
    (mk.weaken (d:=17))).1
  exact ⟨_,_,keep,same.trans_lt before,after,Marked.unchanged sel ed bar (after.trans lt) keep sz⟩

/-- A guard before another registered site is unchanged. -/
theorem Rail.before (h : Rail (nextRoots T hn) Y M I)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mid : Bar (nextRoots T hn) X a K)
    (room : 21*a + K.contact J ≤ K.width ∨ Marked (nextRoots T hn) X a K 30)
    (bound : I.start ≤ K.start) (lt : K.start < J.start)
    (lt' : I.start < J'.start) (same : H.start = I.start) :
    Rail (nextRoots T hn) X M H := by
  obtain ⟨d,L,bar,before,after,sz⟩ := h
  obtain ⟨R,old,e,_,_,_⟩ := Marked.pull sel ed bar (after.trans lt') sz.width
  have now := (Corner.prefix_far ed sel old mid ((e.trans_lt after).trans_le bound) lt room).1
  have eq := (now.inject bar e).1
  subst R
  exact ⟨_,_,old,before,after.trans_eq same.symm,Marked.unchanged sel ed bar (after.trans lt') old sz⟩

end Burnside253.Paths.Track.Cut49
