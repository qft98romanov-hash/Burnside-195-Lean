-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Gap89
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

theorem of49 (mk : Marked F X r M 47) : Bar F X r M := by
  have width := mk.width
  obtain ⟨x,c,e,run,_⟩ := mk
  exact Bar.of_long (by omega) c e run

/-- An intervening reading of length at least 47 periods. -/
def Buffer (F : Roots (Fin m × Bool)) (X : Wd m) (M J : Span) : Prop :=
  ∃ a I, Bar F X a I ∧ M.start < I.start ∧ I.start < J.start ∧ 47*a ≤ I.width

def Heavy (F : Roots (Fin m × Bool)) (X : Wd m) (r : ℕ) (M : Span) : Prop :=
  M.width < 51*r ∧ (BlocksLeft F X r M ∨ BlocksRight F X r M)

theorem Buffer.mirror (h : Buffer (nextRoots T hn) X M J)
    (sel : D.Rel = Selection.nextRel T k)
    (m : Bar (nextRoots T hn) X r M) (j : Bar (nextRoots T hn) X b J) :
    Buffer (nextRoots T hn) (invRev X) (J.reflect X.length) (M.reflect X.length) := by
  obtain ⟨_,_,i,l,u,sz⟩ := h
  exact ⟨_,_,i.mirror sel,(reflect_lt i j).mpr u,(reflect_lt m i).mpr l,sz⟩

theorem Heavy.mirror (h : Heavy (nextRoots T hn) X r M)
    (sel : D.Rel = Selection.nextRel T k) (m : Bar (nextRoots T hn) X r M) :
    Heavy (nextRoots T hn) (invRev X) r (M.reflect X.length) :=
  ⟨h.1,h.2.elim (fun l => .inr (l.mirror sel m)) (fun u => .inl (u.mirror sel m))⟩

theorem Buffer.protect (h : Buffer (nextRoots T hn) Y M J')
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mk : Marked (nextRoots T hn) Y r M 47) :
    Marked (nextRoots T hn) X r M 47 ∧ M.start < J.start := by
  obtain ⟨_,_,i,l,u,sz⟩ := h
  have m := of49 mk
  obtain ⟨old,lt⟩ := protected_front sel ed i m l u (by omega)
  exact ⟨Marked.unchanged sel ed m (l.trans u) old mk,lt⟩

/-- A heavy overlap on the edited side survives across the intervening
reading. Its witness cannot start later than the intervening reading. -/
theorem Buffer.keep (h : Buffer (nextRoots T hn) Y M J')
    (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (mk : Marked (nextRoots T hn) X r M 47)
    (heavy : Heavy (nextRoots T hn) X r M) : Heavy (nextRoots T hn) Y r M := by
  obtain ⟨d,K,newK,l,u,sz⟩ := h
  obtain ⟨H,oldK,same,lt,gain,full⟩ := Marked.pull sel ed newK u sz
  have order : M.start < H.start := l.trans_eq same.symm
  have oldM := of49 mk
  refine ⟨heavy.1,?_⟩
  rcases heavy.2 with left|right
  · exact .inl (left.preserves sel ed oldM (order.trans lt) mk rfl)
  obtain ⟨a,I,mark,early,tag,deep⟩ := right
  right
  have room : 21*d + H.contact J ≤ H.width := by
    have hit := (oldK.contact (ed.bars sel hn).1 lt).1
    by_cases wide : K.width ≤ H.width
    · omega
    have bound := (cross_two mix ed sel oldK newK lt u same
      (fun i hi => (full _ (by omega)).symm)).1
    unfold Span.contact Span.stop at *
    omega
  rcases lt_trichotomy I.start H.start with ltI|eq|gt
  · obtain ⟨new,front⟩ := Corner.prefix_far ed sel mark oldK ltI lt (.inl room)
    refine ⟨_,_,new,early,?_,deep⟩
    exact tag.copy_front new rfl (Marked.take_prefix front.full front.same)
      (by have := tag.width;omega) le_rfl
  · refine ⟨_,_,newK,l,Marked.of_long newK (by omega),?_⟩
    unfold Span.contact at deep ⊢
    rwa [←same,←eq]
  · have a := (oldM.contact oldK order).2
    have b := (oldK.contact mark gt).1
    have pos := oldM.pos
    unfold Span.contact Span.stop at *
    omega

/-- A guard on the untouched side is unchanged. -/
theorem Buffer.earlier (h : Buffer (nextRoots T hn) Y I M)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mk : Marked (nextRoots T hn) Y r M 47) (lt : M.start < J'.start)
    (same : H.start = I.start) :
    Buffer (nextRoots T hn) X H M := by
  obtain ⟨_,_,bar,before,after,sz⟩ := h
  have keep := (protected_marked sel ed (of49 mk) bar after lt
    (mk.weaken (d:=17))).1
  exact ⟨_,_,keep,same.trans_lt before,after,sz⟩

/-- A guard before another registered site is unchanged. -/
theorem Buffer.before (h : Buffer (nextRoots T hn) Y M I)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mid : Bar (nextRoots T hn) X a K)
    (room : 21*a + K.contact J ≤ K.width ∨ Marked (nextRoots T hn) X a K 30)
    (bound : I.start ≤ K.start) (lt : K.start < J.start)
    (lt' : I.start < J'.start) (same : H.start = I.start) :
    Buffer (nextRoots T hn) X M H := by
  obtain ⟨d,L,bar,before,after,sz⟩ := h
  obtain ⟨R,old,e,_,_,_⟩ := Marked.pull sel ed bar (after.trans lt') sz
  have now := (Corner.prefix_far ed sel old mid ((e.trans_lt after).trans_le bound) lt room).1
  have eq := (now.inject bar e).1
  subst R
  exact ⟨_,_,old,before,after.trans_eq same.symm,sz⟩

end Burnside253.Paths.Track.Cut49
