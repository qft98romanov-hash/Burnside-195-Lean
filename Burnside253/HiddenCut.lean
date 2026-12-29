-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SharpTwo

/-! A separator with 47 periods, or two separators with 27 periods
each, leaves a separator after either adjacent turn. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k p q r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Wd m} {I I' J J' H K H' : Span}

namespace Hidden

/-- The contact at the far side of a guard may use at most four
periods once the guard has less than 31 periods remaining. -/
def Buffer (p : ℕ) (H I : Span) : Prop :=
  31*p ≤ H.width ∨ (26*p ≤ H.width ∧ (I.contact H + 21*p ≤ H.width ∨ H.contact I + 21*p ≤ H.width))

theorem Buffer.reflect {v : ℕ} (h : Buffer p H I) (ha : H.stop ≤ v) (hb : I.stop ≤ v) :
    Buffer p (H.reflect v) (I.reflect v) := by
  unfold Buffer
  rw [Span.width_reflect,Span.reflect_contact ha hb,Span.reflect_contact hb ha]
  unfold Buffer at h
  tauto

theorem Buffer.unreflect {v : ℕ} (h : Buffer p (H.reflect v) (I.reflect v))
    (ha : H.stop ≤ v) (hb : I.stop ≤ v) : Buffer p H I := by
  unfold Buffer at h
  rw [Span.width_reflect,Span.reflect_contact ha hb,Span.reflect_contact hb ha] at h
  unfold Buffer
  tauto

theorem cut (ed : Square.Side T D r A B J J') (sel : D.Rel = Selection.nextRel T k)
    (middle : Bar (nextRoots T hn) A p H) (ord : H.start < J.start)
    (wide : 26*p ≤ H.width) : ∃ l, SamePrefix A B l ∧
      H.stop < l + 10*p + H.contact J := by
  have last := middle.order (ed.bars sel hn).1 ord
  have contact := (middle.contact (ed.bars sel hn).1 ord).1
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := middle
  refine ⟨l,change.same,?_⟩
  have cut := change.oldCut
  have pos := x.pos
  unfold Span.contact at contact ⊢
  rw [st] at contact ord ⊢
  by_cases early : H.stop < l
  · omega
  have side := change.oldSide.bound cx
    (read.restrict (a:=max H.start l) (b:=min H.stop L.length)
      (by omega) (by unfold Span.stop at *;omega) (by omega)) (by omega) (by omega)
  simp only [Span.stop] at side contact ⊢; omega

private theorem compare_run {l : ℕ} (pref : SamePrefix A B l)
    (old : Bar (nextRoots T hn) A p H) (now : Bar (nextRoots T hn) B p H')
    (same : H.start = H'.start) (room : H.start+p ≤ l) :
    min H.stop l ≤ H'.stop ∧ (H.stop < l → H'.stop = H.stop) := by
  obtain ⟨⟨wide,_⟩,x,cx,rfl,rx⟩ := old
  obtain ⟨⟨wide',_⟩,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=H.start) (n:=x.p) _ py.symm le_rfl
    intro i lo hi
    apply Option.some.inj
    rw [←rx.at_pos _ lo (by unfold Span.stop;omega),pref i (by omega),
        ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  have hi : min H.stop l ≤ H'.stop := by
    by_contra! bad
    exact ry.right ((pref _ (by omega)).symm.trans (rx.at_pos _ (by unfold Span.stop;omega) (by omega)))
  refine ⟨hi,?_⟩
  intro e
  by_contra! bad
  exact rx.right ((pref _ e).trans (ry.at_pos _ (by unfold Span.stop;omega) (by omega)))

theorem keep (ed : Square.Side T D r A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A s I) (now : Bar (nextRoots T hn) B s I')
    (same : I.start = I'.start) (middle : Bar (nextRoots T hn) A p H)
    (lt : I.start < H.start) (ord : H.start < J.start)
    (room : Buffer p H I) : I.width = I'.width := by
  rcases room with full|⟨wide,small⟩
  · have copy := (Corner.prefix_far ed sel old middle lt ord (.inr (Marked.of_long middle full))).1
    rw [(copy.inject now same).1]
  have right := (middle.contact (ed.bars sel hn).1 ord).1
  obtain ⟨l,pref,bound⟩ := cut ed sel middle ord wide
  have low : I.stop < l := by
    rcases small with le|le <;> simp only [Span.contact,Span.stop] at le right bound ⊢ <;> omega
  have := (compare_run pref old now same (by have := old.large;unfold Span.stop at low;omega)).2 low
  unfold Span.stop at this
  omega

/-- If a second 27-period separator lies to the right, no more than
one period of the first separator can be cut away. -/
theorem two_keep (ed : Square.Side T D r A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p H) (now : Bar (nextRoots T hn) B p H')
    (same : H.start = H'.start) (first : 27*p ≤ H.width)
    (second : Bar (nextRoots T hn) A q K) (wide : 27*q ≤ K.width)
    (lt : H.start < K.start) (ord : K.start < J.start) :
    26*p ≤ H'.width := by
  have cross := small_sum old second lt
  have right := (second.contact (ed.bars sel hn).1 ord).1
  obtain ⟨l,pref,bound⟩ := cut ed sel second ord (by omega)
  have low : H.stop ≤ l+p := by
    simp only [Span.contact,Span.stop] at cross right bound ⊢
    omega
  have := (compare_run pref old now same (by unfold Span.stop at low;omega)).1
  unfold Span.stop at low this
  omega

def Sufficient (F : Roots (Fin m × Bool)) (A : Wd m) (p : ℕ) (H J : Span) : Prop :=
  47*p ≤ H.width ∨ (27*p ≤ H.width ∧
    ∃ q K, Bar F A q K ∧ H.start < K.start ∧ K.start < J.start ∧ 27*q ≤ K.width)

theorem carry (mix : PairMix T) (ed : Square.Side T D r A B J J')
    (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p H) (lt : H.start < J.start)
    (room : Sufficient (nextRoots T hn) A p H J) :
    ∃ H', Bar (nextRoots T hn) B p H' ∧ H'.start = H.start ∧ H'.start < J'.start ∧
      Buffer p H' J' := by
  have pos := old.pos
  have wide : 27*p ≤ H.width := room.elim (by omega) And.left
  have good : 21*p + H.contact J ≤ H.width := by
    rcases room with w|⟨_,q,K,k,l,r,v⟩
    · have := (old.contact (ed.bars sel hn).1 lt).1
      omega
    have u := (old.contact k l).2
    have t := (k.contact (ed.bars sel hn).1 r).1
    unfold Span.contact Span.stop at u t ⊢
    omega
  obtain ⟨H',now,front,next,_⟩ := Corner.passLeft (d:=21*p) ed sel old lt (.inl ⟨rfl,.inl good⟩)
  refine ⟨H',now,front.same.symm,next,?_⟩
  by_cases full : 31*p ≤ H'.width
  · exact .inl full
  have same := front.same
  have minw : 26*p ≤ H'.width := by
    rcases room with w|⟨_,q,K,k,l,r,v⟩
    · have := front.loss
      omega
    have := two_keep ed sel old now same wide k v l r
    omega
  
  have small : H'.contact J' + 21*p ≤ H'.width := by
    have := (cross_two mix ed sel old now lt next same (Marked.take_prefix front.full same)).2
    unfold Span.contact
    unfold Span.stop at *
    omega
  exact .inr ⟨minw,.inr small⟩

end Hidden
end Burnside253.Paths.Track
