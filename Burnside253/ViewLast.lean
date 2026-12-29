-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TailChartSeven
import Burnside253.CornerBars
import Burnside253.RichGap

/-! The last mark of an old normalized prefix, read in the full word.
Even when it falls below the indexing threshold, the surviving bar
separates its beginning from every later indexed mark. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Square (Bar Span)
variable {m n k N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {P Q L U V : Wd m} {O O' : Config m} {p q : ℕ → ℕ}

private theorem index_bar {F : Roots (Fin m × Bool)} {i : ℕ}
    (ix : Index F N p O) (hi : On N i) :
    Bar F O.w (p i) (O.s i) := by
  obtain ⟨u,h,s,d⟩ := ix.label hi
  rw [s,d]
  exact Square.marked_bar h

namespace TailChart
variable (t : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q O')
include t ix

/-- Copy the visible part of the last mark with its left blocker,
then extend on exactly the same line in the second word. -/
theorem last_bar (front : ∀ d, Forward ix d) (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N N) :
    ∃ I, Bar (nextRoots T hn) O'.w (p N) I ∧ I.start = (O.s N).start ∧
      min L.length (O.s N).stop ≤ I.stop ∧
      ∃ x, (nextRoots T hn).family.current x ∧ x.p = p N ∧ Run O'.w x I.start I.stop ∧
        Run O.w x (O.s N).start (O.s N).stop ∧
        ∃ a, I.start ≤ a ∧ x.clean a ∧ a+47*x.p ≤ (O.s N).stop ∧ a+37*x.p ≤ I.stop ∧
        (a+40*x.p ≤ I.stop ∨ ∀ j, On N j → j < N → (O.s j).stop < a+7*x.p) := by
  have left := (t.reach ix ex hi).1
  have width := ix.width_lower hi
  have same : SamePrefix O.w O'.w L.length := by
    intro i h
    rw [ex,t.target,ey,t.source,List.append_assoc,
      List.getElem?_append_left h,List.getElem?_append_left h]
  have len : L.length ≤ O'.w.length := by
    rw [ey,t.source,List.length_append,List.length_append]
    omega
  have raw : ∃ x, (nextRoots T hn).family.current x ∧ x.p = p N ∧
      Run O.w x (O.s N).start (O.s N).stop ∧
      ∃ a, (O.s N).start ≤ a ∧ a+47*x.p ≤ (O.s N).stop ∧ x.clean a ∧
        (a+50*x.p ≤ (O.s N).stop ∨ ∀ j, On N j → j < N → (O.s j).stop < a+7*x.p) := by
    rcases (front ((O.s N).stop+1)).light N hi (by omega) with full|low
    · obtain ⟨x,c,pn,run,a,lo,up,clean⟩ := full
      exact ⟨x,c,pn,run,a,lo,by omega,clean,.inl (by omega)⟩
    obtain ⟨x,c,pn,run,a,lo,up,clean⟩ := ix.rich hi
    refine ⟨x,c,pn,run,a,lo,up,clean,.inr ?_⟩
    intro j hj lt
    have := low _ _ (ix.bar hj) (ix.rich hj) (ix.strict hj hi lt).1
    unfold Span.contact at this
    omega
  obtain ⟨x,hx,per,run,a,lo,up,cl,good⟩ := raw
  have last := (t.reach ix ex hi).2
  have vis := (run.restrict (a:=(O.s N).start) (b:=min L.length (O.s N).stop)
    le_rfl (by unfold Span.stop;omega) (min_le_right ..)).copy same (min_le_left ..) len
  obtain ⟨e,le,rr⟩ := extend_right vis (by
    intro i hi
    rw [←same i (by omega)]
    exact run.left i hi)
  have stop : (⟨(O.s N).start,e-(O.s N).start⟩ : Span).stop = e :=
    Nat.add_sub_of_le rr.order
  refine ⟨⟨(O.s N).start,e-(O.s N).start⟩,Bar.of_long ?_ hx per ?_,rfl,by rw [stop];exact le, x,hx,per,?_,run,a,lo,cl,up,?_,?_⟩
  · change 11*p N ≤ e-(O.s N).start
    unfold Span.stop at le
    omega
  · rw [stop]; exact rr
  · rw [stop]; exact rr
  · rw [stop];omega
  · rw [stop];exact good.imp_left (by intro;omega)

include iy

/-- A missing last mark still leaves a maximal bar in the full word.
It reaches the boundary of the common prefix, and less than 11 periods
of it can meet the following mark. -/
theorem last_view [Forward ix L.length] [Forward iy L.length] (front : ∀ d, Forward ix d) (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N N) :
    (On M N ∧ (O.s N).start = (O'.s N).start ∧ p N = q N) ∨
    ∃ I, Bar (nextRoots T hn) O'.w (p N) I ∧ I.start = (O.s N).start ∧
      L.length ≤ I.stop ∧ I.width < 52*p N ∧
      ∃ a, (O.s N).start ≤ a ∧ a+20*p N ≤ L.length ∧ a+20*p N ≤ (O.s N).stop ∧
        (∀ j, On N j → j < N → (O.s j).stop < a) ∧
        ∀ _ : On M N, a+20*p N < (O'.s N).start := by
  by_cases ok : On M N ∧ (O.s N).start = (O'.s N).start ∧ p N = q N
  · exact .inl ok
  obtain ⟨I,bar,start,room,x,cx,px,rx,orig,a,lo,cl,up,fit,good⟩ := t.last_bar ix front ex ey hi
  have left := (t.reach ix ex hi).1
  have before (j) (hj : On N j) (lt : j < N) : (O.s j).stop < a+10*p N := by
    obtain ⟨_,y,cy,py,ry⟩ := index_bar ix hj
    obtain ⟨l,r⟩ := ix.strict hj hi lt
    by_contra! bad
    have sh := orig.common ry.toReads (l:=(O.s N).start) (r:=(O.s j).stop)
      le_rfl l.le r.le le_rfl
    exact sh.no_clean_left cx cy (ry.distinct orig l r (by omega)).symm
      (by omega) (by omega) cl
  have choice : ∃ c, (O.s N).start ≤ c ∧ c+20*p N ≤ L.length ∧ c+20*p N ≤ (O.s N).stop ∧
      (∀ j, On N j → j < N → (O.s j).stop < c) ∧ x.clean (c+30*p N) ∧ c+30*p N ≤ I.stop := by
    have := (t.reach ix ex hi).2
    rcases good with extra|low
    · exact ⟨a+10*p N,by omega,by omega,by omega,before,
        by rw [show a+10*p N+30*p N=a+40*x.p by omega];exact (x.clean_mul a 40).mpr cl,by omega⟩
    exact ⟨a+7*p N,by omega,by omega,by omega,by rwa [←px],
      by rw [show a+7*p N+30*p N=a+37*x.p by omega];exact (x.clean_mul a 37).mpr cl,by omega⟩
  obtain ⟨c,ca,ca',last,prev,clean,ce⟩ := choice
  have sep (hm : On M N) : c+20*p N < (O'.s N).start := by
    have other := index_bar iy hm
    rcases lt_trichotomy I.start (O'.s N).start with lt|eq|gt
    · have end' := bar.order other lt
      obtain ⟨_,y,cy,py,ry⟩ := other
      by_contra! low
      have h := rx.common ry.toReads (l:=(O'.s N).start) (r:=I.stop)
        lt.le le_rfl le_rfl end'.le
      exact h.no_clean_right cx cy (rx.distinct ry lt end' (by omega))
        (by omega) (by omega) clean
    · exact (ok ⟨hm,start.symm.trans eq,(bar.inject other eq).2⟩).elim
    have h := (other.contact bar gt).2
    unfold Span.contact at h
    have src : O'.w = L++(U++Q) := by rw [ey,t.source,List.append_assoc]
    have shared := (iy.prefix_site ix src (ex.trans t.target) hm (by omega)).2.1
    rw [shared, start] at gt
    exact (lt_irrefl _ gt).elim
  have small : I.width < 52*p N := by
    by_contra! long
    obtain ⟨u,hit,pu,su⟩ := bar.hit long
    obtain ⟨j,hj,sj,_⟩ := iy.locate hit (.inl (by
      rw [Anchors.Full,pu]
      change I = Square.span u at su
      rw [←su]
      exact Marked.of_long bar (by omega)))
    have st : I.start = (O'.s j).start := by rw [su];exact sj.symm
    have ge : N ≤ j := by
      by_contra! lt
      have h : On N j := ⟨hj.1,lt.le⟩
      have copy := (t.all_but_last ix iy ex ey h lt).2.1
      have strict := (ix.strict h hi lt).1
      rw [copy] at strict
      omega
    have hm : On M N := ⟨hi.1,ge.trans hj.2⟩
    have h := sep hm
    have := (iy.le_start hm hj).mp ge
    omega
  refine .inr ⟨I,bar,start,?_,small,c,ca,ca',last,prev,sep⟩
  by_contra! before
  have room' : (O.s N).stop < L.length := by omega
  obtain ⟨on,eq,pn⟩ := t.shared ix iy ex ey hi room'
  exact ok ⟨on,congrArg Span.start eq,pn⟩

theorem last_cases [Forward ix L.length] [Forward iy L.length] (front : ∀ d, Forward ix d) (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N N) :
    (On M N ∧ (O.s N).start = (O'.s N).start ∧ p N = q N) ∨
    (L.length < (O.s N).start+52*p N ∧
      ∃ a, (O.s N).start ≤ a ∧ a+20*p N ≤ L.length ∧ a+20*p N ≤ (O.s N).stop ∧
        (∀ j, On N j → j < N → (O.s j).stop < a) ∧
        ∀ _ : On M N, a+20*p N < (O'.s N).start) := by
  rcases t.last_view ix iy front ex ey hi with ok|⟨I,_,st,vis,short,sep⟩
  · exact .inl ok
  have := (t.reach ix ex hi).1
  unfold Span.stop at vis
  exact .inr ⟨by omega,sep⟩

theorem last_shared [Forward ix L.length] [Forward iy L.length] (front : ∀ d, Forward ix d) (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N N)
    (room : (O.s N).start+52*p N ≤ L.length) :
    On M N ∧ (O.s N).start = (O'.s N).start ∧ p N = q N :=
  (t.last_cases ix iy front ex ey hi).resolve_right fun h => room.not_gt h.1

end TailChart
end Burnside253.Paths.Hub

