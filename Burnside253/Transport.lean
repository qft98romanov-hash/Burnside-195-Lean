-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportBar

/-! # Transport of a turn between two tracks

The tracks may have different numbers of marks and different period
tables. Only the interior span that is turned has to have equal periods
and equal relative starts. The outputs agree letter by letter from the
start of the left mark to the end of the right mark. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k N N' l r j i l' r' j' i' : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B C E : Config m} {D : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {s s' : Finset ℕ} {F : Roots (Fin m × Bool)}

def sectionWord (A : Config m) (l r : ℕ) : Wd m :=
  part A.w (A.s l).start (A.s r).stop

def Same (A C : Config m) (l r l' r' : ℕ) : Prop :=
  sectionWord A l r = sectionWord C l' r'

def slot (A : Config m) (l i : ℕ) := atCut (A.s l).start (A.s i)

/-- One step strictly inside a pair of marks. The 11-period margins
at the outer marks follow from the debt inequality. -/
structure Pass (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (s : Finset ℕ) (l j r : ℕ) (A B : Config m) : Prop where
  before : Valid T hn N p s A
  after : Ordered (nextRoots T hn) N p B
  move : Step T D hn N p j A B
  lo : On N l
  hi : On N r
  lt : l < j
  gt : j < r
  fresh : j ∉ s

theorem inside (o : Ordered F N p A) (lo : On N l) (hi : On N r)
    (li : l ≤ i) (ir : i ≤ r) :
    (A.s l).start ≤ (A.s i).start ∧ (A.s i).stop ≤ (A.s r).stop := by
  have on : On N i := by unfold On at *;omega
  constructor
  · rcases li.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (o.lt _ _ lo on lt).le
  · rcases ir.eq_or_lt with rfl|lt
    · exact le_rfl
    exact ((o.bar _ on).order (o.bar _ hi) (o.lt _ _ on hi lt)).le

theorem local_bar (o : Ordered F N p A) (lo : On N l) (hi : On N r)
    (li : l ≤ i) (ir : i ≤ r) :
    Bar F (sectionWord A l r) (p i) (slot A l i) := by
  obtain ⟨x,y⟩ := inside o lo hi li ir
  exact within (o.bar i (by unfold On at *;omega)) x y

namespace Pass
variable (e : Pass T D hn N p s l j r A B)
include e

theorem present (li : l ≤ i) (ir : i ≤ r) : On N i :=
  ⟨lt_of_lt_of_le e.lo.1 li,ir.trans e.hi.2⟩

theorem current : On N j := e.present e.lt.le e.gt.le

theorem guarded (sel : D.Rel = Selection.nextRel T k) :
    Gates T A.w B.w (A.s l).start (A.s r).stop (B.s r).stop := by
  have bv := e.before
  have av := e.after
  exact gates sel (bv.bar _ e.lo) (bv.bar _ e.hi) (av.bar _ e.lo) (av.bar _ e.hi)
    (bv.lt _ _ e.lo e.hi (e.lt.trans e.gt)) (av.lt _ _ e.lo e.hi (e.lt.trans e.gt))
    (e.move.left _ e.lo e.lt) (e.move.right _ e.hi e.gt)
    (bv.leftRoom e.lo e.fresh e.lt) (bv.rightRoom e.hi e.fresh e.gt)

theorem front : (A.s l).start = (B.s l).start := (e.move.left _ e.lo e.lt).same

theorem left (li : l ≤ i) (lt : i < j) :
    (slot A l i).start = (slot B l i).start := by
  have st := (e.move.left _ (e.present li (lt.trans e.gt).le) lt).same
  simp only [slot,cut_start,e.front,st]

theorem right (gt : j < i) (ir : i ≤ r) :
    (sectionWord A l r).length-(slot A l i).stop =
      (sectionWord B l r).length-(slot B l i).stop := by
  have li := (e.lt.trans gt).le
  have hi := e.present li ir
  have u := (e.before.bar _ hi).bound
  have v := (e.after.bar _ hi).bound
  have a := (e.before.bar _ e.hi).bound
  have b := (e.after.bar _ e.hi).bound
  have x : A.w.length-(A.s i).stop = B.w.length-(B.s i).stop :=
    Front.same (e.move.right _ hi gt)
  have y : A.w.length-(A.s r).stop = B.w.length-(B.s r).stop :=
    Front.same (e.move.right _ e.hi e.gt)
  obtain ⟨la,ra⟩ := inside e.before.toOrdered e.lo e.hi li ir
  obtain ⟨lb,rb⟩ := inside e.after e.lo e.hi li ir
  rw [sectionWord,sectionWord,size a,size b,slot,slot,cut_stop la,cut_stop lb]
  unfold Span.stop at *
  omega

end Pass

/-- Equality of the two raw windows is propagated by the actual
normalized turn, together with the whole new centre span. -/
theorem step (a : Pass T D hn N p s l j r A B) (b : Pass T D hn N' p' s' l' j' r' C E)
    (sel : D.Rel = Selection.nextRel T k) (same : Same A C l r l' r')
    (period : p j = p' j') (start : (slot A l j).start = (slot C l' j').start) :
    Same B E l r l' r' ∧ slot B l j = slot E l' j' := by
  obtain ⟨li,ri⟩ := inside a.before.toOrdered a.lo a.hi a.lt.le a.gt.le
  obtain ⟨lj,rj⟩ := inside a.after a.lo a.hi a.lt.le a.gt.le
  obtain ⟨lk,rk⟩ := inside b.before.toOrdered b.lo b.hi b.lt.le b.gt.le
  obtain ⟨lm,rm⟩ := inside b.after b.lo b.hi b.lt.le b.gt.le
  rw [← a.front] at lj
  rw [← b.front] at lm
  have right := b.move.side
  rw [← period] at right
  unfold Same sectionWord slot
  rw [← a.front,← b.front]
  exact turn a.move.side right sel (a.guarded sel) (b.guarded sel)
    li ri lj rj lk rk lm rm (a.after.bar _ a.hi).bound same start

/-- Carry *every* other corresponding mark, including both endpoint
marks, through that same turn. The one conserved coordinate fixes
the other by maximality on the shared subword. -/
theorem carry (a : Pass T D hn N p s l j r A B) (b : Pass T D hn N' p' s' l' j' r' C E)
    (same : Same A C l r l' r') (out : Same B E l r l' r')
    (li : l ≤ i) (ir : i ≤ r) (li' : l' ≤ i') (ir' : i' ≤ r')
    (ord : i < j ∧ i' < j' ∨ j < i ∧ j' < i') (old : slot A l i = slot C l' i') :
    slot B l i = slot E l' i' := by
  have ba := local_bar a.after a.lo a.hi li ir
  have bb := local_bar b.after b.lo b.hi li' ir'
  unfold Same at same out
  rw [out] at ba
  rcases ord with ⟨low,low'⟩|⟨high,high'⟩
  · exact (ba.inject bb (by rw [← a.left li low,← b.left li' low',old])).1
  apply ba.ends bb
  conv => lhs; rw [← out,← a.right high ir,same,old]
  rw [b.right high' ir']

end Burnside253.Paths.Track.Transport
