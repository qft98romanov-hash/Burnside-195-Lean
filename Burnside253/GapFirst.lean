-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LyndonGap
import Burnside253.Anchors
import Burnside253.SharpTwo

/-! Marks which were omitted from the initial registration have a
neighbouring long bar at a distance of at most minus two periods.
It forbids strict growth on that side and persists across a change
on the other side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span)
open FreeGroup (invRev)
open GapShield
variable {m n k N i j r a b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {O : Config m} {A B : Wd m} {I I' J J' M : Span}

namespace Cut49
def BlocksLeft (F : Roots (Fin m × Bool)) (A : Wd m) (r : ℕ) (I : Span) : Prop :=
  ∃ a J, Bar F A a J ∧ J.start < I.start ∧ Marked F A a J 30 ∧ 2*r ≤ J.contact I

def BlocksRight (F : Roots (Fin m × Bool)) (A : Wd m) (r : ℕ) (I : Span) : Prop :=
  ∃ a J, Bar F A a J ∧ I.start < J.start ∧ Marked F A a J 30 ∧ 2*r ≤ I.contact J

private theorem label_mark {v : Square.Label m} (hv : v ∈ Marks.all F.family A) :
    Marked F A v.line.p (span v) 30 := by
  have z : Marked F A v.line.p (span v) 47 := by
    obtain ⟨x,c,eq,rd,h⟩ := ordered_rich hv
    exact ⟨x,c,eq,rd,by rw [← eq]; exact h⟩
  exact z.weaken (d:=17)

theorem omitted (ix : Index F N p O) (gap : Gap N O j I)
    (h : Marked F O.w r I 47) :
    I.width < 51*r ∧ (BlocksLeft F O.w r I ∨ BlocksRight F O.w r I) := by
  have bar := h.bar (by decide)
  have rich : Square.Rich F O.w r I := by
    obtain ⟨x,c,rfl,rd,h⟩ := h
    exact ⟨x,c,rfl,rd,h⟩
  obtain ⟨u,hu,rfl,e⟩ := rich.hit
  change I = span u at e
  subst I
  have miss : ¬ Anchors.Required F O.w u := by
    intro yes
    obtain ⟨i,hi,eq,_⟩ := ix.covers u hu yes
    rcases le_or_gt i j with l|l
    · exact (gap.left _ hi l).ne (congrArg Span.start eq)
    · exact (gap.right _ hi l).ne (congrArg Span.start eq.symm)
  refine ⟨lt_of_not_ge (fun long => miss (.inl (Marked.of_long bar long))),?_⟩
  by_cases hl : Anchors.HighLeft F O.w u
  · obtain ⟨v,hv,lt,heavy⟩ := hl
    exact .inl ⟨_,_,Square.marked_bar hv,lt,label_mark hv,heavy⟩
  have hr : Anchors.HighRight F O.w u := by
    by_contra bad
    exact miss (.inr ⟨hl,bad⟩)
  obtain ⟨v,hv,lt,heavy⟩ := hr
  exact .inr ⟨_,_,Square.marked_bar hv,lt,label_mark hv,heavy⟩

theorem BlocksLeft.mirror (h : BlocksLeft (nextRoots T hn) A r I)
    (sel : D.Rel = Selection.nextRel T k) (bar : Bar (nextRoots T hn) A r I) :
    BlocksRight (nextRoots T hn) (invRev A) r (I.reflect A.length) := by
  obtain ⟨a,J,b,lt,mk,deep⟩ := h
  exact ⟨_,_,b.mirror sel,(reflect_lt b bar).mpr lt,mk.mirror (by decide) (b.mirror sel),
    by rwa [Span.reflect_contact b.bound bar.bound]⟩

theorem BlocksRight.mirror (h : BlocksRight (nextRoots T hn) A r I)
    (sel : D.Rel = Selection.nextRel T k) (bar : Bar (nextRoots T hn) A r I) :
    BlocksLeft (nextRoots T hn) (invRev A) r (I.reflect A.length) := by
  obtain ⟨a,J,b,lt,mk,deep⟩ := h
  exact ⟨_,_,b.mirror sel,(reflect_lt bar b).mpr lt,mk.mirror (by decide) (b.mirror sel),
    by rwa [Span.reflect_contact bar.bound b.bound]⟩

theorem BlocksLeft.preserves (h : BlocksLeft (nextRoots T hn) A r I)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b A B J J')
    (old : Bar (nextRoots T hn) A r I) (lt : I.start < J.start)
    (mk : Marked (nextRoots T hn) A r I 47) (same : I.start = I'.start) :
    BlocksLeft (nextRoots T hn) B r I' := by
  obtain ⟨a,K,bar,before,hit,deep⟩ := h
  obtain ⟨now,front⟩ := Corner.prefix_far ed sel bar old before lt (.inr (mk.weaken (d:=17)))
  refine ⟨_,_,now,before.trans_eq same,?_,?_⟩
  · exact hit.copy_front now rfl (Marked.take_prefix front.full front.same)
      (by have := hit.width; omega) le_rfl
  · unfold Span.contact at *
    rwa [← same]

theorem BlocksRight.prevents (h : BlocksRight (nextRoots T hn) A r I)
    (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b A B J J')
    (old : Bar (nextRoots T hn) A r I) (now : Bar (nextRoots T hn) B r I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (same : I.start = I'.start) (full : SamePrefix B A (I'.start+r)) :
    I'.width ≤ I.width := by
  obtain ⟨a,K,bar,before,hit,deep⟩ := h
  by_contra! gain
  exact deep.not_gt (cross_before mix ed sel old now lt lt' same
    (fun i hi => (full i (by rwa [← same])).symm) gain bar before hit)

end Cut49
end Burnside253.Paths.Track
