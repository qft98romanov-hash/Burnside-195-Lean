-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GapFirst

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Wd m} {I I' J J' Z : Span}

/-- A strict loss implies a short overlap on the output side with every
thirty-period right guard. -/
theorem cross_after (mix : PairMix T) (ed : Square.Side T D q A B J J')
    (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (same : I.start = I'.start) (full : SamePrefix A B (I.start+p))
    (loss : I'.width < I.width)
    (guard : Bar (nextRoots T hn) B r Z) (next : I'.start < Z.start)
    (marked : Marked (nextRoots T hn) B r Z 30) : I'.contact Z < 2*p := by
  rcases lt_or_ge Z.start J'.start with before|after
  · have copy := (GapShield.protected_marked sel ed guard now next before marked).1
    have eq := (old.inject copy same).1
    rw [eq] at loss
    omega
  have := (cross_two mix ed sel old now lt lt' same full).2
  have := old.pos
  unfold Span.contact Span.stop at *
  omega

end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
variable {m n k p q i j d N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {A B : Wd m} {I I' J J' : Span}
    {O : Config m} {r : ℕ → ℕ} {x : State}

theorem Cut49.BlocksRight.maximal (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D q A B J J' ∨ Square.Side T D q B A J' J)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (front : Front p d A B I I' ∨ Front p d B A I' I)
    (h : Cut49.BlocksRight (nextRoots T hn) A p I) : I'.width ≤ I.width := by
  obtain ⟨r,Z,bar,ltz,mark,over⟩ := h
  have same : I.start = I'.start := front.elim Front.same (fun h => h.same.symm)
  have full : A.take (I.start+10*p) = B.take (I'.start+10*p) :=
    front.elim Front.full (fun h => h.full.symm)
  by_contra! bad
  rcases ed with ed|ed
  · exact over.not_gt (cross_before mix ed sel old now lt lt' same
      (Marked.take_prefix full same) bad bar ltz mark)
  exact over.not_gt (cross_after mix ed sel now old lt' lt same.symm
    (Marked.take_prefix full.symm same.symm) bad bar ltz mark)

theorem Cut49.BlocksLeft.maximal (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D q A B J J' ∨ Square.Side T D q B A J' J)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (lt' : J'.start < I'.start)
    (back : Back p d A B I I' ∨ Back p d B A I' I)
    (h : Cut49.BlocksLeft (nextRoots T hn) A p I) : I'.width ≤ I.width := by
  have bars : Bar (nextRoots T hn) A q J ∧ Bar (nextRoots T hn) B q J' := by
    rcases ed with e|e
    · exact e.bars sel hn
    exact (e.bars sel hn).symm
  exact Cut49.BlocksRight.maximal (I:=I.reflect A.length) (I':=I'.reflect B.length) (J:=J.reflect A.length) (J':=J'.reflect B.length) (d:=d) (q:=q) mix sel (ed.imp (fun e => e.mirror sel) (fun e => e.mirror sel))
    (old.mirror sel) (now.mirror sel) ((Marked.reflect_lt bars.1 old).mpr lt)
    ((Marked.reflect_lt bars.2 now).mpr lt') back (h.mirror sel old)

namespace Cube
variable (g : Cube T D hn N r O)


theorem blocked_bound (mix : PairMix T) (hi : On N i)
    (left : j < i → Cut49.BlocksLeft (nextRoots T hn) (g.v x).w (r i) ((g.v x).s i))
    (right : i < j → Cut49.BlocksRight (nextRoots T hn) (g.v x).w (r i) ((g.v x).s i))
    (ne : i ≠ j) (b : Bool) : g.w (Function.update x j b) i ≤ g.w x i := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j b) = g.v x := g.agree fun t ht =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    unfold w;rw [eq]
  let y := Function.update x j b
  have step : Step T D hn N r j (g.v x) (g.v y) ∨
      Step T D hn N r j (g.v y) (g.v x) ∨ y = x := by
    have e := g.pair hj x
    unfold y
    cases bit : x j <;> cases b
    · exact .inr (.inr (by rw [←bit, Function.update_eq_self]))
    · rw [←bit,Function.update_eq_self] at e; exact .inl e
    · rw [←bit,Function.update_eq_self] at e; exact .inr (.inl e)
    · exact .inr (.inr (by rw [←bit, Function.update_eq_self]))
  change g.w y _ ≤ _
  rcases step with e|e|eq
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact (right lt).maximal mix g.rules.selected (.inl e.side) ((g.valid x).bar _ hi)
        ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hi hj lt) ((g.valid y).lt _ _ hi hj lt)
        (.inl (e.left _ hi lt))
    exact (left gt).maximal mix g.rules.selected (.inl e.side) ((g.valid x).bar _ hi)
      ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hj hi gt) ((g.valid y).lt _ _ hj hi gt)
      (.inl (e.right _ hi gt))
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact (right lt).maximal mix g.rules.selected (.inr e.side) ((g.valid x).bar _ hi)
        ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hi hj lt) ((g.valid y).lt _ _ hi hj lt)
        (.inr (e.left _ hi lt))
    exact (left gt).maximal mix g.rules.selected (.inr e.side) ((g.valid x).bar _ hi)
      ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hj hi gt) ((g.valid y).lt _ _ hj hi gt)
      (.inr (e.right _ hi gt))
  rw [eq]


end Cube
end Burnside253.Paths.Track
