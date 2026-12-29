-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TailChart
import Burnside253.ChooseCuts

/-! A nonempty set of turns changes the original prefix by the
eleventh period of its first changed site. This point still lies
strictly before the old normalizing cut. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State)
open Square (Bar Span)
open Burnside253.Step (withRoots)
variable {m n k d i j N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {P Q L U V W Y : Wd m} {p : ℕ → ℕ}
    {I J : Span} {F : Roots (Fin m × Bool)}

private theorem take_small {a b : ℕ} (h : W.take a = Y.take a) (le : b ≤ a) :
    W.take b = Y.take b := by
  simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take b) h

/-- A full period in the common prefix identifies the two phased
lines. The left blocker of the later-starting run is then visible. -/
theorem Square.Bar.overlap_start (h : Bar F W d I) (f : Bar F Y d J)
    (large : 11*d ≤ I.width) (old : J.start < I.start+10*d) (late : I.start+d ≤ J.stop)
    (same : W.take (I.start+11*d) = Y.take (I.start+11*d)) : I.start = J.start := by
  have pre : SamePrefix W Y (I.start+11*d) := by
    intro a ha
    rw [← List.getElem?_take_of_lt ha,same,List.getElem?_take_of_lt ha]
  obtain ⟨s,x,_,px,u⟩ := h
  obtain ⟨t,y,_,py,v⟩ := f
  have eq : x = y := by
    apply eq_of_one (s:=max I.start J.start) (n:=d) _ (px.trans py.symm) px.le
    intro z l r
    unfold Span.stop at late
    apply Option.some.inj
    rw [← u.at_pos z (by omega) (by unfold Span.stop;omega),pre _ (by omega)]
    exact v.at_pos z (by omega) (by unfold Span.stop;omega)
  subst y
  rcases lt_trichotomy I.start J.start with lt|eq|lt
  · apply False.elim
    apply v.left (J.start-1) (by omega)
    rw [← pre _ (by omega)]
    exact u.at_pos _ (by omega) (by unfold Span.stop;omega)
  · exact eq
  · apply False.elim
    apply u.left (I.start-1) (by omega)
    rw [pre _ (by omega)]
    exact v.at_pos _ (by omega) (by omega)

namespace Track
variable {O Z : Config m} {s : Finset ℕ}

theorem Reach.before_cost (r : Reach T D hn N p O s Z) (hi : On N i)
    (past : ∀ j ∈ s, i < j) :
    Front (p i) (if i+1 ∈ s then 21*p i else 0) O.w Z.w (O.s i) (Z.s i) := by
  induction r with
  | base _ => exact ⟨rfl,by omega,by omega,rfl,rfl⟩
  | @turn s A B j prev hj fresh _ move ih =>
    have lt := past j (Finset.mem_insert_self j s)
    have f := ih (fun j h => past _ (Finset.mem_insert_of_mem h))
    apply f.compose (move.left _ hi lt)
    by_cases h : i+1 = j
    · simp [cost,h,fresh]
    simp [cost,h]

namespace Cube
variable (g : Cube T D hn N p O)

theorem first_change11 (x : State) (hi : On N i) (bit : x i = true)
    (before : ∀ j, On N j → j < i → x j = false) :
    O.w.take ((O.s i).start+11*p i) ≠ (g.v x).w.take ((O.s i).start+11*p i) := by
  intro same
  let y := Function.update x i false
  have past : ∀ j ∈ active N y, i < j := by
    intro j hj
    obtain ⟨on,t⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · rw [show y j = x j from Function.update_of_ne lt.ne _ _,before j on lt] at t
      contradiction
    · simp [y] at t
    · exact gt
  obtain ⟨st,_,pre⟩ := g.first32 hi y past
  have side := (g.pair hi x).side
  rw [← bit,Function.update_eq_self] at side
  have key : (g.v y).w.take (((g.v y).s i).start+10*p i) =
      (g.v x).w.take (((g.v y).s i).start+10*p i) := by
    rw [st]
    exact (take_small pre (by omega)).trans (take_small same (by omega))
  obtain ⟨early,late⟩ := side.overlap_prefix g.rules.selected key
  unfold y at st
  rw [st] at early late
  have old := (g.valid zero).bar i hi
  rw [g.start] at old
  have large := (g.valid zero).low i hi
  rw [g.start,active_zero] at large
  simp [debt] at large
  have eq := old.overlap_start ((g.valid x).bar i hi) (by omega) early late.le same
  have identical : (g.v x).phase p i = O.phase p i := by
    rw [Config.phase,Config.phase,← eq,List.take_drop,List.take_drop,
      take_small same (by omega : (O.s i).start+p i ≤ (O.s i).start+11*p i)]
  have rt := g.phase_root hi
  have ph := g.vertex_phase hi x
  rw [bit] at ph
  exact Hub.rotate_ne_invRev rt.prim rt.red 0
    ((g.coord x i) % ((O.phase p i).length:ℤ)).toNat
    ((List.rotate_zero _).trans (identical.symm.trans ph))

end Cube
end Track


namespace Hub
open Track

def FirstTurn (N : ℕ) (x : State) (i : ℕ) : Prop :=
  On N i ∧ x i = true ∧ ∀ j, On N j → j < i → x j = false

theorem first_turn {x : State} (active : ∃ i, On N i ∧ x i = true) :
    ∃ i, FirstTurn N x i := by
  classical
  obtain ⟨hi,bit⟩ := Nat.find_spec active
  refine ⟨Nat.find active,hi,bit,?_⟩
  intro j hj lt
  cases h : x j
  · rfl
  exact (Nat.find_min active lt ⟨hj,h⟩).elim

namespace TailChart
variable {O : Config m} {g : Cube T D hn N p O} {x : State}
    (t : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
    (ex : O.w = T.can k P)
include t ix ex

theorem first_cut (first : FirstTurn N x i)
    (left : W <+: P) (right : W <+: (g.v x).w) :
    W.length < (O.s i).start+11*p i := by
  have top := (t.reach ix ex first.1).1
  let a := (O.s i).start+11*p i
  have old : O.w.take a = P.take a := by
    rw [ex,t.target,t.source,List.take_append_of_le_length (by unfold a;omega),
      List.take_append_of_le_length (by unfold a;omega)]
  by_contra! bad
  apply g.first_change11 x first.1 first.2.1 first.2.2
  exact old.trans (take_small ((List.prefix_iff_eq_take.mp left).symm.trans
    (List.prefix_iff_eq_take.mp right)) bad)

/-- The changed common prefix is strictly inside L, independently
of how many later bits have also been changed. -/
theorem changed_common (active : ∃ i, On N i ∧ x i = true)
    (left : W <+: P) (right : W <+: (g.v x).w) : W.length < L.length := by
  obtain ⟨i,first⟩ := first_turn active
  have := t.first_cut ix ex first left right
  have := (t.reach ix ex first.1).1
  omega

theorem reduce (x : State) (g : Cube T D hn N p O) :
    PrefixCut T P (g.v x).w ↔ PrefixCut T L (g.v x).w := by
  constructor
  · intro ok
    by_cases active : ∃ i, On N i ∧ x i = true
    · obtain ⟨W,H,w,left,free⟩ := ok
      have bound := t.changed_common ix ex active left (show W <+: (g.v x).w from ⟨H,w.symm⟩)
      exact ⟨_,_,w,List.prefix_of_prefix_length_le left t.source_prefix bound.le,free⟩
    have eq : g.v x = g.v zero := by
      apply g.agree
      intro j hj
      cases bit : x j
      · rfl
      exact (active ⟨j,hj,bit⟩).elim
    rw [eq,g.start,ex]
    exact ⟨_,_,t.target,List.prefix_refl _,free_next T _ t.triangle.2.2.1⟩
  · rintro ⟨W,H,w,left,free⟩
    exact ⟨_,_,w,left.trans t.source_prefix,free⟩

theorem retained_before (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (hj : On N j) (lt : j < i) :
    ∃ W, W <+: L ∧ W <+: (g.v x).w ∧ W.length = (O.s j).stop - cost j i (p j) := by
  have past (d : ℕ) (hd : d ∈ Track.active N x) : i ≤ d := by
    obtain ⟨on,yes⟩ := mem_active.mp hd
    exact Nat.le_of_not_gt (fun e => by rw [first.2.2 _ on e] at yes;contradiction)
  have front := (g.reach x).before_cost hj (fun d hd => lt.trans_le (past _ hd))
  have eq : j+1 ∈ Track.active N x ↔ j+1 = i := by
    constructor
    · intro h
      have := past _ h
      omega
    intro h
    rw [h]
    exact mem_active.mpr ⟨first.1,first.2.1⟩
  have pre := front.keep
  rw [ex,t.target,if_congr eq rfl rfl] at pre
  have top := t.earlier ix ex hj first.1 lt
  rw [List.take_append_of_le_length (by omega)] at pre
  let d := (O.s j).stop - cost j i (p j)
  refine ⟨L.take d,List.take_prefix _ _,?_,by rw [List.length_take,Nat.min_eq_left
    (by unfold d;omega)]⟩
  exact pre.symm ▸ List.take_prefix d (g.v x).w


/-- A possible unresolved tenth power must begin past all protected
old marks. The immediate predecessor may lose up to 21 periods. -/
theorem failure_iff (x : State) (g : Cube T D hn N p O) :
    ¬ PrefixCut T P (g.v x).w ↔
      ∃ i, FirstTurn N x i ∧ ∃ a F G, NewFree T a ∧ MinimalTen T a ∧
        (g.v x).w = F++ten a++G ∧ ¬ ReachesLeft (g.v x).w L F ∧
        (∀ j, On N j → j < i → (O.s j).stop ≤ F.length + cost j i (p j)) := by
  have red := T.toTower.mem_can_isReduced le_rfl (g.valid x).can
  rw [t.reduce ix ex x g]
  constructor
  · intro bad
    have active : ∃ i, On N i ∧ x i = true := by
      by_contra none
      have eq : g.v x = g.v zero := by
        apply g.agree
        intro j hj
        cases bit : x j
        · rfl
        exact (none ⟨j,hj,bit⟩).elim
      rw [eq,g.start,ex] at bad
      exact bad ⟨_,_,t.target,List.prefix_refl _,free_next T _ t.triangle.2.2.1⟩
    obtain ⟨i,first⟩ := first_turn active
    have no := mt (prefix_iff_inherited hn red).mpr bad
    unfold Inherited at no
    push Not at no
    obtain ⟨a,ha,ma,F,G,w,miss,_⟩ := no
    refine ⟨i,first,a,F,G,ha,ma,w,miss,?_⟩
    intro j hj lt
    obtain ⟨W,l,r,len⟩ := t.retained_before ix ex first g hj lt
    by_contra! short
    exact miss ⟨W,r,l,by omega⟩
  · rintro ⟨_,_,a,F,G,ha,ma,w,miss,_⟩ ok
    obtain ⟨R,_,r,lt⟩ := ((prefix_iff_inherited hn red).mp ok a ha ma F G w).resolve_left miss
    have := r.length_le
    rw [List.length_nil] at this
    omega

end TailChart

theorem tail_free_iff {S : Set (Wd m)} {f : Wd m → Wd m} :
    TailFree T {carrier T S with can := f} P ↔ PrefixCut T P (f P) := by
  constructor
  · rintro ⟨L,V,p,e,h⟩
    exact ⟨L,V,e,p,h⟩
  · rintro ⟨L,V,e,p,h⟩
    exact ⟨L,V,p,e,h⟩

open Descending (Chain live entry)

end Hub
end Burnside253.Paths
