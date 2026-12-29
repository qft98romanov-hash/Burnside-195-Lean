-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewerCost
import Burnside253.NextOneEdgePath
import Burnside253.NextOneLargePeak
import Burnside253.SingleGate

/-! For one phase a matched source visible through 32 periods is
sufficient to stop the periodic run after three steps and to give the
strict margin bound when that limit is attained. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N K u a b c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L U F X : Wd m}

/-- The comparison chart is only required to pass the zero test.
The fit is used on the shared prefix alone. -/
theorem Records.cover_edge_chart32 [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
    {f : Cube T (withRoots T) one M q O'} (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 195 ≤ n)
    (hf : Records f B) (iy : Index (nextRoots T one) M q O') [Forward iy L.length]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (zero : Incoming.ZeroTest B n) (fit : Fits (nextRoots T one).set (n+44) L)
    (left : L <+: O'.w) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length ≤ (Y.s a).start)
    (per : Incoming.Repeated C a b 1) (enough : a+4 ≤ b)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c) (late : a+3 ≤ c) (equal : p (u-1) = p u)
    (room : (O.s u).start+32*p u ≤ L.length) :
    c = a+3 ∧ On K (a-1) ∧ ¬Descending.silent C (a-1) true ∧
      Incoming.atSite C a true ≠ Incoming.atSite C (a+1) true ∧ Incoming.MeanPeak C n a := by
  have cu := last.2.1
  have width : Square.Rich (nextRoots T one) (g.v (Incoming.solve A n)).w (p u)
      ((g.v (Incoming.solve A n)).s u) := by
    rw [last.span (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,ct.word]
    exact il.rich cu
  have st : F.length ≤ ((g.v (Incoming.solve A n)).s u).start := by
    rw [last.2.2]
    exact after.trans ((il.le_start onA cu).mp (by omega))
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := covered_left_fixed h ix (by omega)
    (comparison.membership.mpr zero) left pre
    (by rw [ct.word];exact miss : ¬ ReachesLeft (g.v (Incoming.solve A n)).w L F)
    last.1 (by omega) width st
  have someHit : ∃ j, MatchSites N K (g.v (Incoming.solve A n)) Y i j := by
    rcases wide with rfl|wide
    · exact ⟨_,last⟩
    exact ct.hit_rich il first.1 wide
  obtain ⟨s,hit⟩ := someHit
  have bar := l.pin_start.bar a onA
  rw [← ct.word] at bar
  have sa := (il.le_start hit.2.1 onA).mpr
    (hit.2.2.symm.le.trans (before bar (by have := il.width_lower onA;omega) after))
  obtain ⟨Z,ex⟩ := pre
  obtain ⟨Q,ey⟩ := left
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < u) :=
    h.viewer32 hf ix iy ex.symm ey.symm tg tf (by omega) zero first last.1 equal room lo hi
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ u) :
      ∃ t, MatchSites N K (g.v (Incoming.solve A n)) Y j t := by
    rcases hi.eq_or_lt with eq|lt
    · subst j;exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,lt.le.trans last.1.2⟩ (prop j lo lt).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have pair := ct.paired h hl
  have eq := Incoming.PrefixMatch.range_closed pair ct.order full sound
    le_rfl hit last le_rfl (by omega)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.1.ne'
  have nz : 0 < z := by have := first.1.1; omega
  have pref := h.viewer_prefix hf ix iy ex.symm ey.symm tg tf last.1 (by omega) nz (by omega)
  have key : Incoming.PrefixMatch.EndTest A B n z := by
    rcases h.viewer_tables32 hf ix iy ex.symm ey.symm tg tf last.1 nz equal room with good|trim
    · exact good.end_test
    · exact fun _ _ => trim.continues_at
  have align := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(a-s) ≤ z+1 by omega)
  rw [Nat.add_sub_of_le sa] at align
  have cut (d : ℕ) (le : d ≤ b) : Incoming.Repeated C a d 1 :=
    ⟨per.start,per.pos,fun _ l q => per.per _ l (q.trans le),fun _ l q => per.eq _ l (q.trans_le le)⟩
  have limit := pref.block_limit_tight key zero (h.head first) first.1.1 pair ct.order
    full sound h.force_valid (ct.paidBlock h hl) (Nat.le_add_right _ _) align last le_rfl
    (r:=1) (cut _ (by omega))
  obtain rfl : c = a+3 := by omega
  have edge := pref.edge_four key zero (h.head first) first.1.1 pair ct.order full sound
    h.force_valid (ct.paidBlock h hl) hit sa last (cut _ (by omega))
  obtain ⟨sa',prev,loud,ne⟩ := edge
  refine ⟨rfl,hl.isOn.mp prev,loud,ne,?_⟩
  have before := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(a-1-s) ≤ z+1 by omega)
  have after' := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(a+1-s) ≤ z+1 by omega)
  rw [Nat.add_sub_of_le (by omega : s ≤ a-1),show i+(a-1-s)=i+(a-s)-1 by omega] at before
  rw [Nat.add_sub_of_le (by omega : s ≤ a+1),show i+(a+1-s)=i+(a-s)+1 by omega] at after'
  have small : i+(a-s) < z := by omega
  exact pair.meanPeak align before after'
    (pref.seen_mean h.force_valid hf.force_valid zero (by have := first.1.1;omega) small
      (pref.seen_all zero first.1.1 (h.head first) (Nat.le_add_right ..) small))


end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {f : Cube T (withRoots T) one K v' Y'}
    {F G W X L : Wd m}
local notation "cv" => T.toTower.cls k

theorem Records.cover_margin32 [Burnside253.Paths.Hub.Stable T] {d : ℕ} (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 195 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ReachesLeft Y.w L F) (eq : Y.w = F++ten W++G)
    (ss : StrictShift Y v K F.length W.length t u 1)
    (prior : On K (t-1) → ¬Descending.silent C (t-1) true → (Y.s (t-1)).start ≤ F.length) (enough : t+4 ≤ u)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i d) (late : t+3 ≤ d) (equal : p (i-1) = p i)
    (room : (O.s i).start+32*p i ≤ L.length) :
    d = t+3 ∧ (Y.s t).start-F.length < (W.length-(Y.s t).width)+marginSize (Y.s t).width W.length (v t) := by
  have all := ss.block eq hl tl
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  obtain ⟨same,prev,loud,ne,peak⟩ := h.cover_edge_chart32 ix tg ct il hl lb hf iy tf zero fit left pre miss
    ss.first.1 ss.first.2.1.le all enough last late equal room
  exact ⟨same,ss.edge_margin_size il hl tl (by omega) eq (by omega) prev (prior prev loud) loud ne peak⟩

end Burnside253.Paths.Track
