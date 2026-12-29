-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushPad
import Burnside253.DonorLowMargin
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N K u a c r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L U F X : Wd m}

/-- The comparison chart is only required to pass the zero test.
The fit is used on the shared prefix alone. -/
theorem Records.pair_unit_chart_tight [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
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
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (equal : p (u-1) = p u) (room : (O.s u).start+32*p u ≤ L.length) : c < a+3*r := by
  by_contra! high
  have hr := per.pos
  have cu := last.2.1
  have width : Square.Rich (nextRoots T one) (g.v (Incoming.solve A n)).w (p u)
      ((g.v (Incoming.solve A n)).s u) := by
    rw [last.span (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,ct.word]
    exact il.rich cu
  have st : F.length ≤ ((g.v (Incoming.solve A n)).s u).start := by
    rw [last.2.2]
    have cross := il.gap31 onA (show On K (a+1) from ⟨by have := onA.1;omega, by have := cu.2;omega⟩) cu (by omega) (by omega)
    omega
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := cushed_left_fixed h ix (by omega)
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
  exact high.not_gt (pref.limit_padded key zero (h.head first) first.1.1 pair ct.order full sound
    h.force_valid (ct.paidBlock h hl) (Nat.le_add_right _ _) align last le_rfl per)
theorem Records.pair_unit_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 195 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (equal : p (u-1) = p u) (room : (O.s u).start+32*p u ≤ L.length) : c < a+3*r := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.pair_unit_chart_tight ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after per last equal room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The hypothesis on its repeated entries is stated in its
own indexing, while the matched site is given in the original list. -/
theorem Records.pair_unit_right_tight [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 195 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
    (per : Incoming.Repeated C' (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (nxt : On N (u+1)) (equal : p (u+1) = p u)
    (room : O.w.length - (O.s u).stop + 32*p u ≤ L.length) : K+1-c < a+3*r := by
  have rev := final.word
  obtain ⟨q,Q,B,f,base,iz,hf,tf⟩ := g.reversed_chart ix (by omega)
  have old := base.word
  haveI : Forward iz (invRev L).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iz
  have out := h.reflect_output hf base tg tf
  have contact : Contact f l' (Incoming.solve B n) :=
    ⟨by rw [out.word,ct.word,rev]⟩
  have edge : MatchSites N K (f.v (Incoming.solve B n)) Y' (N+1-u) (K+1-c) := by
    refine ⟨last.1.reverse,last.2.1.reverse,?_⟩
    rw [out.start last.1,final.start last.2.1,last.span (g.valid _).toOrdered l.pin_start ct.word,
      ct.word]
  have absent : ¬ReachesLeft Y'.w (invRev L) (invRev F) := by
    rw [rev]
    rintro ⟨W,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact miss ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  exact hf.pair_unit_tight iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) per edge
    (by rw [show N+1-u-1=N+1-(u+1) by omega,base.period _ nxt,base.period _ last.1,equal])
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)


end Burnside253.Paths.Track
