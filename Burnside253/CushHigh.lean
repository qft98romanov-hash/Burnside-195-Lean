-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushFirst
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N K u a c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L U F X : Wd m}

/-- The comparison chart is only required to pass the zero test.
The fit is used on the shared prefix alone. -/
theorem Records.cush_high_chart [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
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
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) :
    ∀ j, a < j → j < c → Incoming.StrongPeak C n j ∧ ¬ Descending.silent C j true := by
  intro j lower upper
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
    h.viewer hf ix iy ex.symm ey.symm tg tf (by omega) zero first last.1 room lo hi
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ u) :
      ∃ t, MatchSites N K (g.v (Incoming.solve A n)) Y j t := by
    rcases hi.eq_or_lt with eq|lt
    · subst j;exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,lt.le.trans last.1.2⟩ (prop j lo lt).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have pair := ct.paired h hl
  have eq := Incoming.PrefixMatch.range_closed pair ct.order full sound
    le_rfl hit last le_rfl (by omega)
  let t := i+(j-s)
  have start : i < t := by unfold t;omega
  have stop : t < u := by unfold t;omega
  have matchAt (d : ℕ) (p : s ≤ d) (q : d ≤ c) :
      MatchSites N K (g.v (Incoming.solve A n)) Y (i+(d-s)) d := by
    have z := Incoming.PrefixMatch.follow_closed pair ct.order full sound
      le_rfl hit (show i+(d-s) ≤ u by omega)
    rw [Nat.add_sub_of_le p] at z
    exact z

  have mid : MatchSites N K (g.v (Incoming.solve A n)) Y t j :=
    matchAt j (by omega) upper.le
  have nxt : MatchSites N K (g.v (Incoming.solve A n)) Y (t+1) (j+1) := by
    rw [show t+1 = i+(j+1-s) by unfold t;omega]
    exact matchAt _ (by omega) upper
  have prev : MatchSites N K (g.v (Incoming.solve A n)) Y (t-1) (j-1) := by
    rw [show t-1 = i+(j-1-s) by unfold t;omega]
    exact matchAt _ (by omega) (by omega)
  refine ⟨⟨pair.meanPeak mid prev nxt ?_,?_⟩,(ct.sound h hl mid nxt (sound t start.le stop)).2⟩
  · exact h.viewer_mean hf ix iy ex.symm ey.symm tg tf zero first last.1 room start.le stop
  have pa := pair.period _ _ mid
  rw [(Incoming.relabel_mirror A (Incoming.solve A n)).periods] at pa
  have table (b d : Bool) : (entry C j).F b false d =
      (entry A t).F (Descending.swap (Incoming.solve A n (t-1)) b)
        (Incoming.solve A n t) (Descending.swap (Incoming.solve A n (t+1)) d) := by
    rw [←pair.table mid b false d (fun f => (f prev).elim) (fun f => (f nxt).elim),
      Incoming.relabel_entry (pair.places _ _ mid).1]
    change (entry A t).F _ (Descending.swap _ false) _ = _
    have eq (z : Bool) : Descending.swap z false = z := by cases z <;> rfl
    rw [eq]
  constructor
  · intro weak
    obtain ⟨r,big⟩ := h.viewer_mean hf ix iy ex.symm ey.symm tg tf zero first last.1 room start.le stop
    have all (b d : Bool) := weak (Descending.swap (Incoming.solve A n (t-1)) b)
      (Descending.swap (Incoming.solve A n (t+1)) d)
    have ep : ((entry A t).p:ℤ) = ((entry C j).p:ℤ) := by exact_mod_cast (show (entry A t).p = (entry C j).p from pa)
    have x := all false r
    have y := all true r
    rw [←pa,table,Descending.swap_swap,Descending.swap_swap] at x y
    have := mul_le_mul_of_nonneg_right (show 144 ≤ (n:ℤ)-44 by omega) (Int.natCast_nonneg (entry A t).p)
    omega
  intro b d small low
  rw [←pa,table] at small
  apply (h.viewer_width hf ix iy ex.symm ey.symm tg tf zero first last.1 room lb start.le stop).2.2 _ _ (.inl small)
  intro e f
  have z := low (Descending.swap (Incoming.solve A n (t-1)) e)
    (Descending.swap (Incoming.solve A n (t+1)) f)
  rw [←ct.paidBlock h hl mid prev nxt,(Incoming.relabel_mirror A (Incoming.solve A n)).pay_words (pair.places _ _ mid).1,
    (Incoming.relabel_mirror A (Incoming.solve A n)).pay_words (pair.places _ _ mid).1] at z
  have sf (x : Bool) : Descending.swap x false = x := by cases x <;> rfl
  have st (x : Bool) : Descending.swap x true = !x := by cases x <;> rfl
  let s := Incoming.solve A (n:ℤ)
  change (Incoming.paySite A t true).F (Descending.swap (s (t-1)) (Descending.swap (s (t-1)) e))
    (Descending.swap (s t) false) (Descending.swap (s (t+1)) (Descending.swap (s (t+1)) f)) <
    (Incoming.paySite A t true).F (Descending.swap (s (t-1)) (Descending.swap (s (t-1)) e))
    (Descending.swap (s t) true) (Descending.swap (s (t+1)) (Descending.swap (s (t+1)) f)) at z
  simpa only [Descending.swap_swap,sf,st] using z

theorem Records.cush_high [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 195 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) :
    ∀ j, a < j → j < c → Incoming.StrongPeak C n j ∧ ¬ Descending.silent C j true := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.cush_high_chart ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after last room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The row bound is stated in its own indexing, while the matched site is given in the original list. -/
theorem Records.cush_high_right [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 195 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : O.w.length - (O.s u).stop + 42*p u ≤ L.length) :
    ∀ j, a < j → j < K+1-c → Incoming.StrongPeak C' n j ∧ ¬ Descending.silent C' j true := by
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
  exact hf.cush_high iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) edge
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)



end Burnside253.Paths.Track
