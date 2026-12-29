-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextTightQuery
import Burnside253.NextLeft

/-! The number of matched steps in a periodic region is at most
three times its period in sites. The last match may touch the
boundary where only the zero column has been retained. -/
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}
    (pref : PrefixMatch A B u) (end' : EndTest A B n u)
include pref end'
variable (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u+1 → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u+1 → ¬ silent A j true)
include p ord full sound

include fixed head lo

theorem block_limit_tight (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R)
    (start : i ≤ t) (hit : R t a)
    (last : R b c) (stop : b ≤ u+1) (per : Repeated C a (a+3*r+1) r) :
    c < a+3*r+1 := by
  by_contra! short
  have hr := per.pos
  have eq := range_closed p ord full sound start hit last stop (by omega)
  have align (j : ℕ) (hj : j ≤ 3*r+1) := follow_closed p ord full sound start hit
    (show t+j ≤ u+1 by omega)
  have cells (j : ℕ) (lj : 0 < j) (hj : j < 3*r+1) :
      atSite (relabel A (solve A n)) (t+j) true = atSite C (a+j) true := by
    apply p.block_cell pay (align _ hj.le)
    · rw [show t+j-1 = t+(j-1) by omega,show a+j-1 = a+(j-1) by omega]
      exact align _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact align _ hj
  apply pref.no_repeat_three end' v fixed lo head (solve A n) start hr (by omega)
  · intro j lj hj
    have l := cells (j-t) (by omega) (by omega)
    have z := cells (j+r-t) (by omega) (by omega)
    rw [Nat.add_sub_of_le lj.le] at l
    rw [Nat.add_sub_of_le (show t ≤ j+r by omega),
      show a+(j+r-t) = a+(j-t)+r by omega] at z
    exact z.trans ((per.cell (by omega) (by omega)).trans l.symm)

end Burnside253.Incoming.PrefixMatch

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M K u j i r t a b c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ}
    {A B C : Chain} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn M q O'} {l : Cube T (withRoots T) hn K v Y}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf


theorem viewer_limit_tight [Stable T] [Forward ix L.length] [Forward iy L.length] (lb : 195 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T hn) K v Y) (hl : Records l C)
    (start : i ≤ t) (hit : MatchSites N K (g.v (Incoming.solve A n)) Y t a)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y b c) (stop : b ≤ u)
    (per : Incoming.Repeated C a (a+3*r+1) r) : c < a+3*r+1 := by

  by_cases low : a < c
  swap
  · omega
  have lt := (ct.order _ _ _ _ hit last).mpr low
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.1.ne'
  have nz : 0 < z := by have := first.1.1;omega
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < z+1) :=
    h.viewer hf ix iy ex ey tg tf lb fixed first hu room lo (hi.trans_le stop)
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ z+1) :
      ∃ d, MatchSites N K (g.v (Incoming.solve A n)) Y j d := by
    rcases hi.eq_or_lt with rfl|lj
    · exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,hi.trans last.1.2⟩ (prop j lo lj).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have row : Incoming.PrefixMatch A B (z+1) ∨ Trimmed A B z := by
    rcases stop.eq_or_lt with rfl|early
    · exact h.viewer_tables hf ix iy ex ey tg tf hu nz room
    · exact .inl (h.viewer_prefix hf ix iy ex ey tg tf hu (by omega) (Nat.succ_pos _) early)
  have pref := h.viewer_prefix hf ix iy ex ey tg tf hu (by omega) nz (by omega)
  have key : Incoming.PrefixMatch.EndTest A B n z := by
    rcases row with good|trim
    · exact good.end_test
    · exact fun _ _ => trim.continues_at
  exact pref.block_limit_tight key fixed (h.head first) first.1.1 (ct.paired h hl)
    ct.order full sound h.force_valid (ct.paidBlock h hl) start hit last le_rfl per

end Records
end Burnside253.Paths.Track
