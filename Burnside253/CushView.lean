-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushTight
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


theorem viewer_padded [Stable T] [Forward ix L.length] [Forward iy L.length] (lb : 195 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T hn) K v Y) (hl : Records l C)
    (start : i ≤ t) (hit : MatchSites N K (g.v (Incoming.solve A n)) Y t a)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y b c) (stop : b ≤ u)
    (per : Incoming.Repeated C (a-1) (a+3*r) r) : c < a+3*r := by

  have hr := per.pos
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
  exact pref.limit_padded key fixed (h.head first) first.1.1 (ct.paired h hl)
    ct.order full sound h.force_valid (ct.paidBlock h hl) start hit last le_rfl per

end Records
end Burnside253.Paths.Track
