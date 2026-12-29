-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeftChart
import Burnside253.NextLeft
import Burnside253.DonorLowViewer

/-! In a single phase previous and current marks have the same period.
Their overlap is strictly shorter than one period. Consequently a
visible length of 32 periods suffices for two intervening separators,
including the 11-period allowance on the unknown right-hand side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M u j i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' : Config m} {p q : ℕ → ℕ}

variable {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf

theorem viewer_width32 [Forward ix L.length] [Forward iy L.length] (lb : 195 ≤ n) (fixed : Incoming.ZeroTest B n) (first : FirstTurn N (Incoming.solve A n) i)
    (hu : On N u) (equal : p (u-1) = p u)
    (room : (O.s u).start+32*p u ≤ L.length) (lo : i ≤ j) (hi : j < u) :
    Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
      ∀ a b, ((entry A j).F a (Incoming.solve A n j) b ≤ 48*((entry A j).p:ℤ) ∨
          ∀ l r, (entry A j).F l (Incoming.solve A n j) r ≤ 72*((entry A j).p:ℤ)) →
        (∀ y z, (Incoming.paySite A j true).F y (Incoming.solve A n j) z <
          (Incoming.paySite A j true).F y (!Incoming.solve A n j) z) → False := by
  have pos := first.1.1.trans_le lo
  have common {z : ℕ} (prefixEq : Incoming.PrefixMatch A B z) (hz : j < z) :
      Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
        ∀ a b, ((entry A j).F a (Incoming.solve A n j) b ≤ 48*((entry A j).p:ℤ) ∨
          ∀ l r, (entry A j).F l (Incoming.solve A n j) r ≤ 72*((entry A j).p:ℤ)) →
        (∀ y z, (Incoming.paySite A j true).F y (Incoming.solve A n j) z <
          (Incoming.paySite A j true).F y (!Incoming.solve A n j) z) → False := by
    have seen := prefixEq.seen_all fixed first.1.1 (h.head first) lo hz
    refine ⟨seen,h.sound_through tg hf.force_valid fixed prefixEq first lo hz,
      ?_⟩
    intro a b small low
    rcases small with tiny|row
    · exact prefixEq.seen_bound h.force_valid hf.force_valid fixed (by omega) pos hz seen a b tiny low
    exact prefixEq.seen72 h.force_valid hf.force_valid fixed (by omega) pos hz seen row
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.1.ne'
  rcases h.viewer_tables32 hf ix iy ex ey tg tf hu (by omega) equal room with pref|trim
  · exact common pref hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · have seen := trim.seen h.linear hf.linear fixed first.1.1 (h.head first) lo
    exact ⟨seen,trim.sound h.force_valid hf.force_valid fixed (h.isOn.mpr hu) first.1.1
        first.2.1 lo, trim.wide h.force_valid hf.force_valid fixed (by omega) seen⟩
  exact common trim.pref lt

theorem viewer32 [Forward ix L.length] [Forward iy L.length] (lb : 195 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (equal : p (u-1) = p u) (room : (O.s u).start+32*p u ≤ L.length) (lo : i ≤ j) (hi : j < u) :
    Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
      g.Shown (Incoming.solve A n) j := by
  obtain ⟨seen,sound,width⟩ := h.viewer_width32 hf ix iy ex ey tg tf lb fixed first hu equal room lo hi
  exact ⟨seen,sound,h.rich_of_bound ⟨first.1.1.trans_le lo,hi.le.trans hu.2⟩ lb width⟩

end Records
end Burnside253.Paths.Track
