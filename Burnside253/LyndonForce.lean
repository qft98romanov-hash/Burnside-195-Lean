-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraSpread
import Burnside253.PairedTurn
import Burnside253.PriceForce

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry Pinned)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}


theorem Records.spread (h : Records g A) (hi : live A i) (lb : 195 ≤ n) {b l₀ r₀ : Bool}
    (small : (entry A i).F l₀ b r₀ ≤ 47*(entry A i).p) (l r : Bool) :
    (Incoming.paySite A i true).F l b r < (Incoming.paySite A i true).F l (!b) r :=
  h.paid_low h.force_valid hi lb (h.no_tag hi small l r)

theorem Records.force_unmarked (h : Records g A) (on : On N i)
    (lb : 195 ≤ n) (miss : ¬g.mark x i 47) :
    Incoming.solve A n i = x i ∧ ∀ d j z, Incoming.request n (Incoming.walk A i d) j z = (z == x i) := by
  have li := h.isOn.mpr on
  apply h.force_valid.forced92 li (by omega) (l:=x (i-1)) (b:=x (i+1)) _
    (fun a r => h.paid_low h.force_valid li lb (h.untagged on miss a r))
  have low : g.w x i < 48*p i := by
    by_contra! big
    exact miss (Marked.of_long ((g.valid x).bar _ on) big)
  rw [h.reading _ li,h.period _ li,←g.reduce on x]
  exact_mod_cast low.le

end Burnside253.Paths.Track
