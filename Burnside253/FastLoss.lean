import Burnside253.GlueFlat
import Burnside253.HubRecognition
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastBase

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

theorem Records.full_loss (h : Records g A) (fixed : Incoming.ZeroTest A n)
    (hi : On N i)
    :
    (O.s i).width ≤ ((g.v (Function.update zero i true)).s i).width + 24*p i := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  have pos : 0 < (entry A i).p := (v.table _ li true).pos
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [Incoming.zero_iff.mpr fixed] at use
  have lo := (v.pay_rectangle li (act false) (act true) best).2.1 true
  have row := (v.pay_rectangle li (act false) (act true) best).1
  rw [Incoming.zero_iff.mpr fixed] at row
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have width : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  rw [Incoming.zero_iff.mpr fixed] at lo
  have no := Incoming.pay_band A i true false false false
  have yes := Incoming.pay_band A i true false true false
  have per : (Incoming.paySite A i true).p = p i := h.period _ li
  simp only [per,zero] at lo row
  simp only [site,↓reduceIte,Bool.not_false,Bool.not_true,h.period _ li] at no yes
  omega

end Burnside253.Paths.Track

