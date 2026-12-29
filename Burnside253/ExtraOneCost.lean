-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraSixTrim
import Burnside253.PriceSecond

/-! A one-mark period causes a clock tick. The following request then
stops in both words, even when the right neighbours have different periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
open Cube (patch)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D : RankData m} {X Y : Config m}
    {p q : ℕ → ℕ} {A B : Chain} {g : Cube T D hn N p X} {f : Cube T D hn M q Y}

theorem Records.fineRow (h : Records g A) (hi : live A i)
    (eq : (entry A i).p = (entry A (i-1)).p) : Incoming.FineRow A i := by
  intro z
  have ed := (h.edit hi false z false).edit g.rules.selected
  have pos := (h.force_valid.toGood.table _ hi true).pos
  have cap : OverlapCap (nextRoots T hn).family (entry A i).p
      (entry A (i-1)).p (entry A i).p := by
    intro x y s u hx hy px py ne mt
    have := (Geometry.overlap hx hy ne mt).2.2 (by omega)
    omega
  have cost := (Edit.exact_cost pos cap ed).2
  change (entry A i).F true false z <
    (entry A i).F false false z + 10*(entry A i).p + (entry A i).p at cost
  omega

theorem Records.short_one (h : Records g A) (hf : Records f B)
    (hi : On N i) (ht : On N (i+1)) (hu : On N (i+2))
    (lb : 195 ≤ n) (a : p i = p (i+1)) (b : p (i+2) = p (i+1))
    (small : Incoming.NarrowCol A (i+2)) (small' : Incoming.NarrowCol B (i+2))
    (pref : PrefixMatch A B (i+2)) :
    EqualHead A B n i i := by
  have mid := h.isOn.mpr ht
  have last := h.isOn.mpr hu
  have left : (entry A i).p = (entry A (i+1)).p := by
    rw [h.period _ (h.isOn.mpr hi),h.period _ mid,a]
  have right : (entry A (i+2)).p = (entry A (i+1)).p := by
    rw [h.period _ last,h.period _ mid,b]
  have next : (entry B (i+2)).p = (entry B (i+1)).p := by
    rw [←pref.period le_rfl,←pref.period (i:=i+1) (by omega),right]
  apply pref.head hi.1 (by omega)
  apply h.force_valid.two_equal hf.force_valid (by omega) mid
    (pref.liveB (by omega) (by omega)) last pref.lastB (pref.cell (by omega) true) left right next
  · exact small
  · exact small'
  · exact h.fineRow last right
  · exact hf.fineRow pref.lastB next

end Burnside253.Paths.Track
