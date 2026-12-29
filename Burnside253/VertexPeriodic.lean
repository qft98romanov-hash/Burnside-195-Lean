-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexFive
import Burnside253.TagLink

/-! Periodic records with both geometric tags and priority comparisons. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72c LocalGeometry
open FreeGroup (invRev)
open Descending (Chain entry)
open Cube (patch)
variable {m n k N i j j' r q K u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {L a U : Wd m}
    {A : Chain} {S : Set (Wd m)} {g : Cube T D hn N p O}

/-- Entry equality is equivalent to these five comparisons and equality
of the tie functions whenever the sites correspond in the periodic list. -/
theorem LongList.five_iff (h : LongList N O p i r L a q K u)
    (rec : Records g A) (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j ≤ i+u*r) :
    entry A j = entry A (j+r) ↔
      FiveAt g j (j+r) ∧ (entry A j).tie = (entry A (j+r)).tie := by
  have top : (u+1)*r = u*r+r := Nat.succ_mul u r
  have left := h.valid lo.le (by omega)
  have right := h.valid (j:=j+r) (by omega) (by omega)
  constructor
  · intro same
    have all (l b d : Bool) : g.w (patch j l b d) j = g.w (patch (j+r) l b d) (j+r) := by
      have eq : (entry A j).F l b d = (entry A (j+r)).F l b d := by rw [same]
      rw [rec.reading _ (rec.isOn.mpr left),rec.reading _ (rec.isOn.mpr right)] at eq
      exact_mod_cast eq
    exact ⟨⟨all _ _ _,fun _ => all _ _ _,fun _ => all _ _ _⟩,by rw [same]⟩
  · rintro ⟨five,tie⟩
    have width := five.full left right (h.widths j lo.le hi)
    have tags := rec.tags_equal rec left right (h.data (T:=T) e lo.le hi).1
      (h.left_coords g e lo hi) width
    exact h.same_entry rec lo.le hi (fun l b d _ => width l b d) tags tie

end Burnside253.Paths.Track
