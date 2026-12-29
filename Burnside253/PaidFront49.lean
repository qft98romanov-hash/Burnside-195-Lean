-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GlueCommon
import Burnside253.GlueBarrier
import Burnside253.GlueFlat
import Burnside253.CornerBars

/-! Comparing the full list of a changed prefix with its extension. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain entry site orientedTag)
open Incoming (paySite pay_as proposed)
open Cube (patch)
variable {m n k N M u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

theorem Records.paid_column_of_tags (h : Records g A) (hf : Records f B)
    (pref : Incoming.PrefixMatch A B u)
    (cols : ∀ l s, g.w (patch u l s false) u = f.w (patch u l s false) u)
    (tags : ∀ l s, g.mark (patch u l s false) u 87 ↔ f.mark (patch u l s false) u 87)
    (l s : Bool) :
    (paySite A u true).F l s false = (paySite B u true).F l s false := by
  have tag (b : Bool) : (entry A u).tag l b false = (entry B u).tag l b false :=
    Bool.eq_iff_iff.mpr ((h.tags _ pref.lastA _ _ _).trans
      ((tags _ _).trans (hf.tags _ pref.lastB _ _ _).symm))
  rw [pay_as (h.eligible h.force_valid pref.lastA),pay_as (hf.eligible hf.force_valid pref.lastB)]
  simp only [proposed,site,orientedTag,↓reduceIte,tag,h.reading _ pref.lastA,
    hf.reading _ pref.lastB,h.boost _ pref.lastA,hf.boost _ pref.lastB,cols,pref.period (i:=u) le_rfl]

end Burnside253.Paths.Track

