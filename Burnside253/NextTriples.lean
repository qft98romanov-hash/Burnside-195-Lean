import Burnside253.Carried
import Burnside253.CoreTriple
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextCost

/-! A triple of output places requires a seam contact, provided
the only possible matched sources there are seam contacts. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T one) N p O)
    {x : Descending.State}
    (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (word : O.w = U++M++V)
include h ix ct il cost fitL fitR word

theorem triple [Stable T] (core : Essential (nextRoots T one) Y.w (v b) (Y.s b)) (oa : On K a) (ob : On K b) (oc : On K c)
    (ab : a < b) (bc : b < c)
    (meet : ∀ i j, MatchSites N K (g.v x) Y i j → a ≤ j → j ≤ c → Meets U M (O.s i)) :
    ∃ j, On N j ∧ Meets U M (O.s j) ∧ (Y.s a).start ≤ ((g.v x).s j).start ∧
      ((g.v x).s j).start ≤ (Y.s c).start := by
  by_contra! no
  have avoid (i) (hi : On N i) (lo : (Y.s a).start ≤ ((g.v x).s i).start)
      (up : ((g.v x).s i).start ≤ (Y.s c).start) :
      ¬ Meets U M (O.s i) := fun m => (no i hi m lo).not_ge up
  have short (i) (hi : On N i) (lo : (Y.s a).start ≤ ((g.v x).s i).start)
      (up : ((g.v x).s i).start ≤ (Y.s c).start) : ¬g.Mandatory x i := by
    rintro ⟨wide,ess⟩
    unfold Cube.mark at wide
    rw [ct.word] at wide ess
    obtain ⟨j,hj,eq,_⟩ := il.essential (rich_iff_mark.mpr wide) ess
    have v : MatchSites N K (g.v x) Y i j := ⟨hi,hj,congrArg Square.Span.start eq.symm⟩
    exact avoid _ hi lo up (meet _ _ v ((il.le_start oa v.2.1).mpr (lo.trans_eq v.2.2))
      ((il.le_start v.2.1 oc).mpr (v.2.2.symm.le.trans up)))
  have d := (il.strict oa ob ab).1
  have e := (il.strict ob oc bc).1
  have miss (i) (hi : On N i) : ((g.v x).s i).start ≠ (Y.s b).start := by
    intro eq
    exact avoid _ hi (by omega) (by omega) (meet i b ⟨hi,ob,eq⟩ ab.le bc.le)
  obtain ⟨i,on,bit,lo,hi,eq⟩ := ct.protected_triple il Stable.mix ix core oa ob oc ab bc ⟨ob, fun i h => miss i h.1 h.2.2⟩
  exact avoid _ on lo hi (cost.protected_high on bit eq (short _ on lo hi))

end Records
end Burnside253.Paths.Track
