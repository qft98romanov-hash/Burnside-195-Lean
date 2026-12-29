-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceSoftPair
import Burnside253.GlueBarrier

/-! Two initial separators give independence of both rows of the
left-hand site from its right neighbour, even when the latter is absent. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Cube (patch)
variable {m n k N i z f c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {D : RankData m}
    {P Q a F G W : Wd m}

theorem LeftFace.return_flat (h : LeftFace T one O Y z f c π d)
    (eq : Y.w = F++ten W++G) (mark : CyclicMark T one W a P Q i)
    (g : Cube T D one N p O) (ix : Index (nextRoots T one) N p O) [Directed ix] (on : On N z)
    (stream : Stream32 T one W) (hw : Primitive W)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (num : 4 ≤ (mark.sheet F.length).whole c d) :
    ∀ l s, g.w (patch z l s false) z = g.w (patch z l s true) z := by
  obtain ⟨L,b,M,R,e,root,_,left,right⟩ := h.soft_pair eq mark (by omega)
  exact g.barrier_flat on e root root (h.old.trans (by omega))
    (fun after => right.trans (h.soft_two_inner eq mark ix on stream hw lo hi num after))

end Burnside253.Paths.Track
