-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Pin
import Burnside253.PairedEdges

/-! Suppression of every newly appearing site in the second chain. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Descending (Chain)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {O Y : Config m} {p q : ℕ → ℕ}
    (g : Cube T D hn N p O) (f : Cube T D hn M q Y)

theorem pin_records {S : Chain}
    (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q Y) (hi : On N i)
    (word : (g.v (patch i false true false)).w = Y.w)
    (hf : Records f S) (valid : Incoming.Valid S n) (lb : 211 ≤ n) :
    Incoming.Pinned S n (fun j a => On N a ∧ On M j ∧
      ((g.v (patch i false true false)).s a).start = (Y.s j).start) := by
  apply Incoming.pin_of_small valid (by omega)
  intro j live miss
  have hj := hf.isOn.mp live
  obtain ⟨z,off,small⟩ := g.pin f ix iy hi word hj (fun a ha st => miss a ⟨ha,hj,st⟩)
  refine ⟨z,off,?_⟩
  rw [Incoming.readAt,hf.reading _ live,← f.reduce hj,hf.period _ live]
  exact_mod_cast small

end Burnside253.Paths.Track.Cube
