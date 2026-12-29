-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairedCover

/-! A comparison which does not require visibility of the turned
sites. The extra bound is needed only at adjacent unmatched sites. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

def Missing (N M : ℕ) (U Y : Config m) (j : ℕ) : Prop :=
  On M j ∧ ∀ i, ¬MatchSites N M U Y i j

end Burnside253.Paths.Track
