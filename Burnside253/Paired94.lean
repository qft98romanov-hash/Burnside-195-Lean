-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairedGap
import Burnside253.CornerSquare

/-! A regular cube also satisfies the refined corner estimates.
The same ordered trajectories therefore have a strict 94-period bound. -/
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

theorem Valid.empty227 (v : Valid T hn N p ∅ O) : Valid227 T hn N p ∅ O := by
  exact ⟨v.toOrdered,v.can,v.reserve,Future.toEdge v.future⟩

theorem Reach.refined {s : Finset ℕ} (u : Reach T D hn N p O s Y)
    (sel : D.Rel = Selection.nextRel T k) : Reach227 T D hn N p O s Y := by
  induction u with
  | base v => exact .base v.empty227
  | turn past hi fresh v step ih =>
    obtain ⟨Z,vz,e⟩ := (rules227 sel).advance ih.valid hi fresh
    obtain rfl := step.unique e sel v.toOrdered vz.toOrdered
    exact .turn ih hi fresh vz step

end Burnside253.Paths.Track
