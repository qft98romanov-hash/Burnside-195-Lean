-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextStrict
import Burnside253.ViewShield
import Burnside253.Pin
import Burnside253.NextWindow

/-! Active images in the open interval. An actual active image forces
at least six other readings which are not active images, including
the blocking letters on both sides of each reading. -/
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


open Descending (State)
open Square (Span Bar)

def innerTurns (N : ℕ) (H : Config m) (x : State) (q d : ℕ) :=
  (active N x).filter (fun i => q < (H.s i).start ∧ (H.s i).stop < q+10*d)

theorem mem_innerTurns {x : State} {H : Config m} {q d : ℕ} :
    i ∈ innerTurns N H x q d ↔ InsideTen H N q d i ∧ x i = true := by
  simp only [innerTurns,Finset.mem_filter,mem_active,InsideTen]
  tauto

end Burnside253.Paths.Track
