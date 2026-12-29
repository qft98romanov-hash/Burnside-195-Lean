-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushPair
import Burnside253.CushClear
import Burnside253.CushSpare
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}


structure UnitSlice (T : TowerFull m n 10 0 (k : ℕ∞)) (Y : Config m) (v : ℕ → ℕ) (K l r : ℕ)
    (C : Chain) (t u : ℕ) : Prop extends CushBand T Y v K l r C t u 1 where
  range : ∀ j, t ≤ j ∧ j ≤ u → On K j ∧ True
  move : ∀ j, t ≤ j → j+1 ≤ u → True ∧ (Y.s (j+1)).width=(Y.s j).width ∧ v (j+1)=v j

end Burnside253.Paths.Track
