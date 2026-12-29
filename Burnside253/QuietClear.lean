-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietDefs
import Burnside253.NextShort
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} 
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

def QuietClear (T : TowerFull m n 10 0 (k : ℕ∞)) (lb : 195≤n) : Prop :=
  ∀ X Z : Wd m, X ∈ Decided.fixedWords T → Z ∈ Decided.fixedWords T →
    ∃ L E R U M V, L <+: X ∧ R <:+ Z ∧
      Prepared T (by omega) L E R U M V (Decided.rule227 lb T (X++Z)) ∧
      QuietCenter T (by omega) M ∧ CheapInput T (by omega) X Z (U++M++V)
end Burnside253.Paths.WindowTurn
