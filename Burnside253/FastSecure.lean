-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastLongCredit

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
variable {m n k : ℕ}

def Locked (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (L : Wd m) (p d : ℕ) : Prop :=
  ∃ X I J Y, L <+: X ∧ X ∈ Decided.fixedWords T ∧ Square.Bar (nextRoots T hn) X p I ∧
    Square.Side T (withRoots T) p X Y I J ∧ I.start+d ≤ L.length ∧ L.length ≤ I.stop ∧
    L.length-I.start ≤ J.width+13*p ∧
    (L.length-I.start ≤ J.width+p ∨ PriorSmall (nextRoots T hn) X p I.start)

def Protected (T : TowerFull m n 10 0 (k : ℕ∞)) (L : Wd m) : Prop :=
  ∀ {hn : 1 ≤ n} {a x Z P b Y : Wd m},
    Selection.Root T k a → FracPower a x → L = P++Z++x →
    Fits (nextRoots T hn).set 20 Z → Selection.Root T k b → b.length < a.length →
    Y <:+ P → FracPower b Y → 93*b.length ≤ Y.length → Locked T hn P b.length Y.length

end Burnside253.Paths.WindowTurn
