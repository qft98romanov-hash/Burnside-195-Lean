-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastWidth
import Burnside253.Lower234Bridge
import Burnside253.LowerRecover
import Burnside253.Thin251Deep

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

def RecoveredZero (T : TowerFull m n 10 0 (k : ℕ∞)) (A L : Wd m) (i p c : ℕ) : Prop :=
  ∃ F H R B M C J a, A=F++H++R ∧ F.length ≤ i ∧ L.length ≤ (F++H).length ∧
    2*((F++H).length+B.length) ≤ 2*L.length+c ∧ 32*p ≤ M.length ∧
    Selection.Root T k a ∧ a.length=p ∧ H++B++M <+: (List.replicate n a).flatten ∧
    C++invRev M++J ∈ T.Can k ∧ oldClass T B * oldClass T J = oldClass T R ∧
    ∃ D, D <+: J ∧ D.length = 0 ∧ FracPower (invRev a) (invRev M++D)

end Burnside253.Paths.WindowTurn
