-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastSparse
import Burnside253.FastSecure
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

def Sparse (T : TowerFull m n 10 0 (k : ℕ∞)) (L E R : Wd m) : Prop :=
  ∀ {a P U Q}, Selection.Root T k a → Dense T a → L++E++R = P++U++Q →
    FracPower a U → ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q →
    127*a.length ≤ U.length →
    min (P.length+U.length) (L.length+E.length) - max P.length L.length ≤ 8*a.length

def Front209 (T : TowerFull m n 10 0 (k : ℕ∞)) (A L E : Wd m) : Prop :=
  ∀ {P D}, P <+: A → P++D=L++E → L.length ≤ P.length →
    Fits (roots (withRoots T) n) 20 D ∨ Protected T P

def Half211 (T : TowerFull m n 10 0 (k : ℕ∞)) (A B X : Wd m) : Prop :=
  ∃ L E R, X = L++E++R ∧ L <+: A ∧ L.length < A.length ∧ R <:+ B ∧ R.length < B.length ∧
    Sparse T L E R ∧ Front209 T A L E ∧ Fits (roots (withRoots T) n) 62 E ∧
    CreditFit T (L++E)

def Renew211 (T : TowerFull m n 10 0 (k : ℕ∞)) (A B X : Wd m) : Prop :=
  ∃ L E R, X = L++E++R ∧ L <+: A ∧ L.length < A.length ∧ R <:+ B ∧ R.length < B.length ∧
    Sparse T L E R ∧
    (Fits (roots (withRoots T) n) 20 E ∨ Protected T L) ∧
    (Fits (roots (withRoots T) n) 20 E ∨ Protected T (invRev R)) ∧ Fits (roots (withRoots T) n) 62 E ∧
    CreditFit T (L++E) ∧
    CreditFit T (invRev (E++R))

end Burnside253.Paths.WindowTurn
