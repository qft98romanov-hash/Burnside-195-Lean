-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubWord


/-! Word rules in Horn form, with at most three word variables per rule.
The coverage and power requirements will be purely positive clauses. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {S : Set (Wd m)} {A B P U X Y : Wd m}

def ProductCut (T : TowerFull m n 10 0 (k : ℕ∞)) (A B C : Wd m) : Prop :=
  ∃ P M Q, C = P++M++Q ∧
    P <+: (T.dec k A B).A'++(T.dec k A B).D₁ ∧
    Q <:+ (T.dec k A B).D₂++(T.dec k A B).B' ∧
    FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) M

def PrefixCut (T : TowerFull m n 10 0 (k : ℕ∞)) (P C : Wd m) : Prop :=
  ∃ X V, C = X++V ∧ X <+: P ∧ FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) V

def NewFree (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  Primitive a ∧ CycRed a ∧
    ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T (Step.withRoots T)).Rel j

def joinAt (a : Wd m) (t : ℕ) (L R : Wd m) := L ++ (List.replicate t a).flatten ++ R

end Burnside253.Paths.Hub
