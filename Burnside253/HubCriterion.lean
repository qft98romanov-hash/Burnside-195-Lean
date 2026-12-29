-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubWord
import Burnside253.InsideFinite
import Burnside253.PairRoute


/-! # A criterion for the full rank step on a single language

The tests use the old tower and the predetermined new relators. The
values of the new normalization and product decomposition are chosen
only after the language has passed the tests. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Action
variable {m n k w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {S : Set (Wd m)} {f : Wd m → Wd m} {dec : Wd m → Wd m → Dec10 m}

/-- A sample is tested on the old language and the new relators alone. -/
def Demand (T : TowerFull m n 10 0 (k : ℕ∞)) (w : ℕ) (a : Wd m) : Prop :=
  Pair.Sample (setData T (Step.withRoots T)).toTower k w ((n-44)/2) a

/-- The witnessing word may have arbitrary ends. -/
def Realizes (T : TowerFull m n 10 0 (k : ℕ∞)) (a X : Wd m) : Prop :=
  ∃ Y, Conj (relN (setData T (Step.withRoots T)).Rel (k+1)) a Y ∧
    (List.replicate 10 Y).flatten <:+: X

def Powers (T : TowerFull m n 10 0 (k : ℕ∞)) (S : Set (Wd m)) (w : ℕ) : Prop :=
  ∀ a, Demand T w a → ∃ X ∈ S, Realizes T a X

/-- Neither of the newly chosen functions affects the sample test. -/
theorem Powers.samples (pow : Powers T S w) :
    Pair.Samples (setData T {carrier T S with can := f, dec := dec}).toTower
      k w ((n-44)/2) := by
  let E := {carrier T S with can := f, dec := dec}
  intro a s
  have old := s.old
  rw [setData_Can_of_le T E le_rfl] at old
  have demand : Demand T w a := by
    refine ⟨s.prim,s.live,?_,s.size,s.mark⟩
    rw [setData_Can_of_le T _ le_rfl]
    exact old
  obtain ⟨X,out,Y,hc,sub⟩ := pow a demand
  refine ⟨Y,X,hc,?_,sub⟩
  rw [setData_Can_succ T E]
  exact out

end Burnside253.Paths.Hub
