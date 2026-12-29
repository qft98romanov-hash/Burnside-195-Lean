import Burnside253.TrackAll
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ChooseForceCube
import Burnside253.VertexCorrection
import Burnside253.SweepKeep
import Burnside253.Trajectory

/-! Every fully indexed cube contains a core state. To pass from the
table inequalities to the word we only need coverage at the chosen
state, even if the initial word lies outside strip 84. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T D hn N p O} {x : State}

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O)
include h ix

theorem covered_state {a U : Wd m} (ha : a ∈ roots D n)
    (sub : U <:+: (g.v x).w) (fr : FracPower a U) (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧ (U.length:ℤ) ≤ len A x i := by
  obtain ⟨L,R,eq⟩ := sub
  rw [← nextRoots_eq T D hn g.rules.selected] at ha
  obtain ⟨u,hu,per,_,_,le⟩ := Marks.cover ha fr eq.symm (by omega)
  obtain ⟨i,hi,st,pp⟩ := ((g.reach x).coverage g.rules.selected ix.coverage).final
    (g.valid x).toOrdered u hu (by omega)
  have li := h.isOn.mpr hi
  refine ⟨i,li,(h.period i li).trans (pp.trans per),?_⟩
  rw [h.length_at li,st]
  exact_mod_cast le

/-- All possible unlisted readings already satisfy this bound when
the doubled threshold is at least 190. -/
theorem state_fit {q : ℕ} (limit : 190 ≤ n+q) (hx : Width A n q x) :
    Strip T D q (g.v x).w := by
  refine ⟨(g.valid x).can,?_⟩
  intro a ha U sub fr
  by_cases long : 95*a.length < U.length
  · obtain ⟨j,hj,per,le⟩ := h.covered_state ix ha sub fr long
    have b := hx j hj
    unfold bound at b
    rw [per] at b
    have t : 2*(U.length:ℤ) ≤ ((n:ℤ)+q)*a.length := by omega
    exact_mod_cast t
  · have := Nat.mul_le_mul_right a.length limit
    omega

theorem solve_strip (lb : 146 ≤ n) :
    Strip T D 44 (g.v (Incoming.solve A n)).w :=
  h.state_fit ix (by omega) (Sweep.output_width h.force_valid.toGood)

theorem keep_core (lb : 149 ≤ n) (x : State) :
    Core T D (g.v (Sweep.keepTarget A n x)).w :=
  h.state_fit ix (q:=41) (by omega) (Sweep.keep_target_core h.force_valid.toGood x)

end Records

theorem Cube.core_state (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (lb : 229 ≤ n) :
    ∃ x, Core T D (g.v x).w ∧ (setData T D).toTower.cls (k+1) (g.v x).w =
      (setData T D).toTower.cls (k+1) O.w := by
  obtain ⟨_,h,_⟩ := g.frames ix (fun _ _ _ => false)
  exact ⟨_,h.keep_core ix (by omega) zero,(g.reach _).value g.rules.selected⟩

end Burnside253.Paths.Track
