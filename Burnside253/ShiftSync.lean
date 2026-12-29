-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.MirrorFront49
import Burnside253.GlueMirror

/-! Two different registrations suffice to check the zero-state
choices. Active bits must be common to the two charts, and the descending
induction can be performed in either chart at a common site. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain entry live descending)
open Incoming (solve step)

variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {p q : ℕ → ℕ} {O Y : Config m} {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}

theorem Records.shared_decision [st : Stable T] (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (word : O.w = Y.w)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (cover : ∀ i j, On N i → On M j → O.s i = Y.s j →
      step A n zero i = false ∨ step B n zero j = false) :
    O.w ∈ Decided.fixedWords T := by
  have c : Contact g f zero := ⟨by rw [g.start,word]⟩
  have a := h.force_valid
  have b := hf.force_valid
  have l := c.pin_left208 h a iy st.mix st.lb
  have r := c.edge_right208 st.mix ix hf st.lb
  have eq := c.edge_sync h hf l r listCode_injective st.ho st.hs st.hk tg tf
  have eq' (i j) (e : MatchSites N M (g.v zero) Y i j) :
      solve A n i = solve B n j := by
    have s := eq.solve_eq (a.relabel _) b e
    rw [a.relabel_solve zero (h.isOn.mpr e.1)] at s
    exact s
  have all (i) (hi : live A i) : solve A n i = false := by
    refine descending (A:=A) (P:=fun j => solve A n j = false) ?_ i hi
    intro t ht prior
    by_cases paired : ∃ j, MatchSites N M (g.v zero) Y t j
    swap
    · have d := (l _ ((h.renamed _).mpr (h.isOn.mp ht)) (not_exists.mp paired)).1
      rw [a.relabel_solve _ ht] at d
      exact d
    obtain ⟨j,e⟩ := paired
    have mark := e
    rw [g.start] at mark
    obtain ⟨same,per⟩ := mark.span_period g.pin_start f.pin_start word
    rcases cover t j mark.1 mark.2.1 same with first|last
    · rw [Incoming.solve_eq]
      exact (Incoming.step_congr n prior).trans first
    rw [eq' _ _ e,Incoming.solve_eq]
    refine (Incoming.step_congr n ?_).trans last
    intro v hv high
    by_cases pair : ∃ u, MatchSites N M (g.v zero) Y u v
    swap
    · exact (r _ hv (not_exists.mp pair)).1
    obtain ⟨u,o⟩ := pair
    rw [←eq' _ _ o]
    apply prior u (h.isOn.mpr o.1)
    rw [h.period _ ht,h.period _ (h.isOn.mpr o.1),per]
    rw [hf.period _ (hf.isOn.mpr mark.2.1),hf.period _ hv] at high
    rw [g.start] at o
    rwa [(o.span_period g.pin_start f.pin_start word).2]
  have done : Incoming.solve A n = zero := by
    funext j
    by_cases hj : live A j
    · exact all _ hj
    exact Incoming.outside hj _
  exact (ChartOf.make g ix h tg).membership.mpr (Incoming.zero_iff.mp done)

#print axioms Records.shared_decision
end Burnside253.Paths.Track
