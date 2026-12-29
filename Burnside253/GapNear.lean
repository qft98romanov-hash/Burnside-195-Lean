-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GapFirst

/-! The two last costs in a gap cannot both be paid in full by a
47-period reading with an overlap of at least two periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {O A B : Config m} {M K : Span} {x : State}

namespace Cut49
variable (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O) (mix : PairMix T)

include g in
theorem initial (none : ∀ i, i ∉ active N x) : g.v x = O := by
  refine Eq.trans ?_ g.start
  apply g.agree
  intro i hi
  exact Bool.eq_false_iff.mpr (fun h => none i (mem_active.mpr ⟨hi,h⟩))

include g ix mix in
theorem after_left (only : ∀ i ∈ active N x, i = j)
    (gap : Gap N (g.v x) j M) (h : Marked (nextRoots T hn) (g.v x).w r M 67) :
    M.width < 72*r ∧ BlocksRight (nextRoots T hn) (g.v x).w r M := by
  have bar := h.bar (by decide)
  have wide := h.width
  by_cases seen : j ∈ active N x
  swap
  · have eq := initial g (x:=x) (fun i hi => seen ((only i hi) ▸ hi))
    rw [eq] at gap h
    have := (omitted ix gap (h.weaken (d:=20))).1
    omega
  obtain ⟨on,bit⟩ := mem_active.mp seen
  let y := Function.update x j false
  have eq : g.v y = O := by
    apply initial
    intro i hi
    rw [show y = Function.update x j false from rfl,active_minus,Finset.mem_erase] at hi
    exact hi.1 (only _ hi.2)
  have e := g.pair on x
  rw [← bit,Function.update_eq_self] at e
  change Step _ _ _ _ _ _ (g.v y) _ at e
  have va := (g.valid y).toOrdered
  rw [eq] at e va
  have sel := g.rules.selected
  have vb := (g.valid x).toOrdered
  have right := (reflect_lt (vb.bar _ on) bar).mpr (gap.left _ on le_rfl)
  have revBar := bar.mirror sel
  have side := e.side.mirror sel
  obtain ⟨L,back,same,early,gain,full⟩ :=
    Marked.pull sel side revBar right (show 47*r ≤ M.width by omega)
  let I := L.reflect O.w.length
  have old : Bar (nextRoots T hn) O.w r I := by
    have rev := back.mirror sel
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
    exact rev
  have rev : I.reflect O.w.length = L := by
    have bound := back.bound
    rw [FreeGroup.invRev_length] at bound
    exact Span.refl_twice bound
  have before := old_gap_right va vb e on gap le_rfl old bar (by rw [rev];exact same)
    (by rw [rev];exact early)
  have mk := Marked.pay (j:=47) sel side revBar right back early same gain full
    (h.mirror (by decide) revBar) (by decide)
  have init : Marked (nextRoots T hn) O.w r I 47 :=
    Marked.unmirror old (by decide) (by rwa [rev])
  obtain ⟨short,block⟩ := omitted ix before init
  change L.width < 51*r at short
  change M.width < L.width+21*r at gain
  refine ⟨by omega,?_⟩
  rcases block with left|rightBlock
  · have stop := left.mirror sel old
    rw [rev] at stop
    have le := stop.prevents mix sel side back revBar early right same full
    change M.width ≤ L.width at le
    omega
  · have left := rightBlock.mirror sel old
    rw [rev] at left
    have still := left.preserves sel side back early mk same
    have last := still.mirror sel revBar
    rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice bar.bound] at last

include g ix mix in
theorem near (only : ∀ i ∈ active N x, i = j ∨ i = j+1)
    (gap : Gap N (g.v x) j M) (h : Marked (nextRoots T hn) (g.v x).w r M 87) : False := by
  have bar := h.bar (by decide)
  have wide := h.width
  by_cases seen : j+1 ∈ active N x
  swap
  · have base : ∀ i ∈ active N x, i = j := by
      intro i hi
      exact (only i hi).resolve_right (fun e => seen (e ▸ hi))
    have := (after_left g ix mix base gap (h.weaken (d:=20))).1
    omega
  obtain ⟨on,bit⟩ := mem_active.mp seen
  let y := Function.update x (j+1) false
  have rest : ∀ i ∈ active N y, i = j := by
    intro i hi
    rw [show y = Function.update x (j+1) false from rfl,active_minus,Finset.mem_erase] at hi
    exact (only _ hi.2).resolve_right hi.1
  have e := g.pair on x
  rw [← bit,Function.update_eq_self] at e
  have sel := g.rules.selected
  have lt := gap.right _ on (Nat.lt_succ_self j)
  obtain ⟨K,old,same,early,gain,full⟩ := Marked.pull sel e.side bar lt (by omega)
  have before := old_gap_left (g.valid y).toOrdered e on gap (Nat.lt_succ_self j) same early
  have mk := Marked.pay (j:=67) sel e.side bar lt old early same gain full h (by decide)
  obtain ⟨short,block⟩ := after_left g ix mix rest before mk
  have le := block.prevents mix sel e.side old bar early lt same full
  omega

end Cut49
end Burnside253.Paths.Track
