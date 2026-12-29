-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OrbitPositions
import Burnside253.HiddenQuiet
import Burnside253.HubComputed

/-! A phase on either margin of the power can be omitted only across
a silent block. A single nonsilent interior edge detects every earlier
phase by translation. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich)
open Descending (Chain silent)
open Burnside253.Step (withRoots)
variable {m n k N i j t u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {p : ℕ → ℕ} {O : Config m} {C : Chain}
    {g : Cube T (withRoots T) hn N p O}
    {F G W : Wd m}

theorem StrictShift.prior [Stable T] (ss : StrictShift O p N F.length W.length t u 1)
    (eq : O.w = F++ten W++G) (ix : Index (nextRoots T hn) N p O) (h : Records g C)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (on : On N (t-1)) (_ : ¬silent C (t-1) true) :
    (O.s (t-1)).start ≤ F.length := by
  by_contra! early
  have hd := ss.first.2.1
  have hi := ss.lo
  have sh : Orbit.Slide O.w F.length W.length :=
    ⟨by omega,Index.block_shift (q:=10) eq (by decide)⟩
  have valid (s) (lo : t ≤ s) (up : s ≤ u) := (ss.range s ⟨lo,up⟩).1
  have repeated (j) (lo : t ≤ j) (up : j ≤ u) :
      ∃ I, Rich (nextRoots T hn) O.w (p (t-1)) I ∧ F.length < I.start ∧
        I.start < (O.s j).start ∧ (t < j → (O.s (j-1)).start < I.start) := by
    induction j,lo using Nat.le_induction with
    | base =>
      exact ⟨_,ix.rich on,early,(ix.strict on ss.first.1 (by have := ss.first.1.1;omega)).1,
        fun ne => (lt_irrefl _ ne).elim⟩
    | succ j leg ih =>
      obtain ⟨I,ri,e,b,a⟩ := ih (by omega)
      have endp := (LetterBlock.bar ri).order (g.pin_start.bar _ (valid j leg (by omega))) b
      have room := (ss.range (j+1) ⟨by omega,up⟩).2.2
      obtain ⟨st,wd,_⟩ := ss.move j leg up
      have short : I.stop+W.length < F.length+10*W.length := by
        unfold Span.stop at endp room ⊢
        omega
      obtain ⟨J,rj,ej,mv,_⟩ := sh.next ri ⟨e,by omega⟩ short
      refine ⟨J,rj,ej.1,by omega,fun _ => ?_⟩
      rw [Nat.add_sub_cancel]
      rcases leg.eq_or_lt with same|strict
      · rw [←same]
        omega
      have rise := (ss.move (j-1) (by omega) (by omega)).1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at rise
      specialize a strict
      omega
  obtain ⟨d,l,r,loud⟩ := loud
  obtain ⟨I,ri,_,b,a⟩ := repeated (d+1) (by omega) (by omega)
  specialize a (by omega)
  rw [Nat.add_sub_cancel] at a
  apply loud
  apply (h.quiet_hidden (b:=zero) Stable.mix (valid d (by omega) (by omega))
    (valid (d+1) (by omega) (by omega)) (by simp [zero]) (by simp [zero]) ?_).1
  rw [g.start]
  exact ⟨_,_,LetterBlock.bar ri,a,b,.inl ri.width⟩

#print axioms StrictShift.prior
end Burnside253.Paths.Track
