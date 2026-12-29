-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CoreRecurse

namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {s : Finset ℕ}
    {O A B : Config m} {M K : Span}

theorem bracketed_absent (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 47)
    (buf : Bracketed (nextRoots T hn) (active N x) j (g.v x) M) :
    ¬Essential (nextRoots T hn) (g.v x).w r M := by
  intro clean
  by_cases ex : (active N x).Nonempty
  swap
  · have eq := initial g (x:=x) (fun t hit => ex ⟨t,hit⟩)
    rw [eq] at gap h clean
    obtain ⟨i,hi,e,_⟩ := ix.essential (rich_iff_mark.mpr h) clean
    rcases le_or_gt i j with le|gt
    · exact (gap.left _ hi le).ne (congrArg Span.start e)
    exact (gap.right _ hi gt).ne (congrArg Span.start e.symm)
  have sel := g.rules.selected
  have vb := g.valid x
  let u := (active N x).max' ex
  have last : ∀ i ∈ active N x, i ≤ u := fun i hit => (active N x).le_max' i hit
  by_cases right : j < u
  · have act : u ∈ active N x := (active N x).max'_mem ex
    obtain ⟨hi,bit⟩ := mem_active.mp act
    have e := g.pair hi x
    rw [←bit,Function.update_eq_self] at e
    have shield := buf.right _ act right
    obtain ⟨old,lt⟩ := shield.protect sel e.side h
    have before := old_gap_left (g.valid _).toOrdered e hi gap right rfl lt
    have buffers := buf.right_step g h act last right e
    have prev := bracketed_absent g ix mix (Function.update x u false) before old buffers
    exact prev (shield.essential mix sel e.side old h clean)
  let t := (active N x).min' ex
  have act : t ∈ active N x := (active N x).min'_mem ex
  have first : ∀ i ∈ active N x, t ≤ i := fun i hit => (active N x).min'_le i hit
  have only : ∀ i ∈ active N x, i ≤ j := fun i hit => (last i hit).trans (le_of_not_gt right)
  obtain ⟨hi,bit⟩ := mem_active.mp act
  let y := Function.update x t false
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  have va := g.valid y
  have nw := of49 h
  have shield := (buf.left _ act (only _ act)).mirror sel (vb.bar _ hi) nw
  obtain ⟨old,lt⟩ := shield.protect sel (e.side.mirror sel)
    (h.mirror (by decide) (nw.mirror sel))
  let L := M.reflect (g.v x).w.length
  let K := L.reflect (g.v y).w.length
  have back : Bar (nextRoots T hn) (g.v y).w r K := by
    have rev := (of49 old).mirror sel
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
    exact rev
  have rev : K.reflect (g.v y).w.length = L := by
    have bound := (of49 old).bound
    rw [FreeGroup.invRev_length] at bound
    exact Span.refl_twice bound
  have before := old_gap_right va.toOrdered vb.toOrdered e hi gap (only _ act)
    back nw (congrArg Span.start rev) (by rw [rev];exact lt)
  have buffers := buf.left_step g h act first only e back rev
  have mark : Marked (nextRoots T hn) (g.v y).w r K 47 :=
    Marked.unmirror back (by decide) (by rw [rev];exact old)
  have revOld := shield.essential mix sel (e.side.mirror sel) old
    (h.mirror (by decide) (nw.mirror sel)) (clean.mirror nw)
  change Essential (nextRoots T hn) (invRev (g.v y).w) r L at revOld
  rw [←rev] at revOld
  have prev := revOld.mirror (back.mirror sel)
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice back.bound] at prev
  exact bracketed_absent g ix mix y before mark buffers prev
termination_by (active N x).card
decreasing_by
  all_goals rw [active_minus]; exact Finset.card_erase_lt_of_mem act

#print axioms bracketed_absent
end Burnside253.Paths.Track.Cut49
