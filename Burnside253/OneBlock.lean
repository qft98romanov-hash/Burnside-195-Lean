-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OneBank
/-! A long reading guarded on one side has a blocker there. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}

theorem right_block (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 67)
    (buf : RightGuard (nextRoots T hn) (active N x) j (g.v x) M) :
    BlocksRight (nextRoots T hn) (g.v x).w r M := by
  by_cases ex : ∃ i ∈ active N x, j < i
  swap
  · apply unguarded_left g ix mix x gap h
    exact fun i act => le_of_not_gt (fun lt => ex ⟨i,act,lt⟩)
  obtain ⟨i,mi,ji⟩ := ex
  have non : (active N x).Nonempty := ⟨i,mi⟩
  let u := (active N x).max' non
  have last : ∀ i ∈ active N x, i ≤ u := fun i hit => (active N x).le_max' i hit
  have right := ji.trans_le (last i mi)
  have act : u ∈ active N x := (active N x).max'_mem non
  obtain ⟨hi,bit⟩ := mem_active.mp act
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  have shield := buf u act right
  have narrow : Marked (nextRoots T hn) (g.v x).w r M 47 := h.weaken (d:=20)
  have sel := g.rules.selected
  obtain ⟨old,lt⟩ := shield.protect sel e.side narrow
  have before := old_gap_left (g.valid _).toOrdered e hi gap right rfl lt
  have buffers := buf.right_step g narrow act last right e
  have big := Marked.unchanged sel e.side (of49 narrow) (gap.right _ hi right) (of49 old) h
  have prev := right_block g ix mix (Function.update x u false) before big buffers
  exact shield.keepRight mix sel e.side old prev
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem act

theorem left_block (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 67)
    (buf : LeftGuard (nextRoots T hn) (active N x) j (g.v x) M) :
    BlocksLeft (nextRoots T hn) (g.v x).w r M := by
  by_cases ex : ∃ i ∈ active N x, i ≤ j
  swap
  · apply unguarded_right g ix mix x gap h
    exact fun i act => lt_of_not_ge (fun lt => ex ⟨i,act,lt⟩)
  obtain ⟨i,mi,ij⟩ := ex
  have non : (active N x).Nonempty := ⟨i,mi⟩
  let t := (active N x).min' non
  have act : t ∈ active N x := (active N x).min'_mem non
  have first : ∀ i ∈ active N x, t ≤ i := fun i hit => (active N x).min'_le i hit
  have tj := (first _ mi).trans ij
  obtain ⟨hi,bit⟩ := mem_active.mp act
  let y := Function.update x t false
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  have va := g.valid y
  have vb := g.valid x
  have sel := g.rules.selected
  have narrow : Marked (nextRoots T hn) (g.v x).w r M 47 := h.weaken (d:=20)
  have nw := of49 narrow
  have shield := (buf t act tj).mirror sel (vb.bar _ hi) nw
  obtain ⟨old,lt⟩ := shield.protect sel (e.side.mirror sel)
    (narrow.mirror (by decide) (nw.mirror sel))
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
  have before := old_gap_right va.toOrdered vb.toOrdered e hi gap tj
    back nw (congrArg Span.start rev) (by rw [rev];exact lt)
  have buffers := buf.left_step g narrow act first e back rev
  have wide := Marked.unchanged sel (e.side.mirror sel) (nw.mirror sel)
    ((reflect_lt (vb.bar _ hi) nw).mpr (gap.left _ hi tj))
    (of49 old) (h.mirror (by decide) (nw.mirror sel))
  have mark : Marked (nextRoots T hn) (g.v y).w r K 67 :=
    Marked.unmirror back (by decide) (by rw [rev];exact wide)
  have prev := (left_block g ix mix y before mark buffers).mirror sel back
  rw [rev] at prev
  have now := (shield.keepRight mix sel (e.side.mirror sel) old prev).mirror sel (nw.mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice nw.bound] at now
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem act

#print axioms right_block
#print axioms left_block
end Burnside253.Paths.Track.Cut49
