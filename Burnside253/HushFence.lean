-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushBar
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan

theorem absent_step (g : Cube T (withRoots T) hn N p O)
    (no : j ∉ active N x) : g.w (Function.update x j false) i = g.w x i := by
  have eq : g.v (Function.update x j false)=g.v x := by
    apply g.agree
    intro a ha
    by_cases e : a=j
    · subst a
      rw [Function.update_self]
      cases bit : x j
      · rfl
      exact (no (mem_active.mpr ⟨ha,bit⟩)).elim
    exact Function.update_of_ne e _ _
  rw [Cube.w,Cube.w,eq]

theorem held_left (hi : On N i)
    (guard : i-1 ∈ active N x → ∃ s t, ClearGate (nextRoots T hn) (g.v x).w s t ∧
      ((g.v x).s (i-1)).stop ≤ s ∧ t ≤ ((g.v x).s i).start) :
    g.w (Function.update x (i-1) false) i = g.w x i := by
  have pos := hi.1
  by_cases hit : i-1 ∈ active N x
  swap
  · exact absent_step g hit
  obtain ⟨s,t,gate,left,right⟩ := guard hit
  obtain ⟨hj,bit⟩ := mem_active.mp hit
  have ed := g.pair hj x
  rw [← bit,Function.update_eq_self] at ed
  have new := (g.valid x).bar _ hi
  have old := (g.valid (Function.update x (i-1) false)).bar _ hi
  have keep := (ed.side.mirror g.rules.selected).clear_gate g.rules.selected gate.mirror
    (by simp only [Span.reflect];omega)
  have moved := transport_bar (new.mirror g.rules.selected) keep.1
    (by rw [Span.end_refl new.bound];omega)
    (by rw [FreeGroup.invRev_length];simp only [Span.reflect] at keep;omega)
  have same := ((old.mirror g.rules.selected).inject moved (ed.right _ hi (by omega)).same).1
  have check := congrArg Span.width same
  exact check

theorem held_right (hi : On N i)
    (guard : i+1 ∈ active N x → ∃ s t, ClearGate (nextRoots T hn) (g.v x).w s t ∧
      ((g.v x).s i).stop ≤ s ∧ t ≤ ((g.v x).s (i+1)).start) :
    g.w (Function.update x (i+1) false) i = g.w x i := by
  by_cases hit : i+1 ∈ active N x
  swap
  · exact absent_step g hit
  obtain ⟨s,t,gate,left,right⟩ := guard hit
  obtain ⟨hj,bit⟩ := mem_active.mp hit
  have ed := g.pair hj x
  rw [← bit,Function.update_eq_self] at ed
  have new := (g.valid x).bar _ hi
  have old := (g.valid (Function.update x (i+1) false)).bar _ hi
  have keep := ed.side.clear_gate g.rules.selected gate right
  have moved := transport_bar new keep.1 (by omega)
    (by have := ((g.valid (Function.update x (i+1) false)).bar _ hj).bound
        unfold Span.stop at this;omega)
  exact congrArg Span.width (old.inject moved (ed.left _ hi (by omega)).same).1

variable (h : HushSpan T (g.v x).w P a Q)
include h

theorem unmarked (hit : i ∈ active N x)
    (lo : P.length < ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    i ∈ g.unmarkedActive x := by
  have := h.strip ((g.valid x).bar _ (mem_active.mp hit).1)
  exact Cube.mem_unmarkedActive.mpr ⟨mem_active.mp hit,fun rich => h.calm rich lo (by omega)⟩

theorem small (hit : i ∈ active N x)
    (lo : P.length < ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    g.w x i < 51*p i := by
  exact (Cube.mem_shortActive.mp (Cube.unmarked_short (h.unmarked hit lo hi'))).2

theorem protected_before (hit : i ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (prev : ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length + 30*a.length) :
    g.w (Function.update x (i-1) false) i = g.w x i := by
  have on := (mem_active.mp hit).1
  have pos := on.1
  apply held_left on
  intro j
  obtain ⟨u,t,gate,lo,hi,_⟩ := h.gate hn (P.length+40*a.length) (by omega) (by omega)
  have := h.strip ((g.valid x).bar _ (mem_active.mp j).1)
  have := prev _ j (by omega)
  exact ⟨u,t,gate,by omega,by omega⟩

theorem protected_after (hit : i ∈ active N x)
    (early : ((g.v x).s i).start ≤ P.length+107*a.length)
    (next : ∀ j ∈ active N x, i<j → P.length + 111*a.length < ((g.v x).s j).start) :
    g.w (Function.update x (i+1) false) i = g.w x i := by
  apply held_right (mem_active.mp hit).1
  intro j
  obtain ⟨u,t,gate,lo,hi⟩ := h.endgate hn
  have := h.strip ((g.valid x).bar _ (mem_active.mp hit).1)
  have := next _ j (by omega)
  exact ⟨u,t,gate,by omega,by omega⟩
end HushSpan
end Burnside253.Paths.WindowTurn
