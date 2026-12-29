-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushFence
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
variable (h : HushSpan T D P a Q)
include h

theorem push_left (bar : Bar (nextRoots T hn) D q I)
    (big : 30*q ≤ I.width) (lo : P.length+a.length < I.start)
    (hi : I.start ≤ P.length+111*a.length) :
    ∃ u t, ClearGate (nextRoots T hn) D u t ∧ I.start ≤ u+a.length ∧ t ≤ I.start := by
  have small := h.strip bar
  obtain ⟨J,b,st,w⟩ := bar.previous_power h.word lo (by omega)
  have close := b.smaller_contact bar (by omega)
  unfold Span.contact Span.stop at close
  exact ⟨_,_,ClearGate.part b le_rfl (by unfold Span.stop;omega),by omega,by omega⟩

theorem push_right (bar : Bar (nextRoots T hn) D q I)
    (big : 30*q ≤ I.width) (lo : P.length < I.start)
    (hi : I.start ≤ P.length+109*a.length) :
    ∃ u t, ClearGate (nextRoots T hn) D u t ∧ I.stop ≤ u ∧
      2*t < 2*I.start+3*a.length := by
  have small := h.strip bar
  obtain ⟨J,b,st,w⟩ := bar.next_power h.word lo (by omega)
  have close := bar.smaller_contact b (by omega)
  unfold Span.contact Span.stop at close
  refine ⟨_,_,ClearGate.part (a:=J.start+2*q) b (by omega) (by unfold Span.stop;omega),?_,?_⟩
  · unfold Span.stop;omega
  omega

omit h in
theorem jump (span : HushSpan T (g.v x).w P a Q)
    (hit : i ∈ active N x) (lo : P.length < ((g.v x).s i).start)
    (hi : ((g.v x).s i).start ≤ P.length+109*a.length)
    (left : g.w (Function.update x (i-1) false) i = g.w x i) :
    i+1 ∈ active N x ∧
      2*((g.v x).s (i+1)).start < 2*((g.v x).s i).start + 3*a.length := by
  obtain ⟨on,bit⟩ := mem_active.mp hit
  have short := span.small hit lo (by omega)
  have len := (g.endpoint_estimate (Cube.mem_shortActive.mpr ⟨⟨on,bit⟩,short⟩) (.inl left)).1
  unfold Cube.w at len
  obtain ⟨u,t,gate,l,r⟩ := span.push_right ((g.valid x).bar _ on) (by omega) lo hi
  by_contra no
  apply short.not_ge
  apply g.two_protected on bit left
  apply held_right on
  intro yes
  exact ⟨u,t,gate,l,by have := mt (fun h => And.intro yes h) no;omega⟩
end HushSpan
end Burnside253.Paths.WindowTurn
