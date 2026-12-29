-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietBar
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

namespace QuietSpan
variable (h : QuietSpan T (g.v x).w P a Q)
include h

theorem tiny (hi : On N i)
    (lo : P.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    ((g.v x).s i).width < 12*p i := by
  obtain ⟨tiny,short⟩ := h.strip ((g.valid x).bar _ hi)
  unfold Span.stop at tiny short
  omega

theorem prev (hi : On N i)
    (lo : P.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    i-1 ∈ active N x := by
  by_contra no
  have pos := hi.1
  have := (g.valid x).beside hi no (.inr (by omega))
  have := h.tiny hi lo hi'
  omega

theorem fence (hi : On N i)
    (lo : P.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length)
    (gate : ClearGate (nextRoots T hn) (g.v x).w s t)
    (left : ((g.v x).s (i-1)).stop ≤ s)
    (right : t ≤ ((g.v x).s i).start) : False := by
  have pos := hi.1
  have hit := h.prev hi lo hi'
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
  have e := congrArg Span.width same
  simp only [Span.width_reflect] at e
  have bound := (g.valid (Function.update x (i-1) false)).beside hi
    (i:=i-1) (by rw [active_minus];simp) (.inr (by omega))
  have := h.tiny hi lo hi'
  omega

theorem retreat (hi : On N i)
    (lo : P.length+12*a.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    i-1 ∈ active N x ∧
    ((g.v x).s i).start < ((g.v x).s (i-1)).start + 12*a.length ∧
    ((g.v x).s (i-1)).start < ((g.v x).s i).start := by
  have pos := hi.1
  have hit := h.prev hi (by omega) hi'
  have hj := (mem_active.mp hit).1
  refine ⟨hit,?_,(g.valid x).lt _ _ hj hi (by omega)⟩
  by_contra! far
  let u := ((g.v x).s i).start - 10*a.length
  obtain ⟨s,t,gate,low,up,_⟩ := h.gate hn u (by unfold u;omega) (by unfold u;omega)
  unfold u at low up
  have small := (h.strip ((g.valid x).bar _ hj)).1
  exact h.fence hi (by omega) hi' gate (by omega) (by omega)

end QuietSpan
end Burnside253.Paths.WindowTurn
