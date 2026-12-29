-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftDual

/-! A reflected cut has the same four intervening marks. Boundary
positions are kept in the original words, including the empty arm. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}

theorem Opposed.count (opp : Opposed H H' L) (left : l ≤ L) (right : r ≤ L) :
    H'.whole (L-r) (L-l) = H.whole l r := by
  have e := opp.symm.complement left
  have f := opp.complement (show L-r ≤ L by omega)
  rw [show L-(L-r)=r by omega] at f
  have := opp.size
  unfold Grid.whole;omega

structure MarkFrame (g : Cube T (withRoots T) one N p O) (x : State)
    (mark : CyclicMark T one W a P Q i) (F G : Wd m) (j l r s : ℕ) : Prop where
  eq : (g.v x).w = F++ten W++G
  index : j ≤ N
  order : l ≤ r
  low : F.length ≤ l
  high : r ≤ F.length+10*W.length
  copy : StrongCopy g x j l (r-l) s
  count : 4 ≤ (mark.sheet F.length).whole l r
  left : ∃ u v, ClearGate (nextRoots T one) (g.v x).w u v ∧ v ≤ l ∧
    ∀ z ∈ active N x, z ≤ j → ((g.v x).s z).start ≤ F.length ∧ ((g.v x).s z).stop ≤ u
  right : ∃ u v, ClearGate (nextRoots T one) (g.v x).w u v ∧ r ≤ u ∧
    ∀ z ∈ active N x, j < z → F.length+10*W.length ≤ ((g.v x).s z).stop ∧
      v ≤ ((g.v x).s z).start

theorem MarkFrame.length (h : MarkFrame g x mark F G j l r s) :
    (g.v x).w.length = F.length+10*W.length+G.length := by
  rw [h.eq,List.length_append,List.length_append,ten,length_flatten_replicate]

theorem MarkFrame.mirror {y : State} (h : MarkFrame g x mark F G j l r s)
    (f : Cube T (withRoots T) one N p' O') (base : Reflected N p p' O O')
    (bits : ∀ u, On N u → y (N+1-u) = x u) :
    MarkFrame f y mark.rev (invRev G) (invRev F) (N-j)
      ((g.v x).w.length-r) ((g.v x).w.length-l) (O.w.length-(s+(r-l))) := by
  have len := h.length
  have low := h.low
  have high := h.high
  have ord := h.order
  have view := g.reflect_from f base bits
  have cp := h.copy.mirror f base bits h.index
  rw [Nat.add_sub_of_le ord] at cp
  have act (z : ℕ) (hz : z ∈ active N y) : N+1-z ∈ active N x := by
    obtain ⟨on,bit⟩ := mem_active.mp hz
    apply mem_active.mpr
    refine ⟨on.reverse,?_⟩
    rwa [←bits _ on.reverse,show N+1-(N+1-z) = z by have := on.2;omega]
  refine ⟨?_,by omega,by omega,by rw [FreeGroup.invRev_length];omega,
    by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega,?_,?_,?_,?_⟩
  · simp only [view.word,h.eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  · rwa [show (g.v x).w.length-l-((g.v x).w.length-r)=r-l by omega]
  · rw [(opposed_sheet mark h.eq).count (by omega) (by omega)]
    exact h.count
  · obtain ⟨u,v,gate,le,late⟩ := h.right
    refine ⟨(g.v x).w.length-v,(g.v x).w.length-u,by rw [view.word];exact gate.mirror,by omega,?_⟩
    intro z hz zj
    have on := (mem_active.mp hz).1
    obtain ⟨endp,start⟩ := late _ (act _ hz) (by have := h.index;omega)
    have e := view.start on.reverse
    have a' := view.stop on.reverse ((g.valid _).bar _ on.reverse).bound
    rw [show N+1-(N+1-z)=z by have := on.2;omega] at e a'
    rw [e,a',FreeGroup.invRev_length]
    constructor <;> omega
  obtain ⟨u,v,gate,le,early⟩ := h.left
  refine ⟨(g.v x).w.length-v,(g.v x).w.length-u,by rw [view.word];exact gate.mirror,by omega,?_⟩
  intro z hz zj
  have on := (mem_active.mp hz).1
  obtain ⟨endp,start⟩ := early _ (act _ hz) (by have := on.2;omega)
  have e := view.start on.reverse
  have a' := view.stop on.reverse ((g.valid _).bar _ on.reverse).bound
  rw [show N+1-(N+1-z)=z by have := on.2;omega] at e a'
  rw [e,a',FreeGroup.invRev_length,FreeGroup.invRev_length]
  constructor <;> omega

end Burnside253.Paths.Track

