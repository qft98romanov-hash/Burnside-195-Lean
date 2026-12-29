-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushRows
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
variable (h : HushSpan T (g.v x).w P a Q)
include h

theorem wing_left (hit : i ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+108*a.length)
    (prev : ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length + 30*a.length)
    (wide : 30*p i ≤ ((g.v x).s i).width) :
    ∃ l w s, ClearCopy O (g.v x) (active N x) (i-1) l w s ∧
      P.length < l ∧ l ≤ P.length+45*a.length ∧ l+w ≤ P.length+111*a.length ∧
      ((g.v x).s i).start ≤ l+w+a.length ∧ s+w < (O.s i).start := by
  have pos := h.root.1.length_pos
  have on := (mem_active.mp hit).1
  have ip := on.1
  obtain ⟨u,t,gate,lo,hi⟩ := h.push_left ((g.valid x).bar _ on) wide (by omega) (by omega)
  obtain ⟨v,l,left,low,high,_⟩ := h.gate hn (P.length+40*a.length) (by omega) (by omega)
  have := left.bounds
  have := gate.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=i-1) (c:=l) (w:=u-l)
    (by omega) (by omega) (by
      intro j hj ji
      have := prev j hj (by omega)
      have := h.strip ((g.valid x).bar _ (mem_active.mp hj).1)
      exact ⟨v,left,by omega⟩) (by
      intro j hj ij
      refine ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤u)];exact gate,?_⟩
      rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
      · exact hi
      exact hi.trans ((g.valid x).lt _ _ on (mem_active.mp hj).1 lt).le)
  exact ⟨l,u-l,s,cp,by omega,by omega,by omega,by omega,cp.right i hit (by omega)⟩

theorem wing_right (hit : i ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+100*a.length)
    (next : ∀ j ∈ active N x, i<j → P.length + 111*a.length < ((g.v x).s j).start)
    (wide : 30*p i ≤ ((g.v x).s i).width) :
    ∃ l w s, ClearCopy O (g.v x) (active N x) i l w s ∧
      P.length < l ∧ 2*l < 2*((g.v x).s i).start+3*a.length ∧
      P.length+109*a.length ≤ l+w ∧ l+w ≤ P.length+111*a.length ∧
      (O.s i).stop < s := by
  have pos := h.root.1.length_pos
  have on := (mem_active.mp hit).1
  obtain ⟨u,l,gate,lo,hi⟩ := h.push_right ((g.valid x).bar _ on) wide (by omega) (by omega)
  obtain ⟨v,t,right,low,high⟩ := h.endgate hn
  have := right.bounds
  have := gate.bounds
  have st : ((g.v x).s i).start ≤ u := by unfold Span.stop at lo;omega
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=i) (c:=l) (w:=v-l)
    (by omega) (by omega) (by
      intro j hj ji
      refine ⟨u,gate,?_⟩
      rcases ji.eq_or_lt with rfl|lt
      · exact lo
      have prev := (mem_active.mp hj).1
      exact (((g.valid x).bar _ prev).order ((g.valid x).bar _ on)
        ((g.valid x).lt _ _ prev on lt)).le.trans lo) (by
      intro j hj ij
      have := next j hj ij
      exact ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤v)];exact right,by omega⟩)
  exact ⟨l,v-l,s,cp,by omega,hi,by omega,by omega,cp.left i hit le_rfl⟩
end HushSpan
end Burnside253.Paths.WindowTurn
