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

theorem bypass (none : ∀ i ∈ active N x, P.length+60*a.length ≤ ((g.v x).s i).start →
        P.length+108*a.length ≤ ((g.v x).s i).start) :
    ∃ j l w s, ClearCopy O (g.v x) (active N x) j l w s ∧
      P.length < l ∧ l ≤ P.length+70*a.length ∧
      P.length+107*a.length ≤ l+w ∧ l+w ≤ P.length+111*a.length := by
  have pos := h.root.1.length_pos
  obtain ⟨f,l,left,low,high,_⟩ := h.gate hn (P.length+64*a.length) (by omega) (by omega)
  have := left.bounds
  let R := (active N x).filter fun i => P.length+60*a.length ≤ ((g.v x).s i).start
  have split : ∃ j u t, ClearGate (nextRoots T hn) (g.v x).w u t ∧
      P.length+107*a.length ≤ u ∧ u ≤ P.length+111*a.length ∧
      (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ f) ∧
      (∀ i ∈ active N x, j<i → t ≤ ((g.v x).s i).start) := by
    by_cases ex : R.Nonempty
    · let i := R.min' ex
      obtain ⟨hit,lim⟩ := Finset.mem_filter.mp (R.min'_mem ex)
      change i ∈ active N x at hit
      have large := none _ hit lim
      have on := (mem_active.mp hit).1
      have ip := on.1
      have early : ∀ j ∈ active N x, j ≤ i-1 → ((g.v x).s j).stop ≤ f := by
        intro j hj ji
        have small : ((g.v x).s j).start < P.length+60*a.length := by
          by_contra! ge
          have le : i ≤ j := R.min'_le _ (Finset.mem_filter.mpr ⟨hj,ge⟩)
          omega
        have := h.strip ((g.valid x).bar _ (mem_active.mp hj).1)
        omega
      have offer : ∃ u t, ClearGate (nextRoots T hn) (g.v x).w u t ∧
          P.length+107*a.length ≤ u ∧ u ≤ P.length+111*a.length ∧ t ≤ ((g.v x).s i).start := by
        by_cases late : P.length+111*a.length < ((g.v x).s i).start
        · obtain ⟨u,t,gate,lo,hi⟩ := h.endgate hn
          have := gate.bounds
          exact ⟨u,t,gate,by omega,by omega,by omega⟩
        have lock : g.w (Function.update x (i-1) false) i = g.w x i :=
          held_left on (fun prev => ⟨f,l,left,early _ prev le_rfl,by omega⟩)
        have short := Cube.unmarked_short (h.unmarked hit (by omega) (by omega))
        have big := (g.endpoint_estimate short (.inl lock)).1
        unfold Cube.w at big
        obtain ⟨u,t,gate,lo,hi⟩ := h.push_left ((g.valid x).bar _ on) (by omega)
          (by omega) (by omega)
        have := gate.bounds
        exact ⟨u,t,gate,by omega,by omega,hi⟩
      obtain ⟨u,t,gate,lo,hi,ts⟩ := offer
      refine ⟨i-1,u,t,gate,lo,hi,early,?_⟩
      intro j hj ij
      rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
      · exact ts
      exact ts.trans ((g.valid x).lt _ _ on (mem_active.mp hj).1 lt).le
    obtain ⟨u,t,gate,lo,hi⟩ := h.endgate hn
    have := gate.bounds
    refine ⟨N,u,t,gate,by omega,by omega,?_,?_⟩
    · intro i hit _
      have small : ((g.v x).s i).start < P.length+60*a.length :=
        lt_of_not_ge fun ge => ex ⟨i,Finset.mem_filter.mpr ⟨hit,ge⟩⟩
      have := h.strip ((g.valid x).bar _ (mem_active.mp hit).1)
      omega
    intro i hit lt
    exact (lt.not_ge (mem_active.mp hit).1.2).elim
  obtain ⟨j,u,t,gate,lo,hi,early,late⟩ := split
  have := gate.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=j) (c:=l) (w:=u-l)
    (by omega) (by omega) (fun i hit ij => ⟨f,left,early i hit ij⟩)
    (fun i hit ji => ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤u)];exact gate,late i hit ji⟩)
  exact ⟨j,l,u-l,s,cp,by omega,by omega,by omega,by omega⟩
end HushSpan
end Burnside253.Paths.WindowTurn
