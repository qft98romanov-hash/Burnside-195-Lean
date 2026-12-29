-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietStep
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

theorem unmarked (hit : i ∈ active N x)
    (lo : P.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    i ∈ g.unmarkedActive x := by
  refine Cube.mem_unmarkedActive.mpr ⟨mem_active.mp hit,fun rich => ?_⟩
  have := h.tiny (mem_active.mp hit).1 lo hi'
  have := rich.width
  omega

theorem gap (count : (g.unmarkedActive x).card ≤ 2) (hit : i ∈ active N x)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    ((g.v x).s i).start < P.length+24*a.length := by
  by_contra! lo
  obtain ⟨prev,b1,u1⟩ := h.retreat (mem_active.mp hit).1 (by omega) hi'
  obtain ⟨prev',b2,u2⟩ := h.retreat (mem_active.mp prev).1 (by omega) (by omega)
  have pos := (mem_active.mp prev').1.1
  have sub : ({i,i-1,i-1-1} : Finset ℕ) ⊆ g.unmarkedActive x := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact h.unmarked hit (by omega) hi'
    · exact h.unmarked prev (by omega) (by omega)
    · exact h.unmarked prev' (by omega) (by omega)
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp;omega),
    Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
  omega

theorem split_gap (count : (g.unmarkedActive x).card ≤ 2) :
    ∃ j, (∀ i ∈ active N x, i≤j → ((g.v x).s i).stop ≤ P.length+26*a.length) ∧
      (∀ i ∈ active N x, j<i → P.length+111*a.length < ((g.v x).s i).start) := by
  let S := (active N x).filter fun i => ((g.v x).s i).start ≤ P.length+111*a.length
  by_cases ex : S.Nonempty
  · let j := S.max' ex
    obtain ⟨on,less⟩ := Finset.mem_filter.mp (S.max'_mem ex)
    refine ⟨j,?_,?_⟩
    · intro i hit ij
      have le : ((g.v x).s i).start ≤ ((g.v x).s j).start := by
        rcases ij.eq_or_lt with rfl|lt
        · exact le_rfl
        exact ((g.valid x).lt _ _ (mem_active.mp hit).1 (mem_active.mp on).1 lt).le
      have := h.gap count hit (le.trans less)
      have := (h.strip ((g.valid x).bar _ (mem_active.mp hit).1)).1
      omega
    intro i hit ji
    by_contra! bad
    exact ji.not_ge (S.le_max' i (Finset.mem_filter.mpr ⟨hit,bad⟩))
  refine ⟨0,?_,?_⟩
  · intro i hit lo
    have := (mem_active.mp hit).1.1
    omega
  intro i hit _
  by_contra! bad
  exact ex ⟨i,Finset.mem_filter.mpr ⟨hit,bad⟩⟩

theorem copy (count : (g.unmarkedActive x).card ≤ 2) :
    ∃ j l w s, ClearCopy O (g.v x) (active N x) j l w s ∧
      P.length+62*a.length ≤ l ∧ l ≤ P.length+65*a.length ∧
      P.length+109*a.length ≤ l+w ∧ l+w ≤ P.length+111*a.length := by
  obtain ⟨j,left,right⟩ := h.split_gap count
  obtain ⟨u,l,gate,low,high,_⟩ := h.gate hn (P.length+60*a.length) (by omega) (by omega)
  obtain ⟨v,t,other,lo,hi⟩ := h.endgate hn
  have := gate.bounds.1
  have := other.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=j) (c:=l) (w:=v-l)
    (by omega) (by omega) (fun i hit ij => ⟨u,gate,by have := left i hit ij;omega⟩)
    (fun i hit ji => ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤v)];exact other,
        by have := right i hit ji;omega⟩)
  exact ⟨j,l,v-l,s,cp,by omega,by omega,by omega,by omega⟩
end QuietSpan
end Burnside253.Paths.WindowTurn
