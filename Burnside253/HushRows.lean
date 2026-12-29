-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushGates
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

theorem pigeon (count : (g.unmarkedActive x).card ≤ 2)
    (one : i ∈ g.unmarkedActive x) (two : j ∈ g.unmarkedActive x)
    (three : t ∈ g.unmarkedActive x) (first : i<j) (last : j<t) : False := by
  have sub : ({i,j,t} : Finset ℕ) ⊆ g.unmarkedActive x := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact one
    · exact two
    exact three
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp;omega),
    Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
  omega

include h

theorem pick (count : (g.unmarkedActive x).card ≤ 2)
    (med : t ∈ active N x)
    (low : P.length+60*a.length ≤ ((g.v x).s t).start)
    (up : ((g.v x).s t).start < P.length+108*a.length) :
    ∃ i, i ∈ active N x ∧ P.length+50*a.length ≤ ((g.v x).s i).start ∧
      ((g.v x).s i).start < P.length+108*a.length ∧
      ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length+30*a.length := by
  have pos := h.root.1.length_pos
  have mt := h.unmarked med (by omega) (by omega)
  have order : ∀ j ∈ active N x, j<t → ((g.v x).s j).start < ((g.v x).s t).start :=
    fun j hit lt => (g.valid x).lt _ _ (mem_active.mp hit).1 (mem_active.mp med).1 lt
  by_cases prior : ∃ i ∈ active N x, i<t ∧ P.length+50*a.length ≤ ((g.v x).s i).start
  · obtain ⟨i,hit,lt,lo⟩ := prior
    have := order i hit lt
    refine ⟨i,hit,lo,by omega,?_⟩
    intro j act ji
    by_contra! late
    have := order j act (by omega)
    exact pigeon count (h.unmarked act (by omega) (by omega))
      (h.unmarked hit (by omega) (by omega)) mt ji lt
  have lock : g.w (Function.update x (t-1) false) t = g.w x t := by
    have on := (mem_active.mp med).1
    have p := on.1
    apply held_left on
    intro before
    have small : ((g.v x).s (t-1)).start < P.length+50*a.length :=
      lt_of_not_ge fun ge => prior ⟨_,before,by omega,ge⟩
    obtain ⟨u,v,gate,left,right,_⟩ := h.gate hn (P.length+53*a.length) (by omega) (by omega)
    have := h.strip ((g.valid x).bar _ (mem_active.mp before).1)
    exact ⟨u,v,gate,by omega,by omega⟩
  obtain ⟨after,late⟩ := h.jump med (by omega) (by omega) lock
  have := (g.valid x).lt _ _ (mem_active.mp med).1 (mem_active.mp after).1 (by omega)
  refine ⟨t,med,by omega,up,?_⟩
  intro j hit jt
  by_contra! gt
  have := order _ hit jt
  exact pigeon count (h.unmarked hit (by omega) (by omega)) mt
    (h.unmarked after (by omega) (by omega)) jt (by omega)

theorem after (count : (g.unmarkedActive x).card ≤ 2)
    (hit : i ∈ active N x) (hit' : i+1 ∈ active N x)
    (lo : P.length < ((g.v x).s i).start) (hi : ((g.v x).s (i+1)).start ≤ P.length+111*a.length) :
    ∀ j ∈ active N x, i+1<j → P.length+111*a.length < ((g.v x).s j).start := by
  intro j act lt
  by_contra! bad
  have := (g.valid x).lt _ _ (mem_active.mp hit).1 (mem_active.mp hit').1 (by omega)
  have := (g.valid x).lt _ _ (mem_active.mp hit').1 (mem_active.mp act).1 lt
  exact pigeon count (h.unmarked hit lo (by omega)) (h.unmarked hit' (by omega) hi)
    (h.unmarked act (by omega) bad) (by omega) lt
end HushSpan
end Burnside253.Paths.WindowTurn
