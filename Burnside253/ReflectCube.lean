-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportRebase
import Burnside253.MarkMirror

/-! # Reflection of a whole cube of marked words

The complete input list fixes the reverse numbering and all periods.
After each turn the unaffected endpoints identify every other image,
including those too short to enter a new complete index. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State)
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {A B C E O Y : Config m} {p q : ℕ → ℕ}

structure Reflected (N : ℕ) (p q : ℕ → ℕ) (A B : Config m) : Prop where
  word : B.w = invRev A.w
  span : ∀ i, On N i → B.s (N+1-i) = (A.s i).reflect A.w.length
  period : ∀ i, On N i → q (N+1-i) = p i

theorem On.reverse (hi : On N i) : On N (N+1-i) := by
  unfold On at *;omega

namespace Reflected

theorem width (h : Reflected N p q A B) (hi : On N i) :
    (B.s (N+1-i)).width = (A.s i).width := by rw [h.span _ hi];rfl

theorem start (h : Reflected N p q A B) (hi : On N i) :
    (B.s (N+1-i)).start = A.w.length - (A.s i).stop := by rw [h.span _ hi];rfl

theorem stop (h : Reflected N p q A B) (hi : On N i)
    (fit : (A.s i).stop ≤ A.w.length) :
    (B.s (N+1-i)).stop = A.w.length - (A.s i).start := by
  rw [h.span _ hi,Span.end_refl fit]

theorem symm {F : Roots (Fin m × Bool)} (h : Reflected N p q A B)
    (ord : Ordered F N p A) : Reflected N q p B A := by
  refine ⟨by rw [h.word,FreeGroup.invRev_invRev],?_,?_⟩
  · intro j hj
    have e := h.span _ hj.reverse
    rw [show N+1-(N+1-j)=j by have := hj.2;omega] at e
    rw [e,h.word,FreeGroup.invRev_length,Span.refl_twice (ord.bar _ hj.reverse).bound]
  · intro j hj
    have e := h.period _ hj.reverse
    rw [show N+1-(N+1-j)=j by have := hj.2;omega] at e
    exact e.symm

theorem step (h : Reflected N p q A B) (sel : D.Rel = Selection.nextRel T k)
    (oi : Ordered (nextRoots T hn) N p A) (oc : Ordered (nextRoots T hn) N p C)
    (oe : Ordered (nextRoots T hn) N q E) (hi : On N i)
    (u : Step T D hn N p i A C) (v : Step T D hn N q (N+1-i) B E) :
    Reflected N p q C E := by
  have side := v.side
  rw [h.word,h.span _ hi,h.period _ hi] at side
  have rev := u.side.mirror sel
  have cls := multiplier rev side rfl rfl
  rw [mul_assoc,inv_mul_cancel,mul_one] at cls
  have w := Bridge.can_eq side.can rev.can cls
  refine ⟨w,?_,h.period⟩
  intro j hj
  have e := oe.bar _ hj.reverse
  rw [w] at e
  have c := (oc.bar _ hj).mirror sel
  have il := hi.2
  have jl := hj.2
  rcases lt_trichotomy j i with lt|rfl|gt
  · have b : B.w.length-(B.s (N+1-j)).stop = E.w.length-(E.s (N+1-j)).stop :=
      Front.same (v.right _ hj.reverse (by omega))
    have same := (u.left _ hj lt).same
    have ba := (oi.bar j hj).bound
    have bc := (oc.bar j hj).bound
    rw [h.word,h.stop hj ba,w,FreeGroup.invRev_length,FreeGroup.invRev_length] at b
    apply e.ends c
    rw [Span.end_refl bc,FreeGroup.invRev_length]
    unfold Span.stop at ba bc
    omega
  · exact (e.inject c (side.fixed_start rev sel rfl rfl)).1
  · have b := (v.left _ hj.reverse (by omega)).same
    rw [h.start hj] at b
    exact (e.inject c (b.symm.trans (Front.same (u.right _ hj gt)))).1

end Reflected

namespace Cube
variable (g : Cube T D hn N p O)

theorem reflect_from (f : Cube T D hn N q Y)
    (base : Reflected N p q O Y) {x y : State}
    (bits : ∀ i, On N i → y (N+1-i) = x i) :
    Reflected N p q (g.v x) (f.v y) := by
  by_cases h : ∃ i, i ∈ active N x
  · obtain ⟨i,mem⟩ := h
    obtain ⟨hi,xi⟩ := mem_active.mp mem
    have yi := (bits i hi).trans xi
    have eq : ∀ j, On N j →
        Function.update y (N+1-i) false (N+1-j) = Function.update x i false j := by
      intro j hj
      by_cases e : j = i
      · subst j; simp
      have ne : N+1-j ≠ N+1-i := by have := hi.2;have := hj.2;omega
      rw [Function.update_of_ne ne,Function.update_of_ne e,bits _ hj]
    have small := reflect_from f base eq
    have u := g.pair hi x
    have v := f.pair hi.reverse y
    rw [← xi,Function.update_eq_self] at u
    rw [← yi,Function.update_eq_self] at v
    exact small.step g.rules.selected (g.valid _).toOrdered (g.valid _).toOrdered
      (f.valid _).toOrdered hi u v
  · have a : ∀ i, On N i → x i = false := by
      intro i hi
      cases e : x i
      · rfl
      exact (h ⟨i,mem_active.mpr ⟨hi,e⟩⟩).elim
    have b : ∀ j, On N j → y j = false := by
      intro j hj
      have z := (bits _ hj.reverse).trans (a _ hj.reverse)
      rw [show N+1-(N+1-j) = j by have := hj.2;omega] at z
      exact z
    rw [g.agree (y:=zero) a,f.agree (y:=zero) b,g.start,f.start]
    exact base
termination_by (active N x).card
decreasing_by
  rw [active_minus]
  exact Finset.card_erase_lt_of_mem mem

theorem reflect_patch (f : Cube T D hn N q Y)
    (base : Reflected N p q O Y) (hi : On N i) (l b r : Bool) :
    Reflected N p q (g.v (patch i l b r)) (f.v (patch (N+1-i) r b l)) := by
  apply g.reflect_from f base
  intro j hj
  have pos := hi.1
  have ii := hi.2
  have jj := hj.2
  have e : N+1-j = N+1-i ↔ j = i := by omega
  have e₁ : N+1-j = N+1-i-1 ↔ j = i+1 := by omega
  have e₂ : N+1-j = N+1-i+1 ↔ j = i-1 := by omega
  simp only [patch,e,e₁,e₂]
  split_ifs <;> first | rfl | omega

theorem reflect_width (f : Cube T D hn N q Y)
    (base : Reflected N p q O Y) (hi : On N i) (l b r : Bool) :
    g.w (patch i l b r) i = f.w (patch (N+1-i) r b l) (N+1-i) :=
  ((g.reflect_patch f base hi l b r).width hi).symm

end Cube
end Burnside253.Paths.Track

