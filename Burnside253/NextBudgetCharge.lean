-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextBudgetShort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Sharp estimates and disjointness for the short active endpoints.
There is no separate exceptional-site hypothesis in this cube interface. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x : State}


open scoped Classical in
noncomputable def gapEndpoints (N M : ℕ) (W Y : Config m) (j t : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (if (On N j ∧ j ∈ s) ∧ ¬∃ u, InCut N M W Y j u ∧ u < t then {j} else ∅) ∪
  (if (On N (j+1) ∧ j+1 ∈ s) ∧ ¬∃ v, InCut N M W Y j v ∧ t < v then {j+1} else ∅)

open scoped Classical in
noncomputable def charges (N M : ℕ) (W Y : Config m) (s : Finset ℕ) (t : ℕ) : Finset ℕ :=
  s.filter fun i => ∃ j, InCut N M W Y j t ∧ i ∈ gapEndpoints N M W Y j t s

open scoped Classical
variable {W : Config m} {s : Finset ℕ}

theorem gapEndpoints_mem :
    i ∈ gapEndpoints N M W Y j t s ↔
      (i = j ∧ (On N j ∧ j ∈ s) ∧ ¬∃ u, InCut N M W Y j u ∧ u < t) ∨
      (i = j+1 ∧ (On N (j+1) ∧ j+1 ∈ s) ∧ ¬∃ v, InCut N M W Y j v ∧ t < v) := by
  classical
  unfold gapEndpoints
  split_ifs <;> simp_all

theorem gapEndpoints_card :
    (gapEndpoints N M W Y j t s).card = gapCharge N M W Y j t s := by
  classical
  unfold gapEndpoints gapCharge sideCount
  by_cases a : ∃ u, InCut N M W Y j u ∧ u < t <;>
    by_cases b : ∃ v, InCut N M W Y j v ∧ t < v <;>
    simp only [a,b,not_true_eq_false,and_false,not_false_eq_true,and_true,↓reduceIte] <;>
    (try split_ifs) <;> simp [Finset.singleton_union]

theorem InCut.unique_gap (h : InCut N M W Y j t) (h' : InCut N M W Y i t) : j = i := by
  rcases lt_trichotomy j i with lt|eq|gt
  · have on : On N i := ⟨by omega,h'.2.le⟩
    exact ((h.2.right _ on lt).not_gt (h'.2.left _ on le_rfl)).elim
  · exact eq
  · have on : On N j := ⟨by omega,h.2.le⟩
    exact ((h'.2.right _ on gt).not_gt (h.2.left _ on le_rfl)).elim

theorem InCut.charges_eq (h : InCut N M W Y j t) (s : Finset ℕ) :
    charges N M W Y s t = gapEndpoints N M W Y j t s := by
  ext i
  rw [charges,Finset.mem_filter]
  constructor
  · rintro ⟨_,d,hd,mem⟩
    rwa [h.unique_gap hd]
  · intro mem
    refine ⟨?_,j,h,mem⟩
    rcases gapEndpoints_mem.mp mem with ⟨rfl,a,_⟩|⟨rfl,a,_⟩ <;> exact a.2

namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem short_front (h : InCut N M (g.v x) Y j t) (on : On N j) :
    g.w (Function.update x (j+1) false) j = g.w x j := by
  have bar := f.pin_start.bar _ h.1
  rw [←c.word] at bar
  exact congrArg Span.width (g.gap_front bar h.2 (by have := iy.width_lower h.1; omega) on)

theorem short_back (h : InCut N M (g.v x) Y j t) (on : On N (j+1)) :
    g.w (Function.update x (j+1-1) false) (j+1) = g.w x (j+1) := by
  have bar := f.pin_start.bar _ h.1
  rw [←c.word] at bar
  have e := congrArg Span.width (g.gap_back bar h.2 (by have := iy.width_lower h.1; omega) on)
  exact e

theorem charge_cost (hit : i ∈ charges N M (g.v x) Y (g.unseen x M Y) t) :
    30*p i + 2 ≤ g.w x i ∧ n*p i + 2 ≤ (O.s i).width + g.w x i + 41*p i ∧
      n*p i + 2 < (O.s i).width + 92*p i := by
  obtain ⟨mem,j,site,atEnd⟩ := Finset.mem_filter.mp hit
  apply g.endpoint_estimate (c.unseen_short iy mem)
  rcases gapEndpoints_mem.mp atEnd with ⟨rfl,a,_⟩|⟨rfl,a,_⟩
  · exact .inr (c.short_front iy site a.1)
  · exact .inl (c.short_back iy site a.1)

theorem charge_unique (h : i ∈ charges N M (g.v x) Y (g.unseen x M Y) t)
    (h' : i ∈ charges N M (g.v x) Y (g.unseen x M Y) u) : t = u := by
  obtain ⟨mem,j,s,a⟩ := Finset.mem_filter.mp h
  obtain ⟨_,k',s',b⟩ := Finset.mem_filter.mp h'
  obtain ⟨⟨on,bit⟩,lt⟩ := Cube.mem_shortActive.mp (c.unseen_short iy mem)
  rcases gapEndpoints_mem.mp a with ⟨eq,_,l⟩|⟨eq,_,l⟩ <;>
    rcases gapEndpoints_mem.mp b with ⟨eq',_,r⟩|⟨eq',_,r⟩
  · have same : j = k' := by omega
    rw [←same] at s' r
    exact le_antisymm (le_of_not_gt (fun h => l ⟨_,s',h⟩)) (le_of_not_gt (fun h => r ⟨_,s,h⟩))
  · subst j
    subst i
    exact (lt.not_ge (g.two_protected on bit (c.short_back iy s' on) (c.short_front iy s on))).elim
  · subst k'
    subst i
    exact (lt.not_ge (g.two_protected on bit (c.short_back iy s on) (c.short_front iy s' on))).elim
  · have same : j = k' := by omega
    rw [←same] at s' r
    exact le_antisymm (le_of_not_gt (fun h => r ⟨_,s,h⟩)) (le_of_not_gt (fun h => l ⟨_,s',h⟩))


end Contact
end Burnside253.Paths.Track
