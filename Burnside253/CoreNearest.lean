-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CoreGap
import Burnside253.NextBudgetCharge
import Burnside253.NextBudgetRestore

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain entry live silent)
open Square (Bar Span Rich)
variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem left_protected (site : InCut N M (g.v x) Y j t)
    (hi : On N i) (lo : i ≤ j)
    (last : ∀ a ∈ active N x, a ≤ j → a ≤ i) :
    g.w (Function.update x (i+1) false) i = g.w x i := by
  rcases lo.eq_or_lt with rfl|lt
  · exact c.short_front iy site hi
  have on : On N (i+1) := ⟨Nat.succ_pos _,lt.trans_le site.2.le⟩
  have off : x (i+1) = false :=
    Bool.eq_false_iff.mpr fun bit => (Nat.lt_succ_self _).not_ge
      (last _ (mem_active.mpr ⟨on,bit⟩) lt)
  rw [←off,Function.update_eq_self]

theorem right_protected (site : InCut N M (g.v x) Y j t)
    (hi : On N i) (lo : j < i)
    (first : ∀ a ∈ active N x, j < a → i ≤ a) :
    g.w (Function.update x (i-1) false) i = g.w x i := by
  rcases (show j+1 ≤ i from lo).eq_or_lt with e|lt
  · subst i
    exact c.short_back iy site hi
  have on : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
  have off : x (i-1) = false := Bool.eq_false_iff.mpr fun bit => by
    have := first _ (mem_active.mpr ⟨on,bit⟩) (by omega)
    omega
  rw [←off,Function.update_eq_self]

theorem nearest_left (site : InCut N M (g.v x) Y j t)
    (hit : i ∈ active N x) (lo : i ≤ j) :
    ∃ v, v ∈ active N x ∧ i ≤ v ∧ v ≤ j ∧
      g.w (Function.update x (v+1) false) v = g.w x v := by
  let s := (active N x).filter (fun v => v ≤ j)
  have mem : i ∈ s := Finset.mem_filter.mpr ⟨hit,lo⟩
  have ex : s.Nonempty := ⟨_,mem⟩
  have mx := Finset.mem_filter.mp (s.max'_mem ex)
  exact ⟨_,mx.1,s.le_max' _ mem,mx.2,c.left_protected iy site (mem_active.mp mx.1).1 mx.2
    (fun _ h le => s.le_max' _ (Finset.mem_filter.mpr ⟨h,le⟩))⟩

theorem nearest_right (site : InCut N M (g.v x) Y j t)
    (hit : i ∈ active N x) (lo : j < i) :
    ∃ v, v ∈ active N x ∧ v ≤ i ∧ j < v ∧
      g.w (Function.update x (v-1) false) v = g.w x v := by
  let s := (active N x).filter (fun v => j < v)
  have mem : i ∈ s := Finset.mem_filter.mpr ⟨hit,lo⟩
  have ex : s.Nonempty := ⟨_,mem⟩
  have mx := Finset.mem_filter.mp (s.min'_mem ex)
  exact ⟨_,mx.1,s.min'_le _ mem,mx.2,c.right_protected iy site (mem_active.mp mx.1).1 mx.2
    (fun _ h le => s.min'_le _ (Finset.mem_filter.mpr ⟨h,le⟩))⟩

end Contact
end Burnside253.Paths.Track

