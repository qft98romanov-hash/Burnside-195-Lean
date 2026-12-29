-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lower227Step
import Burnside253.TailChart
import Burnside253.GlueInverse
import Burnside253.ShiftSync
import Burnside253.SpliceFit

/-! # Splicing and the two cut tests at exponent 227

The splice takes place in strip 44. When seven-period splicing
is available at the previous rank, a solved word lies in strip 38.
Old normalization of a prefix then needs only strip 58. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X a : Wd m} {A : Chain}

theorem fixed_rev227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (hx : X ∈ Decided.fixedWords T) :
    invRev X ∈ Decided.fixedWords T := by
  have c : Computed T X X := hx
  have strip := (c.input (by omega)).inv
  obtain ⟨Y,b⟩ := (Computed.domain (by omega)).mpr strip
  have eq := c.reflection b rfl
  rw [eq] at b
  exact b

theorem ChartOf.rev_exists227 (c : ChartOf T X A) (hn : 195 ≤ n) :
    ∃ B, ChartOf T (invRev X) B := by
  obtain ⟨g,ix,h,tg⟩ := c
  have strip := (Computed.make g ix h tg).input (by omega)
  exact ChartOf.of_flexible (by omega) (strip.inv)


namespace Decided

theorem fixed_eq227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    fixedWords T = language227 hn T :=
  Set.ext (fun _ => (fixed227 hn ho hs hk).symm)

theorem fixed_spec227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    Basic T {carrier T (fixedWords T) with can := rule227 hn T} ∧
    (∀ X ∈ fixedWords T, Strip T (withRoots T) 44 X) ∧
    Powers T (fixedWords T) (n-72) := by
  refine ⟨?_,fun _ x => TailChart.fixed_strip (by omega) x,?_⟩
  · rw [fixed_eq227 hn ho hs hk]
    exact basic227 hn ho hs hk
  · rw [fixed_eq227 hn ho hs hk]
    exact powers227 hn ho hs hk

end Decided
end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

open Descending (Chain live)
open Incoming (EqualHead)
open Decided (fixedWords)
variable {A B C : Chain} {a L P Q R : Wd m} {u : ℕ}

theorem ChartOf.join_exists227
    (ha : NewFree T a) (h : 195 ≤ n)
    (hx : joinAt a 10 L R ∈ fixedWords T) (hy : joinAt a 10 P Q ∈ fixedWords T)
    (hu : 10 ≤ u) : ∃ C, ChartOf T (joinAt a u L Q) C := by
  have x := TailChart.fixed_strip (by omega) hx
  have y := TailChart.fixed_strip (by omega) hy
  have test (L R : Wd m) := splice_fit_iff (T:=T) (D:=withRoots T) (L:=L) (R:=R)
    (by omega : 1 ≤ n) rfl ha.1 ha.2.2 x.1 (List.infix_append _ _ _)
    (M:=3) (N:=10) le_rfl (by decide) (q:=n+44)
  apply ChartOf.of_band (by omega)
  exact widen (p:=44) (splice_fit_ends (T:=T) (D:=withRoots T) (by omega)
    rfl ha.1 ha.2.1 ha.2.2 x.1 y.1 ((test L R).mp x.2).1 ((test P Q).mp y.2).2 u hu) (by omega)

end Burnside253.Paths.Hub

