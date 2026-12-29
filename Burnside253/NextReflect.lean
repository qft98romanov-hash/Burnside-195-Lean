-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lower227Step
import Burnside253.Lower227Join

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X a : Wd m} {A : Chain}

theorem fixed_rev146 [Burnside253.Paths.Hub.Stable T] (hn : 144 ≤ n) (hx : X ∈ Decided.fixedWords T) :
    invRev X ∈ Decided.fixedWords T := by
  have c : Computed T X X := hx
  have strip := (c.input (by omega)).inv
  obtain ⟨Y,b⟩ := (Computed.domain (by omega)).mpr strip
  have eq := c.reflection b rfl
  rw [eq] at b
  exact b

theorem ChartOf.rev_exists146 (c : ChartOf T X A) (hn : 144 ≤ n) :
    ∃ B, ChartOf T (invRev X) B := by
  obtain ⟨g,ix,h,tg⟩ := c
  have strip := (Computed.make g ix h tg).input (by omega)
  exact ChartOf.of_flexible (by omega) (strip.inv)


end Burnside253.Paths.Hub
