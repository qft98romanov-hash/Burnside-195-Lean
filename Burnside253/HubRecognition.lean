-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CubeFixed
import Burnside253.HubZero

/-! Membership can be tested on the full list of the given word,
without choosing any representatives at the next rank. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

open Descending (Chain live entry)
open Incoming (ZeroTest EqualHead)
variable {A B C : Chain}

inductive ChartOf (T : TowerFull m n 10 0 (k : ℕ∞)) : Wd m → Chain → Prop
  | make {N : ℕ} {p : ℕ → ℕ} {O : Config m} {hn : 1 ≤ n} {A : Chain}
      (g : Cube T (withRoots T) hn N p O)
      (ix : Index (nextRoots T hn) N p O) (h : Records g A)
      (tg : ∀ i, live A i → (entry A i).tie = g.priority listCode i) :
      ChartOf T O.w A

namespace ChartOf

theorem of_band (hn : 144 ≤ n) (hx : Strip T (withRoots T) (n-144) X) :
    ∃ A, ChartOf T X A := by
  obtain ⟨_,c⟩ := Computed.of_strip hn hx
  obtain ⟨g,ix,h,tg⟩ := c
  exact ⟨_,.make g ix h tg⟩

theorem of_flexible (hn : 144 ≤ n) (hx : Flexible T (by omega) X) :
    ∃ A, ChartOf T X A := by
  obtain ⟨_,c⟩ := (Computed.domain hn).mpr hx
  obtain ⟨g,ix,h,tg⟩ := c
  exact ⟨_,.make g ix h tg⟩

theorem of_fixed (mem : X ∈ Decided.fixedWords T) : ∃ A, ChartOf T X A := by
  have c : Computed T X X := mem
  have aux {U V} (d : Computed T U V) : ∃ A, ChartOf T U A := by
    obtain ⟨g,ix,h,tg⟩ := d
    exact ⟨_,.make g ix h tg⟩
  exact aux c

theorem membership [Burnside253.Paths.Hub.Stable T] (chart : ChartOf T X A) :
    X ∈ Decided.fixedWords T ↔ ZeroTest A n := by
  obtain ⟨g,ix,h,tg⟩ := chart
  have c := Computed.make g ix h tg
  rw [← Incoming.zero_iff]
  constructor
  · intro m
    have eq := c.functional (show Computed _ _ _ from m) rfl
    funext i
    by_cases hi : live A i
    · exact g.fixed_zero _ eq i (h.isOn.mp hi)
    · exact Incoming.outside hi n
  · intro s
    rw [s,g.start] at c
    exact c

/-- A local two-source splice test. It is permissible to use a
different source for each individual decision. -/
theorem transfer [Burnside253.Paths.Hub.Stable T] (a : ChartOf T X A) (b : ChartOf T Y B) (c : ChartOf T Z C)
    (hx : X ∈ Decided.fixedWords T) (hy : Y ∈ Decided.fixedWords T)
    (cover : ∀ i, live C i → (∃ j, EqualHead A C n j i) ∨ (∃ j, EqualHead B C n j i)) :
    Z ∈ Decided.fixedWords T := by
  apply c.membership.mpr
  intro i hi
  rcases cover i hi with ⟨j,e⟩|⟨j,e⟩
  · exact e.same.symm.trans (a.membership.mp hx j e.liveL)
  · exact e.same.symm.trans (b.membership.mp hy j e.liveL)

end ChartOf
end Burnside253.Paths.Hub
