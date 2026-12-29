-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearSmall

/-! A whole range assigned to one cut in the active list. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


def Corridor (Y : Config m) (S : Finset ℕ) (j a b : ℕ) : Prop :=
  (∀ i ∈ S, i ≤ j → (Y.s i).start < a) ∧
  (∀ i ∈ S, j < i → b < (Y.s i).start)

theorem Corridor.sub {S : Finset ℕ} (h : Corridor Y S j a b)
    (left : a ≤ c) (right : r ≤ b) : Corridor Y S j c r :=
  ⟨fun i hi e => (h.1 i hi e).trans_le left, fun i hi e => right.trans_lt (h.2 i hi e)⟩

theorem Corridor.move {S : Finset ℕ} (h : Corridor Y S j a b)
    (same : ∀ i ∈ S, i ≤ j ↔ i ≤ r) : Corridor Y S r a b :=
  ⟨fun i hi e => h.1 i hi ((same i hi).mpr e),
    fun i hi e => h.2 i hi (by have := same i hi;omega)⟩

namespace Cube
variable (g : Cube T D one N p O)

theorem corridor_front (bar : Bar (nextRoots T one) (g.v x).w d ⟨a,B⟩)
    (gap : Corridor (g.v x) (active N x) j a a) (big : Marked (nextRoots T one) (g.v x).w d ⟨a,B⟩ 30) (src : j ∈ active N x) :
    (g.v (Function.update x (j+1) false)).s j = (g.v x).s j := by
  have hj := (mem_active.mp src).1
  by_cases h : j+1 ∈ active N x
  · obtain ⟨on,yes⟩ := mem_active.mp h
    have e := g.pair on x
    rw [← yes,Function.update_eq_self] at e
    have old := (g.valid (Function.update x (j+1) false)).bar _ hj
    have copy := (GapShield.protected_marked g.rules.selected e.side bar
      ((g.valid x).bar _ hj) (gap.1 _ src le_rfl) (gap.2 _ h (by omega)) big).1
    exact (old.inject copy (e.left _ hj (by omega)).same).1
  · have eq : g.v (Function.update x (j+1) false) = g.v x := by
      apply g.agree
      intro i hi
      by_cases a : i = j+1
      · subst i
        rw [Function.update_self]
        cases b : x (j+1)
        · rfl
        exact (h (mem_active.mpr ⟨hi,b⟩)).elim
      rw [Function.update_of_ne a]
    rw [eq]

/-- Coordinates from the right endpoint are equally stable. -/
theorem corridor_back (bar : Bar (nextRoots T one) (g.v x).w d ⟨a,B⟩)
    (gap : Corridor (g.v x) (active N x) j a a) (big : Marked (nextRoots T one) (g.v x).w d ⟨a,B⟩ 30) (src : j+1 ∈ active N x) :
    ((g.v (Function.update x j false)).s (j+1)).reflect
      (g.v (Function.update x j false)).w.length =
    ((g.v x).s (j+1)).reflect (g.v x).w.length := by
  have hj := (mem_active.mp src).1
  by_cases h : j ∈ active N x
  · obtain ⟨on,yes⟩ := mem_active.mp h
    have e := g.pair on x
    rw [← yes,Function.update_eq_self] at e
    have old := ((g.valid (Function.update x j false)).bar _ hj).mirror g.rules.selected
    have now := (g.valid x).bar _ hj
    have turned := (g.valid x).bar _ on
    have first := (GapShield.reflect_lt bar now).mpr (gap.2 _ src (by omega))
    have last := (GapShield.reflect_lt turned bar).mpr (gap.1 _ h le_rfl)
    have copy := (GapShield.protected_marked g.rules.selected (e.side.mirror g.rules.selected)
      (bar.mirror g.rules.selected) (now.mirror g.rules.selected) first last
      (big.mirror (by decide) (bar.mirror g.rules.selected))).1
    exact (old.inject copy (Front.same (e.right _ hj (by omega)))).1
  · have eq : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro i hi
      by_cases a : i = j
      · subst i
        rw [Function.update_self]
        cases b : x j
        · rfl
        exact (h (mem_active.mpr ⟨hi,b⟩)).elim
      rw [Function.update_of_ne a]
    rw [eq]

end Cube
end Burnside253.Paths.Track
