-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GapShield

/-! # A 31-period reading in a gap protects the two boundary marks

Remove the opposite boundary turn last. The intervening reading in
the output shields the mark being measured. Thus the width does not
change and the bound with one unspent neighbouring turn still applies. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open Descending (State)

variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}
    {x : State} {M : Span}

namespace Cube
variable (g : Cube T D hn N p O)

/-- Turning the right boundary off preserves the left mark exactly. -/
theorem gap_front_mark (bar : Bar (nextRoots T hn) (g.v x).w r M)
    (gap : Gap N (g.v x) j M) (big : Marked (nextRoots T hn) (g.v x).w r M 30) (hj : On N j) :
    (g.v (Function.update x (j+1) false)).s j = (g.v x).s j := by
  by_cases h : j+1 ∈ active N x
  · obtain ⟨on,yes⟩ := mem_active.mp h
    have e := g.pair on x
    rw [← yes,Function.update_eq_self] at e
    have old := (g.valid (Function.update x (j+1) false)).bar _ hj
    have copy := (GapShield.protected_marked g.rules.selected e.side bar
      ((g.valid x).bar _ hj) (gap.left _ hj le_rfl) (gap.right _ on (by omega)) big).1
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
theorem gap_back_mark (bar : Bar (nextRoots T hn) (g.v x).w r M)
    (gap : Gap N (g.v x) j M) (big : Marked (nextRoots T hn) (g.v x).w r M 30) (hj : On N (j+1)) :
    ((g.v (Function.update x j false)).s (j+1)).reflect
      (g.v (Function.update x j false)).w.length =
    ((g.v x).s (j+1)).reflect (g.v x).w.length := by
  by_cases h : j ∈ active N x
  · obtain ⟨on,yes⟩ := mem_active.mp h
    have e := g.pair on x
    rw [← yes,Function.update_eq_self] at e
    have old := ((g.valid (Function.update x j false)).bar _ hj).mirror g.rules.selected
    have now := (g.valid x).bar _ hj
    have turned := (g.valid x).bar _ on
    have first := (GapShield.reflect_lt bar now).mpr (gap.right _ hj (by omega))
    have last := (GapShield.reflect_lt turned bar).mpr (gap.left _ on le_rfl)
    have copy := (GapShield.protected_marked g.rules.selected (e.side.mirror g.rules.selected)
      (bar.mirror g.rules.selected) (now.mirror g.rules.selected) first last (big.mirror (by decide) (bar.mirror g.rules.selected))).1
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

theorem gap_front (bar : Bar (nextRoots T hn) (g.v x).w r M)
    (gap : Gap N (g.v x) j M) (big : 31*r ≤ M.width) (hj : On N j) :
    (g.v (Function.update x (j+1) false)).s j = (g.v x).s j := by
  exact g.gap_front_mark bar gap (Marked.of_long bar big) hj

theorem gap_back (bar : Bar (nextRoots T hn) (g.v x).w r M)
    (gap : Gap N (g.v x) j M) (big : 31*r ≤ M.width) (hj : On N (j+1)) :
    ((g.v (Function.update x j false)).s (j+1)).reflect
      (g.v (Function.update x j false)).w.length =
    ((g.v x).s (j+1)).reflect (g.v x).w.length := by
  exact g.gap_back_mark bar gap (Marked.of_long bar big) hj

end Cube
end Burnside253.Paths.Track

