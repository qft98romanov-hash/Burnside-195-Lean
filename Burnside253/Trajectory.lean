-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SweepWords
import Burnside253.Tables

/-! A path from the all-zero word to the chosen word, installing bits
from right to left. Only one neighbour can differ from either endpoint
at each comparison. -/

namespace Burnside253.Sweep
open Descending (Chain State live site)
open Relation
variable {A : Chain} {n : ℤ} {x y : State}

/-- The input has width H+42, the chosen state has width H+22.
Throughout the path the unprocessed prefix stays below H+63 and
the processed suffix below H+43. -/
theorem mix_output (g : Descending.Good A n) (hx : Width A n 84 x) (hy : Width A n 44 y)
    (k : ℕ) : Width A n 126 (mix x y k) := by
  intro i hi
  rcases le_or_gt i k with h | h
  · have hb := hx i hi
    unfold bound at hb ⊢
    unfold len at hb
    rw [mixed_left h,add_mul]
    rw [add_mul] at hb
    have := (g.table i hi true).col (x (i-1)) (x i) (mix x y k (i+1)) (x (i+1))
    omega
  · have hb := hy i hi
    suffices hs : bound A n 86 (mix x y k) i from hs.mono (by decide)
    unfold bound at hb ⊢
    unfold len at hb
    rw [mixed_right h,add_mul]
    rw [add_mul] at hb
    have := (g.table i hi true).row (mix x y k (i-1)) (y (i-1)) (y i) (y (i+1))
    omega

theorem output_width (g : Descending.Good A n) : Width A n 44 (Incoming.solve A n) := by
  intro i hi
  have valid : Incoming.Valid A n := ⟨g⟩
  unfold bound len
  rw [add_mul]
  exact (valid.output hi).1.le

/-- All table flips along this interpolation have source measure ≥31. -/
theorem selector_path (g : Descending.Good A n) (initial : Width A n 84 (fun _ => false))
    (large : ∀ i, live A i → 47 * (site A i true).p ≤ len A (fun _ => false) i) :
    ReflTransGen (Edge A 52 (Width A n 126)) (fun _ => false) (Incoming.solve A n) := by
  apply walk (fun _ hi => (Incoming.outside hi n).symm)
    (fun k _ => mix_output g initial (output_width g) k)
  intro i hi _
  rw [mix_here]
  have hb := large i hi
  dsimp only [len] at hb
  have := (g.table i hi true).col false false false (Incoming.solve A n (i+1))
  omega

end Burnside253.Sweep

namespace Burnside253.Paths.ChartWords
open BurnsideOdd BurnsideOdd.Ind
open Descending (Chain State live site)
open Sweep (Width len)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {hn : 229 ≤ n}

/-- A table path in the strip of offset 126 can be read as a word
path in any strip containing it. Full turns are invoked only at
sources of width at most n. -/
theorem read_path (h : ChartWords T D A w hn) {x y : State} {q : ℕ} (hq : 126 ≤ q)
    (p : Relation.ReflTransGen (Sweep.Edge A 52 (Width A n 126)) x y) :
    Connected T D q (w x) (w y) := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih =>
    exact .trans _ _ _ ih (.rel _ _
      ⟨h.fit _ q (by omega) (e.1.mono (by omega)),
        h.fit _ q (by omega) (e.2.1.mono (by omega)),
        h.turn _ _ (e.1.mono (by omega)) (flip_mono (by decide) e.2.2)⟩)

/-- Trajectory clause of Paths.Laws for a single chart. -/
theorem trajectory (h : ChartWords T D A w hn)
    (initial : Width A n 84 (fun _ => false))
    (large : ∀ i, live A i → 47 * (site A i true).p ≤ len A (fun _ => false) i) :
    Connected T D (n-40) (w (fun _ => false)) (w (Incoming.solve A n)) :=
  h.read_path (by omega) (Sweep.selector_path h.good initial large)

end Burnside253.Paths.ChartWords

