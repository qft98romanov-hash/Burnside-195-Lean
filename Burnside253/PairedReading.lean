-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairedEdges
import Burnside253.Sync

/-! Widths in original and rebased bit conventions. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

namespace Records
variable (h : Records g A)
include h

theorem read_at (hi : On N i) (a : State) : readAt A a i = (g.w a i : ℤ) :=
  h.length_at (h.isOn.mpr hi) a

theorem renamed (x : State) : live (Incoming.relabel A x) i ↔ On N i := by
  rw [live,Incoming.relabel_length,h.length];rfl

theorem read_shift (hi : On N i) (x a : State) :
    readAt (Incoming.relabel A x) a i = (g.w (renameBits x a) i : ℤ) := by
  rw [← h.read_at hi,readAt,relabel_entry ((h.renamed x).mpr hi)]
  rfl

theorem linear : linearly A := by
  intro i hi s
  simp only [h.reading _ hi]
  exact_mod_cast g.additive (h.isOn.mp hi) s

theorem linear_shift (x : State) : linearly (Incoming.relabel A x) := by
  intro i hi s
  have a := h.linear i (h.isOn.mpr ((h.renamed x).mp hi)) (swap (x i) s)
  rw [relabel_entry hi]
  cases l : x (i-1) <;> cases r : x (i+1) <;>
    simp only [relabelEntry,l,r,swap,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at a ⊢ <;> omega

theorem flat_change (hi : On N i) (x : State) (b l : Bool) :
    g.leftAt i b (swap (Descending.Mirror.mask A x i false) l) =
      g.leftAt i b (swap (x (i-1)) l) := by
  unfold Descending.Mirror.mask
  split
  · next silent =>
    have li := h.isOn.mpr hi
    have flat := silent.elim (h.ends li false) (fun a => a.1)
    have e : (entry A i).F false b false = (entry A i).F true b false := flat false b
    rw [h.reading _ li,h.reading _ li] at e
    have u := g.leftAt_diff hi b false true
    have eq : g.leftAt i b false = g.leftAt i b true := by split at u <;> omega
    cases l <;> cases x (i-1) <;> simp [swap,eq]
  · rfl


theorem delta (hi : On N i) (b l r : Bool) :
    g.leftAt i b l - g.leftAt i b false =
      if b then (entry A i).F l b r - (entry A i).F false b r
      else (entry A i).F false b r - (entry A i).F l b r := by
  have li := h.isOn.mpr hi
  have add := h.linear i li b
  rw [g.leftAt_diff hi,← h.reading _ li,← h.reading _ li]
  cases l <;> cases r <;> split <;> omega

theorem shifted_delta (hi : On N i) (x : State) (b l : Bool) :
    let v := fun t => g.leftAt i (swap (x i) b) (swap (Descending.Mirror.mask A x i false) t)
    let F := (entry (Incoming.relabel A x) i).F
    Cube.axis (x i) 0 (v l - v false) =
      if b then F l b false - F false b false else F false b false - F l b false := by
  dsimp only
  rw [h.flat_change hi,h.flat_change hi,relabel_entry ((h.renamed x).mpr hi)]
  have t := h.delta hi (swap (x i) b) (swap (x (i-1)) l) (swap (x (i+1)) false)
  have u := h.delta hi (swap (x i) b) (swap (x (i-1)) false) (swap (x (i+1)) false)
  cases bit : x i <;> cases b <;>
    simp only [Cube.axis,bit,swap,relabelEntry,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] at * <;> omega

end Records
end Burnside253.Paths.Track

