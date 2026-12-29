-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackReach
import Burnside253.TrackStep
import Burnside253.TrackBridge
import Burnside253.TrackCover

/-! The actual step, interchange, and independent variation of the
two ends of an intermediate reading. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
variable {s : Finset ℕ} {O X Y : Config m}

theorem interchange (ha : Valid T hn N p s A)
    (hb : Valid T hn N p (insert i s) B) (hc : Valid T hn N p (insert j s) C)
    (hx : Valid T hn N p (insert j (insert i s)) X)
    (hy : Valid T hn N p (insert i (insert j s)) Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j) : X = Y := by
  refine Step.join ha hx.toOrdered hy.toOrdered l r r' l' sel hi hj ni nj lt ?_
  intro t ht it tj ex ey
  exact (bridge_of_class ha hb hc hx hy l r r' l' sel hi hj ni nj ht it tj ex ey).2.1

theorem rules (sel : D.Rel = Selection.nextRel T k) : Rules T D hn N p := by
  refine ⟨sel,fun h hi ni => h.advance sel hi ni,?_,?_⟩
  · intro s A B C X Y i j ha hb hc hx hy l r r' l' hi hj ni nj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact interchange ha hb hc hx hy l r r' l' sel hi hj ni nj lt
    · exact (interchange ha hc hb hy hx r l l' r' sel hj hi nj ni gt).symm
  · intro s A B C X i j t ha hb hc hx l r r' l' hi hj ni nj ht it tj
    have hy : Valid T hn N p (insert i (insert j s)) X := by
      rw [Finset.insert_comm];exact hx
    have ex := (Step.outside ha l r r' l' sel hi hj ni nj (it.trans tj)).2.1
    exact (bridge_of_class ha hb hc hx hy l r r' l' sel hi hj ni nj ht it tj ex rfl).2.2

theorem Reach.coverage (h : Reach T D hn N p O s A) (sel : D.Rel = Selection.nextRel T k)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Coverage (nextRoots T hn) N s A := by
  induction h with
  | base _ => exact initial
  | turn past hi fresh va step ih => exact ih.next past.valid va step sel hi fresh

end Burnside253.Paths.Track
