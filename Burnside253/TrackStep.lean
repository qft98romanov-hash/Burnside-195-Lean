-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerAdvance
import Burnside253.TrackStepBudget

/-! A new turn is available at every as yet unturned place of a
valid finite track. First choose its side. Then transport all the other
bars through that same side, with a zero budget beyond each neighbour. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)

variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {W : Wd m} {U : Span}

theorem Valid.advance_side {s : Finset ℕ} (h : Valid T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s)
    (ed : Square.Side T D (p i) A.w W (A.s i) U) :
    ∃ B, Valid T hn N p (insert i s) B ∧ Step T D hn N p i A B ∧ B.w = W ∧ B.s i = U := by
  have v : Valid227 T hn N p s A := ⟨h.toOrdered,h.can,h.reserve,Future.toEdge h.future⟩
  obtain ⟨B,hb,step,word,face⟩ := v.advance_side sel hi no ed
  exact ⟨B,h.after_step sel hi no step hb.toOrdered,step,word,face⟩

/-- Every available index can be turned, independently of the number
of bars, their periods, and the order of the previous turns. -/
theorem Valid.advance {s : Finset ℕ} (h : Valid T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s) :
    ∃ B, Valid T hn N p (insert i s) B ∧ Step T D hn N p i A B := by
  obtain ⟨W,U,ed⟩ := (h.bar i hi).turn sel h.can (h.turn_room hi no)
  obtain ⟨B,hb,step,_⟩ := h.advance_side sel hi no ed
  exact ⟨B,hb,step⟩

end Burnside253.Paths.Track
