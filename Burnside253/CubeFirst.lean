-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackCube
import Burnside253.TrackBridge

/-! Every turn strictly to the right of a fixed index preserves
the prefix through its first 30 periods. Only the immediate neighbour
can spend any of the initial marked interval. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O A : Config m} {s : Finset ℕ}

theorem Reach.first32 (h : Reach T D hn N p O s A) (hi : On N i)
    (past : ∀ j ∈ s, i < j) :
    (A.s i).start = (O.s i).start ∧ 27*p i ≤ (A.s i).width ∧
    A.w.take ((O.s i).start+27*p i) = O.w.take ((O.s i).start+27*p i) := by
  induction h with
  | base valid =>
    have low := valid.low _ hi
    simp [debt] at low
    exact ⟨rfl,by omega,rfl⟩
  | @turn s A B j prev hj fresh valid move ih =>
    have lt := past j (Finset.mem_insert_self j s)
    have keep := move.left i hi lt
    have earlier : ∀ t ∈ s, i < t := fun t ht => past t (Finset.mem_insert_of_mem ht)
    obtain ⟨st,wide,pref⟩ := ih earlier
    have wide' : 27*p i ≤ (B.s i).width := by
      have no : i-1 ∉ insert j s := fun h => by have := past _ h;omega
      by_cases pos : 0 < i
      · have ok := valid.beside hi no (Or.inr (show i-1+1=i by omega))
        exact ok
      exact (pos hi.1).elim
    have bound : (O.s i).start+27*p i ≤ (A.s i).stop - ((A.s i).width-(B.s i).width) := by
      unfold Square.Span.stop
      omega
    have stable := congrArg (List.take ((O.s i).start+27*p i))
      (Bridge.keep_actual (prev.valid.bar _ hi) (valid.bar _ hi) keep).symm
    simp only [List.take_take,Nat.min_eq_left bound] at stable
    exact ⟨keep.same.symm.trans st,wide',stable.trans pref⟩

namespace Cube
variable (g : Cube T D hn N p O)

theorem first32 (hi : On N i) (x : State) (past : ∀ j ∈ active N x, i < j) :
    ((g.v x).s i).start = (O.s i).start ∧ 27*p i ≤ g.w x i ∧
    (g.v x).w.take ((O.s i).start+27*p i) = O.w.take ((O.s i).start+27*p i) :=
  (g.reach x).first32 hi past

theorem fixed_prefix (hi : On N i) (x : State) (off : x i = false)
    (before : ∀ j, On N j → j < i → x j = false) :
    O.w.take (((g.v x).s i).start + 27*p i) =
      (g.v x).w.take (((g.v x).s i).start + 27*p i) := by
  have past : ∀ j ∈ active N x, i < j := by
    intro j hj
    obtain ⟨on,yes⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|eq|gt
    · rw [before j on lt] at yes
      contradiction
    · rw [eq,off] at yes
      contradiction
    · exact gt
  obtain ⟨st,_,pref⟩ := g.first32 hi x past
  rw [st,pref]

end Cube
end Burnside253.Paths.Track
