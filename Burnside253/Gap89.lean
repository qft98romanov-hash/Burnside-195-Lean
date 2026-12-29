-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GapNear

/-! The two last costs in a gap cannot both be paid in full by a
47-period reading with an overlap of at least two periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {O A B : Config m} {M K : Span} {x : State}

namespace Cut49
variable (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O) (mix : PairMix T)


open Marked
theorem far {s t : Finset ℕ}
    (va : Valid T hn N p s A) (vb : Valid T hn N p t B)
    (e : Step T D hn N p i A B) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (fresh : i ∉ s) (away : i ≠ j ∧ i ≠ j+1)
    (gap : Gap N B j M) (rich : Marked (nextRoots T hn) B.w r M 87) :
    ∃ K, Gap N A j K ∧ Marked (nextRoots T hn) A.w r K 87 := by
  have bar := rich.bar (by decide)
  have big : 47*r ≤ M.width := by have := rich.width; omega
  rcases lt_or_ge j i with ji|ij
  · have lt := gap.right i hi ji
    obtain ⟨K,old,same,early,gain,full⟩ := pull sel e.side bar lt big
    have before := old_gap_left va.toOrdered e hi gap ji same early
    refine ⟨K,before,?_⟩
    have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
    exact fixed sel e.side (va.bar _ hj) old bar
      (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
      (va.reserve.right_guard va.toOrdered hj hi fresh (by have := hj.1;omega)) same full rich
  · have right := (GapShield.reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij)
    obtain ⟨L,back,same,early,gain,full⟩ :=
      pull sel (e.side.mirror sel) (bar.mirror sel) right big
    let K := L.reflect A.w.length
    have old : Bar (nextRoots T hn) A.w r K := by
      have rev := back.mirror sel
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect A.w.length = L := by
      have bound := back.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have before := old_gap_right va.toOrdered vb.toOrdered e hi gap ij old bar (by rw [rev];exact same)
      (by rw [rev];exact early)
    refine ⟨K,before,?_⟩
    apply unmirror old (by omega)
    rw [rev]
    have z := rich.mirror (by omega) (bar.mirror sel)
    have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
    have first := (GapShield.reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
    rw [rev] at first
    have second := (GapShield.reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
      (va.lt _ _ hi hj (Nat.lt_succ_self _))
    exact fixed (K:=L) (M:=M.reflect B.w.length) sel (e.side.mirror sel)
      ((va.bar _ hj).mirror sel)
      back (bar.mirror sel) first second (by
        rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
        exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
          (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same full z

end Cut49

theorem Cube.no89 (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 87) : False := by
  by_cases existsFar : ∃ i ∈ active N x, i ≠ j ∧ i ≠ j+1
  · obtain ⟨i,mi,away⟩ := existsFar
    obtain ⟨hi,bit⟩ := mem_active.mp mi
    have e := g.pair hi x
    rw [← bit,Function.update_eq_self] at e
    have fresh : i ∉ active N (Function.update x i false) := by simp
    obtain ⟨K,before,old⟩ := Cut49.far (g.valid _) (g.valid x) e g.rules.selected hi fresh away gap h
    exact Cube.no89 g ix mix (Function.update x i false) before old
  · apply Cut49.near g ix mix _ gap h
    intro i hi
    by_contra! bad
    exact existsFar ⟨i,hi,bad⟩
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mi

#print axioms Cube.no89
end Burnside253.Paths.Track
