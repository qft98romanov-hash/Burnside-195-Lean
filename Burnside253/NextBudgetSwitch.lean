import Burnside253.Register49
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.RichGap
import Burnside253.Gap231Index

/-! The first inequality of the gap budget, with simultaneous reversal
of the long active endpoints. We keep the extra letters from strict coverage. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

/-- At the two ends of a gap we count an active endpoint only if
it is not separated from the target by a different output site. -/
def InCut (N M : ℕ) (W Y : Config m) (j t : ℕ) :=
  On M t ∧ Gap N W j (Y.s t)

open scoped Classical in
noncomputable def gapCharge (N M : ℕ) (W Y : Config m) (j t : ℕ) (s : Finset ℕ) : ℕ :=
  (if ∃ u, InCut N M W Y j u ∧ u < t then 0 else sideCount N s j) +
  (if ∃ v, InCut N M W Y j v ∧ t < v then 0 else sideCount N s (j+1))

theorem InCut.between {W : Config m} {F : Roots (Fin m × Bool)}
    (hu : InCut N M W Y j u) (hv : InCut N M W Y j v) (ord : Ordered F M q Y)
    (l : u ≤ t) (r : t ≤ v) : InCut N M W Y j t := by
  have ht : On M t := ⟨lt_of_lt_of_le hu.1.1 l,r.trans hv.1.2⟩
  refine ⟨ht,hu.2.le,?_,?_⟩
  · intro i hi le
    rcases l.eq_or_lt with rfl|lt
    · exact hu.2.left _ hi le
    exact (hu.2.left _ hi le).trans (ord.lt _ _ hu.1 ht lt)
  · intro i hi gt
    rcases r.eq_or_lt with rfl|lt
    · exact hv.2.right _ hi gt
    exact (ord.lt _ _ ht hv.1 lt).trans (hv.2.right _ hi gt)

theorem InCut.missing {W : Config m} (h : InCut N M W Y j t) :
    Missing N M W Y t := by
  refine ⟨h.1,?_⟩
  intro i pair
  rcases le_or_gt i j with le|gt
  · exact (h.2.left _ pair.1 le).ne pair.2.2
  exact (h.2.right _ pair.1 gt).ne pair.2.2.symm

theorem InCut.unturned {W : Config m} (h : InCut N M W Y j t)
    (bits : MatchBits N M W Y a b) : t ∉ active M b := by
  intro act
  obtain ⟨i,hit⟩ := bits.2.2 t h.1 (mem_active.mp act).2
  exact h.missing.2 _ hit

/-- Active images which have fallen below the threshold of the output list. -/
def Cube.shortActive (g : Cube T D hn N p O) (x : State) :=
  (active N x).filter fun i => g.w x i < 51*p i

theorem Cube.mem_shortActive :
    i ∈ g.shortActive x ↔ (On N i ∧ x i = true) ∧ g.w x i < 51*p i := by
  simp [Cube.shortActive]

open scoped Classical in
noncomputable def Cube.unmarkedActive (g : Cube T D hn N p O) (x : State) :=
  (active N x).filter fun i => ¬Square.Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i)

theorem Cube.mem_unmarkedActive :
    i ∈ g.unmarkedActive x ↔ (On N i ∧ x i = true) ∧
      ¬Square.Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) := by
  simp [Cube.unmarkedActive]

theorem Cube.unmarked_short : g.unmarkedActive x ⊆ g.shortActive x := by
  intro i hi
  obtain ⟨a,b⟩ := Cube.mem_unmarkedActive.mp hi
  exact Cube.mem_shortActive.mpr ⟨a,lt_of_not_ge (fun h => b (rich_iff_mark.mpr (Marked.of_long ((g.valid x).bar _ a.1) (by unfold Cube.w at h;omega))))⟩


open scoped Classical in
noncomputable def Cube.unseen (g : Cube T D hn N p O) (x : State) (M : ℕ) (Y : Config m) :=
  (active N x).filter fun i => ∀ v, ¬MatchSites N M (g.v x) Y i v

theorem Cube.mem_unseen :
    i ∈ g.unseen x M Y ↔ (On N i ∧ x i = true) ∧ ∀ v, ¬MatchSites N M (g.v x) Y i v := by
  simp [Cube.unseen]

namespace Contact
variable (c : Contact g f x)
include c

theorem unseen_short (iy : Index (nextRoots T hn) M q Y) :
    g.unseen x M Y ⊆ g.shortActive x := by
  intro i mem
  obtain ⟨act,absent⟩ := Cube.mem_unseen.mp mem
  refine Cube.mem_shortActive.mpr ⟨act,lt_of_not_ge fun big => ?_⟩
  have bar := (g.valid x).bar i act.1
  rw [c.word] at bar
  have full := Marked.of_long (j:=50) bar big
  obtain ⟨v,hv,e,_⟩ := iy.essential (rich_iff_mark.mpr (full.weaken (d:=3))) (.inl full)
  exact absent v ⟨act.1,hv,congrArg Span.start e.symm⟩

/-- Reverse all long active images in the prescribed region. -/
theorem retract_active (_iy : Index (nextRoots T hn) M q Y) (region : ℕ → Prop) :
    ∃ a b : State, MatchBits N M (g.v x) Y a b ∧
      (∀ v, b v = true ↔ ∃ i, MatchSites N M (g.v x) Y i v ∧ region i ∧ x i = true) ∧
      (∀ i, region i → (i ∈ active N (renameBits x a) ↔ i ∈ g.unseen x M Y)) := by
  classical
  let R := MatchSites N M (g.v x) Y
  let b : State := fun v => decide (∃ i, R i v ∧ region i ∧ x i = true)
  have crit v : b v = true ↔ ∃ i, R i v ∧ region i ∧ x i = true := decide_eq_true_iff
  obtain ⟨a,bits⟩ := MatchBits.of_right (A:=g.v x) (N:=N) (b:=b) f.pin_start
    (fun v _ bit => by obtain ⟨i,h,_⟩ := (crit _).mp bit; exact ⟨_,h⟩)
  refine ⟨a,b,bits,crit,?_⟩
  intro i hi
  rw [mem_active,Cube.mem_unseen]
  by_cases on : On N i
  swap
  · simp [on]
  by_cases big : ∃ v, R i v
  · obtain ⟨v,pair⟩ := big
    have neg : ¬ (∀ v, ¬MatchSites N M (g.v x) Y i v) := fun no => no v pair
    have aeq : a i = x i := by
      rw [bits.1 i v pair]
      apply Bool.eq_iff_iff.mpr
      rw [crit]
      constructor
      · rintro ⟨i',h,_,e⟩
        rw [MatchSites.left_unique pair h (g.valid x).toOrdered,e]
      exact fun h => ⟨i,pair,hi,h⟩
    simp [renameBits,aeq,neg]
    intro _; cases x i <;> rfl
  · have aeq : a i = false := by
      cases b' : a i
      · rfl
      obtain ⟨v,h⟩ := bits.2.1 _ on b'
      exact False.elim (big ⟨v,h⟩)
    have no : ∀ v, ¬MatchSites N M (g.v x) Y i v := fun v h => big ⟨v,h⟩
    simp [renameBits,aeq,no]
    intro _; cases x i <;> rfl

end Contact
end Burnside253.Paths.Track
