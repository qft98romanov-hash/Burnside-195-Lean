-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawExclude

/-! Raw edge of a clipped arm. At two whole cells the inner clip
can only come from the operand. At capacity it starts in the
penultimate cell and runs strictly past the inherited prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k c d s b e i j R N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m} {H : Grid}

/-- Positions of cells are output positions. An input mark originating
at output position e starts at position s + (e - c) in the operand. -/
structure RawClip (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (O X U : Wd m) (c s d b e : ℕ) (H : Grid) : Prop where
  noStart : ∀ l r, Marks.marked (nextRoots T one).family O l r →
    s ≤ l → l < U.length → False
  exclude : 2 ≤ H.whole c d → ∀ l r, Marks.marked (nextRoots T one).family O l r →
    l < U.length → r < U.length
  inner : 2 ≤ H.whole c d → e < d →
    ∃ r, Marks.marked (nextRoots T one).family X (s+(e-c)) r ∧
      U.length < r ∧ ArmReader T one X U
  quiet : ¬ArmReader T one X U → 2 ≤ H.whole c d → e=d
  two : ¬ArmReader T one X U → H.whole c d ≤ H.whole c b+2
  tightTwo : ¬ArmReader T one X U → H.whole c d = H.whole c b + 2 →
    ∀ l r, eitherMark (nextRoots T one) O X l r →
      r ≤ s+(H.lo (H.ends d-1)-c) ∨ s+(H.hi (H.ends d-1)-c) ≤ l
  tightFour : H.whole c d = H.whole c b + 4 →
    H.lo (H.ends d-2) < e ∧ e < H.hi (H.ends d-2) ∧ e ≤ H.lo (H.ends d-1) ∧
    ∃ r, Marks.marked (nextRoots T one).family X (s+(e-c)) r ∧
      U.length < r ∧ ArmReader T one X U

theorem ClipCount.raw {mark : CyclicMark T one W a P Q i}
    (count : ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length))
    (clips : ArmClips (nextRoots T one) O.w X F.length s d b e)
    (sl : GridSlice O.w Y.w F.length s R) (pre : U <+: X) (src : U <+: O.w)
    (fit : U.length = s+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (far : R=F.length+10*W.length ∨ Far T one O.w (s+(R-F.length))) :
    RawClip T one O.w X U F.length s d b e (mark.sheet F.length) := by
  have inner (two : 2 ≤ (mark.sheet F.length).whole F.length d) (inn : e < d) :
      ∃ r, Marks.marked (nextRoots T one).family X (s+(e-F.length)) r ∧
        U.length < r ∧ ArmReader T one X U := by
    have strict : F.length < e := by
      rcases clips.inn.1.eq_or_lt with h|lt
      · have := count.inner
        rw [←h] at this
        omega
      exact lt
    obtain ⟨u,v,mk,early,late⟩ := clips.right inn
    have exactStart : u = s+(e-F.length) :=
      le_antisymm early (le_of_not_gt (fun bad => strict.ne' (clips.late _ _ mk late bad)))
    subst u
    have before : s+(e-F.length) < U.length := by omega
    rcases mk with old|operand
    · have lt := count.exclude sl fit le st eq hw hi far two old before
      omega
    exact ⟨v,operand,sl.raw_reader pre src fit le st eq hi operand (Nat.le_add_right _ _)
      before (fit.le.trans late)⟩
  have quiet (no : ¬ArmReader T one X U)
      (two : 2 ≤ (mark.sheet F.length).whole F.length d) : e = d := by
    rcases clips.inn.2.eq_or_lt with h|lt
    · exact h
    obtain ⟨_,_,_,reader⟩ := inner two lt
    exact False.elim (no reader)
  refine ⟨fun _ _ => count.no_start sl fit le st eq hw hi far,
    fun h _ _ => count.exclude sl fit le st eq hw hi far h,
    inner,quiet,?_,?_,?_⟩
  · intro no
    by_cases two : 2 ≤ (mark.sheet F.length).whole F.length d
    · exact count.two (quiet no two)
    omega
  · intro no tight
    exact count.tightTwo (quiet no (by omega)) tight
  · intro tight
    obtain ⟨h₁,h₂,h₃,_⟩ := count.tightFour tight
    have ed : e < d := by
      rcases clips.inn.2.eq_or_lt with h|lt
      · have := count.two h
        omega
      exact lt
    exact ⟨h₁,h₂,h₃,inner (by omega) ed⟩

/-- The arm and its extension to the opposite visible limit are
measured from a common point, and retain the same old coordinate. -/
theorem GridSlice.raw_cut (sl : GridSlice X Z c s R) (lo : c ≤ d) (le : d ≤ R) :
    GridSlice X Z c s d :=
  ⟨lo,le.trans sl.bound,(Nat.add_le_add_left (Nat.sub_le_sub_right le c) _).trans sl.oldBound,
    fun t lt => sl.copy t (lt.trans_le (Nat.sub_le_sub_right le c))⟩

theorem Records.raw [Burnside253.Paths.Hub.Stable T] {p : ℕ → ℕ} {g : Cube T (withRoots T) one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ t, live A t → (entry A t).tie = g.priority listCode t)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : j ∈ active N (Incoming.solve A n)) (early : (O.s j).start ≤ s)
    (sl : GridSlice O.w Y.w F.length s R) (fit : U.length = s+(d-F.length))
    (lo : F.length ≤ d) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (far : R=F.length+10*W.length ∨ Far T one O.w (s+(R-F.length))) :
    ∃ b e, ArmClips (nextRoots T one) O.w X F.length s d b e ∧
      ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length) ∧
      RawClip T one O.w X U F.length s d b e (mark.sheet F.length) := by
  have stream : Stream32 T one W := by
    intro a root P pw pa long mark
    have := st root pw pa
    omega
  obtain ⟨b,e,clips,count⟩ := h.clipped ix tg fixed pre src on early (sl.raw_cut lo le)
    fit.ge stream eq le_rfl (le.trans hi) mark hw
  exact ⟨b,e,clips,count,count.raw clips sl pre src fit le st eq hw hi far⟩

end Burnside253.Paths.Track
