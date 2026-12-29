-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceSoft
import Burnside253.SideClip

/-! Longest initial and final intersections with either actual marking.
All endpoints of the arm and its clips are in output coordinates.
An old position corresponding to t in [c,d] is s+(t-c). -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k c d s b e i l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m}

structure ArmClips (D : Roots (Fin m × Bool)) (O X : Wd m) (c s d b e : ℕ) : Prop where
  out : c ≤ b ∧ b ≤ d
  inn : c ≤ e ∧ e ≤ d
  left : c < b → ∃ i j, eitherMark D O X i j ∧ i ≤ s ∧ s+(b-c) ≤ j
  right : e < d → ∃ i j, eitherMark D O X i j ∧ i ≤ s+(e-c) ∧ s+(d-c) ≤ j
  early : ∀ i j, eitherMark D O X i j → i ≤ s → s+(b-c) < j → b = d
  late : ∀ i j, eitherMark D O X i j → s+(d-c) ≤ j → i < s+(e-c) → e = c
  cover : b < e → ∀ i j, eitherMark D O X i j → j ≤ s+(b-c) ∨ s+(e-c) ≤ i

private theorem source_short {Z : Wd m} (sl : GridSlice Z Y.w c s d)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mk : Marks.marked (nextRoots T one).family Z l r) :
    l ≤ s ∨ s+(d-c) ≤ r := by
  obtain ⟨x,hit,rfl,rfl⟩ := mk
  have good := Marks.mem_iff.mp hit
  by_contra! inside
  have small := sl.short stream eq lo hi good.current good.run.toReads inside.1.le inside.2.le
  have big := good.long
  have := x.line.pos
  omega

private theorem widest (pred : ℕ → Prop) (n : ℕ) :
    ∃ l, l ≤ n ∧ (0 < l → pred l) ∧ ∀ k, k ≤ n → pred k → k ≤ l := by
  classical
  let l := Nat.findGreatest pred n
  refine ⟨l,Nat.findGreatest_le _,fun pos => Nat.findGreatest_of_ne_zero
    (P:=pred) (n:=n) rfl pos.ne',?_⟩
  intro k le ok
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P:=pred) bad le ok

theorem GridSlice.arm_clips (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length) :
    ∃ b e, ArmClips (nextRoots T one) O.w X c s d b e := by
  have cd := sl.order
  let mark := eitherMark (nextRoots T one) O.w X
  have both (i j : ℕ) (hit : mark i j) : i ≤ s ∨ s+(d-c) ≤ j := by
    rcases hit with m|m
    · exact source_short sl stream eq lo hi m
    exact source_short (sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src cd le_rfl fit)
      stream eq lo hi m
  obtain ⟨l,lh,ll,lm⟩ := widest (fun w => ∃ i j, mark i j ∧ i ≤ s ∧ s+w ≤ j) (d-c)
  obtain ⟨r,rh,rr,rm⟩ := widest
    (fun w => ∃ i j, mark i j ∧ i ≤ s+(d-c-w) ∧ s+(d-c) ≤ j) (d-c)
  have left (i j : ℕ) (hit : mark i j) (start : i ≤ s) (endp : s+l < j) :
      c+l = d := by
    by_contra h
    have := lm (l+1) (by clear ll rr;omega) ⟨i,j,hit,start,by clear ll rr;omega⟩
    omega
  have right (i j : ℕ) (hit : mark i j) (endp : s+(d-c) ≤ j)
      (start : i < s+(d-r-c)) : d-r=c := by
    by_contra h
    have := rm (r+1) (by clear ll rr;omega) ⟨i,j,hit,by clear ll rr;omega,endp⟩
    omega
  refine ⟨c+l,d-r,⟨by clear ll rr;omega,by clear ll rr;omega⟩,⟨by clear ll rr;omega,by clear ll rr;omega⟩,?_,?_,?_,right,?_⟩
  · intro pos
    rw [Nat.add_sub_cancel_left]
    exact ll (by omega)
  · intro pos
    rw [show d-r-c=d-c-r by omega]
    exact rr (by omega)
  · rw [Nat.add_sub_cancel_left]
    exact left
  · intro separate i j hit
    by_contra! bad
    rcases both _ _ hit with h|h
    · have := left _ _ hit h (by omega)
      omega
    · have := right _ _ hit h bad.2
      omega

end Burnside253.Paths.Track
