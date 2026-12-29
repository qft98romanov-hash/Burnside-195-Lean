-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearCells

/-! A rigid shift blocks both external images already at the first
and last cells. The guards in cells 1 and 7 (numbered from zero) leave
all five cells numbered 2 through 6, with their two outside letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State)
open FreeGroup (invRev)
variable {m n k N a b c d i j r s t u w q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {S : Finset ℕ} {F G W Z : Wd m}

namespace Cube
variable (g : Cube T D one N p O)

theorem rigid_gates (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T one) (W.rotate r))
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) :
    ∃ j a b c d s, j ≤ N ∧
      ClearGate (nextRoots T one) (g.v x).w a b ∧
      ClearGate (nextRoots T one) (g.v x).w c d ∧
      F.length+r+W.length ≤ a ∧ b ≤ F.length+r+2*W.length ∧
      F.length+r+7*W.length ≤ c ∧ d ≤ F.length+r+8*W.length ∧
      (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop < F.length+r+W.length) ∧
      (∀ i ∈ active N x, j < i → F.length+r+8*W.length < ((g.v x).s i).start) ∧
      ClearCopy O (g.v x) (active N x) j b (c-b) s := by
  have valid := g.valid x
  obtain ⟨j,hj,left,right⟩ := valid.toOrdered.window_split none
  have cells := nine_shifts F G W hp phase
  unfold ten at eq
  rw [←eq] at cells
  have len : (g.v x).w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,length_flatten_replicate]
  have early : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop < F.length+r+W.length := by
    intro i hi ij
    have on := (mem_active.mp hi).1
    obtain ⟨_,y,cy,_,run⟩ := valid.bar i on
    have start := left i on ij
    by_contra! bad
    exact cells.not_line rigid (i:=0) (by simp [shifts]) cy run.toReads
      (by simp only [Grid.lo,shifts];omega) (by simp only [Grid.hi,Grid.lo,shifts];omega)
  have late : ∀ i ∈ active N x, j < i → F.length+r+8*W.length < ((g.v x).s i).start := by
    intro i hi ji
    obtain ⟨_,y,cy,_,run⟩ := valid.bar i (mem_active.mp hi).1
    have stop := right i hi ji
    by_contra! bad
    exact cells.not_line rigid (i:=8) (by simp [shifts]) cy run.toReads bad
      (by simp only [Grid.hi,Grid.lo,shifts];omega)
  obtain ⟨u,a,cu,la,ha,ra⟩ := cells.pin rigid (i:=1) (by simp [shifts])
    (by simp only [Grid.hi,Grid.lo,shifts];omega)
  obtain ⟨v,c,cv,lc,hc,rc⟩ := cells.pin rigid (i:=7) (by simp [shifts])
    (by simp only [Grid.hi,Grid.lo,shifts];omega)
  simp only [Grid.hi,Grid.lo,shifts] at la ha lc hc
  let b := a+10*u.p
  let d := c+10*v.p
  have ab : ClearGate (nextRoots T one) (g.v x).w a b := ⟨u,cu,rfl,ra⟩
  have cd : ClearGate (nextRoots T one) (g.v x).w c d := ⟨v,cv,rfl,rc⟩
  have bt : b ≤ c := by unfold b;omega
  have bp := ab.bounds.1
  have de : d ≤ F.length+r+8*W.length := by unfold d;omega
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy (j:=j) (c:=b) (w:=c-b) g.rules
    (by omega) (by omega)
    (fun i hi ij => ⟨a,ab,by have := early i hi ij;omega⟩)
    (fun i hi ji => ⟨d,by rwa [Nat.add_sub_of_le bt],de.trans (late i hi ji).le⟩)
  exact ⟨j,a,b,c,d,s,hj,ab,cd,by omega,by unfold b;omega,lc,de,early,late,cp⟩

theorem clear_rigid (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T one) (W.rotate r))
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) :
    ∃ j s, j ≤ N ∧ ClearCopy O (g.v x) (active N x) j
      (F.length+r+2*W.length) (5*W.length) s := by
  obtain ⟨j,a,b,c,d,s,hj,_,_,_,lo,hi,_,_,_,cp⟩ := g.rigid_gates hp phase rigid eq none
  exact ⟨j,_,hj,cp.trim lo (by omega)⟩

end Cube
end Burnside253.Paths.Track
