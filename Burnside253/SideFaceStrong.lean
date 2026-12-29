-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceGlue
import Burnside253.VertexCorrection
import Burnside253.ClearCellsRigid

/-! The position of a guarded copy is fixed by either half-state.
The equalities involve lengths only and are stable under trimming. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N j i z c w s a b u v e : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Z Y C : Config m} {p : ℕ → ℕ} {x : State}

def beforeIndex (x : State) (j : ℕ) : State := fun i => if i ≤ j then x i else false

theorem active_beforeIndex (N j : ℕ) (x : State) :
    active N (beforeIndex x j) = (active N x).filter (· ≤ j) := by
  ext i
  by_cases h : i ≤ j <;> simp [beforeIndex,h]

theorem active_fromIndex (N j : ℕ) (x : State) :
    active N (fromIndex x (j+1)) = (active N x).filter (j < ·) := by
  ext i
  by_cases h : j < i <;> simp [fromIndex,h,show j+1 ≤ i ↔ j < i by omega]

structure StrongCopy (g : Cube T D one N p O) (x : State) (j c w s : ℕ) : Prop
    extends ClearCopy O (g.v x) (active N x) j c w s where
  shiftL : s + (g.v (beforeIndex x j)).w.length = c + O.w.length
  shiftR : s + (g.v x).w.length = c + (g.v (fromIndex x (j+1))).w.length

namespace StrongCopy
variable {g : Cube T D one N p O}

theorem trim (cp : StrongCopy g x j c w s) (lo : c ≤ a) (hi : a+b ≤ c+w) :
    StrongCopy g x j a b (s+(a-c)) :=
  ⟨cp.toClearCopy.trim lo hi,by have := cp.shiftL;omega,by have := cp.shiftR;omega⟩

/-- The face coordinate supplied by the single turn uses the same
translation as the guarded copy, even when they use different guards. -/
theorem left_face (cp : StrongCopy g x j c w s)
    (hz : z ∈ active N x)
    (first : ClearGate (nextRoots T one) (g.v x).w u v)
    (second : ClearGate (nextRoots T one) (g.v x).w b e)
    (left : ((g.v x).s z).stop ≤ u) (gap : v ≤ b)
    (right : ∀ i ∈ active N x, z < i → e ≤ ((g.v x).s i).start)
    (zj : z ≤ j) (last : ∀ i ∈ active N x, i ≤ j → i ≤ z) :
    ∃ f a π, LeftFace T one O (g.v x) z f a π (b+1) ∧ a < v ∧
      ExactFace T D one O (g.v x) (g.v (Cube.patch z false true false)) z (p z) f a π (b+1) ∧
      π + c = s + a := by
  obtain ⟨f,a,π,face,early,ex⟩ := g.left_face_exact hz first second left gap right
  refine ⟨f,a,π,face,early,ex,?_⟩
  obtain ⟨C,r,bound,_,keep,align,_⟩ :=
    g.face_suffix hz second (left.trans (first.bounds.1.le.trans gap)) right
  have same : C = g.v (beforeIndex x j) := by
    have eq : active N (beforeIndex x j) = (active N x).filter (· ≤ z) := by
      rw [active_beforeIndex]
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1,last _ h.1 h.2⟩,fun h => ⟨h.1,h.2.trans zj⟩⟩
    have l := g.reach (beforeIndex x j)
    rw [eq] at l
    exact r.unique g.rules l
  have shift := cp.shiftL
  rw [←same] at shift
  rw [keep] at align
  obtain ⟨f₀,c₀,cut,e₁,e₂,_⟩ := ex
  have su := congrArg List.length cut.suffix
  rw [List.length_drop,List.length_drop] at su
  have := first.bounds.1
  have safe := cut.bound
  have pos := cut.pos
  omega
end StrongCopy
end Burnside253.Paths.Track
