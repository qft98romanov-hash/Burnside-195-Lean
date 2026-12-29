-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFace

/-! Keep the final site on the left, while cancelling all earlier ones.
The last eleven periods suffice to recover the right triangle side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N z b e : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Z Y : Config m} {p : ℕ → ℕ} {x : State}

/-- Move the last active site to the first step, without changing
the suffix coordinate of the stop or the last eleven periods. -/
theorem Reach.single_suffix {S : Finset ℕ} {C : Config m}
    (h : Reach T D one N p O S C) (rules : Rules T D one N p)
    (last : ∀ i ∈ S, i ≤ z) (hz : z ∈ S)
    (alone : Reach T D one N p O {z} Z) :
    Z.w.length - (Z.s z).stop = C.w.length - (C.s z).stop ∧
      (invRev Z.w).take (Z.w.length - (Z.s z).stop + 10*p z) =
      (invRev C.w).take (C.w.length - (C.s z).stop + 10*p z) := by
  by_cases any : ∃ i ∈ S, i < z
  · obtain ⟨i,hi,lt⟩ := any
    obtain ⟨A,ha,ed⟩ := h.pop rules hi
    obtain ⟨same,keep⟩ := single_suffix ha rules
      (fun j hj => last j (Finset.mem_of_mem_erase hj))
      (Finset.mem_erase.mpr ⟨lt.ne',hz⟩) alone
    have edge := ed.right z (h.on _ hz) lt
    have copy := Front.take11 edge (ha.valid.rightRoom (h.on _ hz) (Finset.notMem_erase _ _) lt)
    exact ⟨same.trans (Front.same edge),keep.trans copy⟩
  · have eq : S = {z} := by
      ext i
      rw [Finset.mem_singleton]
      exact ⟨fun hi => (last i hi).eq_or_lt.resolve_right (fun lt => any ⟨i,hi,lt⟩),
        by rintro rfl;exact hz⟩
    rw [eq] at h
    rw [h.unique rules alone]
    exact ⟨rfl,rfl⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

namespace Cube
variable (g : Cube T D one N p O)

theorem single_side (hz : On N z) :
    let Z := g.v (patch z false true false)
    Reach T D one N p O {z} Z ∧ Step T D one N p z O Z := by
  have eq : patch z false true false = Function.update zero z true := by
    funext i
    by_cases hi : i = z
    · simp [hi,patch]
    · simp [hi,patch,zero]
  dsimp only
  rw [eq]
  have reach := g.reach (Function.update zero z true)
  have ed := g.next (x:=zero) hz rfl
  rw [g.start] at ed
  rw [active_plus hz (by rfl),active_zero] at reach
  exact ⟨reach,ed⟩

/-- Keep a prefix through the first letter of the gate, then identify
the same suffix in the one-step word by the stop coordinate. -/
theorem face_suffix (hz : z ∈ active N x)
    (gate : ClearGate (nextRoots T one) (g.v x).w b e)
    (left : ((g.v x).s z).stop ≤ b)
    (right : ∀ i ∈ active N x, z < i → e ≤ ((g.v x).s i).start) :
    let Y := g.v x
    let Z := g.v (patch z false true false)
    ∃ C : Config m, Reach T D one N p O ((active N x).filter (· ≤ z)) C ∧
      b < C.w.length ∧ SamePrefix Y.w C.w (b+1) ∧ C.s z = Y.s z ∧
      Z.w.length - (Z.s z).stop = C.w.length - (C.s z).stop ∧
      (invRev Z.w).take (Z.w.length - (Z.s z).stop + 10*p z) =
      (invRev C.w).take (C.w.length - (C.s z).stop + 10*p z) := by
  have h := g.reach x
  have on := h.on _ hz
  have past : ∀ i ∈ active N x, i ≤ z → ((g.v x).s i).stop ≤ b := by
    intro i hi le
    rcases le.eq_or_lt with rfl|lt
    · exact left
    have oi := h.on _ hi
    exact ((h.valid.bar i oi).order (h.valid.bar z on)
      (h.valid.lt i z oi on lt)).le.trans left
  obtain ⟨C,r,bound,pre,keep,_⟩ := h.clear_right g.rules
    (gate.bounds.1.trans_le gate.bounds.2) past (fun i hi lt => ⟨e,gate,right i hi lt⟩)
  exact ⟨C,r,bound,pre,keep z hz le_rfl,r.single_suffix g.rules
    (fun _ hi => (Finset.mem_filter.mp hi).2)
    (Finset.mem_filter.mpr ⟨hz,le_rfl⟩) (g.single_side on).1⟩
end Cube
end Burnside253.Paths.Track
