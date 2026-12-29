-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceStrong

/-! Split the set of activated sites at j, and compare the resulting
four old-rank classes. Cancelling left turns protects the suffix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N j i z c w s a b u v e : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Z Y C : Config m} {p : ℕ → ℕ} {x : State}
local notation "cv" => T.toTower.cls k

theorem Reach.clear_back {S : Finset ℕ} {Z : Config m}
    (h : Reach T D one N p O S Z) (rules : Rules T D one N p)
    (bound : b < Z.w.length)
    (left : ∀ i ∈ S, i ≤ j →
      ∃ t, ClearGate (nextRoots T one) (invRev Z.w) b t ∧ t ≤ Z.w.length-(Z.s i).stop) :
    ∃ C, Reach T D one N p O (S.filter (j < ·)) C ∧ b < C.w.length ∧
      SamePrefix (invRev Z.w) (invRev C.w) (b+1) := by
  by_cases any : ∃ i ∈ S, i ≤ j
  · obtain ⟨i,hi,le⟩ := any
    have ne : S.Nonempty := ⟨i,hi⟩
    let r := S.min' ne
    have hr : r ∈ S := S.min'_mem ne
    have rj : r ≤ j := le_trans (S.min'_le _ hi) le
    obtain ⟨A,ha,ed⟩ := h.pop rules hr
    obtain ⟨t,gate,early⟩ := left r hr rj
    obtain ⟨same,late⟩ := (ed.side.mirror rules.selected).clear_gate rules.selected gate early
    change b < A.w.length-(A.s r).stop at late
    have rest : ∀ m ∈ S.erase r, m ≤ j →
        ∃ t, ClearGate (nextRoots T one) (invRev A.w) b t ∧ t ≤ A.w.length-(A.s m).stop := by
      intro m hm mj
      have mem := Finset.mem_of_mem_erase hm
      have on := h.on _ mem
      have lt : r < m := lt_of_le_of_ne (S.min'_le _ mem) (Finset.mem_erase.mp hm).1.symm
      have back := ed.right m on lt
      obtain ⟨v,g,lo⟩ := left m mem mj
      have eq : A.w.length-(A.s m).stop = Z.w.length-(Z.s m).stop := Front.same back
      have copy := Front.take11 back (ha.valid.rightRoom on (Finset.notMem_erase _ _) lt)
      change (invRev A.w).take (A.w.length-(A.s m).stop+10*p m) =
        (invRev Z.w).take (Z.w.length-(Z.s m).stop+10*p m) at copy
      rw [←eq] at lo copy
      refine ⟨v,g.copy (c:=v) ?_ le_rfl ?_,lo⟩
      · intro j hj
        have small : j < A.w.length-(A.s m).stop+10*p m := by omega
        rw [←List.getElem?_take_of_lt small,←copy,List.getElem?_take_of_lt small]
      · rw [FreeGroup.invRev_length];omega
    obtain ⟨C,hc,bd,pre⟩ := clear_back ha rules (by omega : b < A.w.length) rest
    have eq : (S.erase r).filter (j < ·) = S.filter (j < ·) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_erase]
      grind
    rw [eq] at hc
    exact ⟨C,hc,bd,fun u hu => (same u hu).trans (pre u hu)⟩
  · have eq : S.filter (j < ·) = S := by
      ext i
      rw [Finset.mem_filter]
      exact ⟨And.left,fun hi => ⟨hi,lt_of_not_ge (fun le => any ⟨i,hi,le⟩)⟩⟩
    rw [eq]
    exact ⟨Z,h,bound,fun i hi => rfl⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hr

namespace Cube
variable (g : Cube T D one N p O)

theorem corr_agree (x y : State) (idx : i ≤ N)
    (bits : ∀ t, 0 < t → t ≤ i → x t = y t) : g.corr x (i+1) = g.corr y (i+1) := by
  induction i with
  | zero =>
    have same (a : State) : g.v (fromIndex a (0+1)) = g.v a := by
      apply g.agree
      intro t ht
      exact ite_eq_left ht.1
    unfold corr
    rw [same,same, mul_inv_cancel,mul_inv_cancel]
  | succ i ih =>
    have on : On N (i+1) := ⟨by omega,idx⟩
    have prev := ih (by omega) (fun t lo hi => bits t lo (by omega))
    have eq := g.corr_next x on
    rw [prev,bits (i+1) on.1 le_rfl,←g.corr_next y on] at eq
    exact mul_left_cancel eq

theorem class_balance (x : State) (hj : j ≤ N) :
    cv O.w = cv (g.v (fromIndex x (j+1))).w * (cv (g.v x).w)⁻¹ *
      cv (g.v (beforeIndex x j)).w := by
  have same : g.v (fromIndex (beforeIndex x j) (j+1)) = O := by
    refine Eq.trans ?_ g.start
    apply g.agree
    intro i _
    by_cases lo : i ≤ j
    · simp [fromIndex,zero,show ¬j+1 ≤ i by omega]
    · simp [fromIndex,beforeIndex,zero,lo]
  have eq := g.corr_agree x (beforeIndex x j) hj (fun t _ le => (ite_eq_left le).symm)
  unfold corr at eq
  rw [same] at eq
  calc
    _ = (cv (g.v (beforeIndex x j)).w * (cv O.w)⁻¹)⁻¹ * cv (g.v (beforeIndex x j)).w := by group
    _ = _ := by rw [←eq];group
end Cube
end Burnside253.Paths.Track
