-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearKeepGates

/-! Cancel the turns to the right of the interval, furthest first.
An intervening active image retains the entire remaining guard. For the
last cancellation its first letter is sufficient. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N i j a b c d s w t u B : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {O Z : Config m} {S : Finset ℕ} {p : ℕ → ℕ}

namespace Reach

theorem clear_right {S : Finset ℕ} {Z : Config m} (h : Reach T D hn N p O S Z) (rules : Rules T D hn N p)
    (bound : b < Z.w.length)
    (left : ∀ i ∈ S, i ≤ j → (Z.s i).stop ≤ b)
    (right : ∀ i ∈ S, j < i →
      ∃ t, ClearGate (nextRoots T hn) Z.w b t ∧ t ≤ (Z.s i).start) :
    ∃ Y, Reach T D hn N p O (S.filter (· ≤ j)) Y ∧
      b < Y.w.length ∧ SamePrefix Z.w Y.w (b+1) ∧
      (∀ i ∈ S, i ≤ j → Y.s i = Z.s i) ∧
      (∀ i ∈ S, j < i → b < (Y.s i).start) ∧
      ((∀ i ∈ S, i ≤ j) → Y = Z) := by
  by_cases any : ∃ i ∈ S, j < i
  · obtain ⟨i,hi,ji⟩ := any
    have ne : S.Nonempty := ⟨i,hi⟩
    let r := S.max' ne
    have hr : r ∈ S := S.max'_mem ne
    have jr : j < r := ji.trans_le (S.le_max' _ hi)
    obtain ⟨C,past,ed⟩ := h.pop rules hr
    have lt (a : ℕ) (ha : a ∈ S.erase r) : a < r :=
      lt_of_le_of_ne (S.le_max' _ (Finset.mem_of_mem_erase ha)) (Finset.mem_erase.mp ha).1
    obtain ⟨t,gate,endp⟩ := right r hr jr
    obtain ⟨same,early⟩ := ed.side.clear_gate rules.selected gate endp
    have bnd : b < C.w.length := by
      have k := (past.valid.bar r (h.on _ hr)).bound
      unfold Span.stop at k
      omega
    have keep (a : ℕ) (ha : a ∈ S) (aj : a ≤ j) : C.s a = Z.s a := by
      have on := h.on _ ha
      have bar := h.valid.bar a on
      have copy : Bar (nextRoots T hn) C.w (p a) (Z.s a) := by
        exact transport_bar bar same (Nat.lt_succ_of_le (left _ ha aj)) bnd
      exact ((past.valid.bar a on).inject copy (ed.left a on (by omega)).same).1
    have lft : ∀ a ∈ S.erase r, a ≤ j → (C.s a).stop ≤ b := by
      intro a ha aj
      have mem := Finset.mem_of_mem_erase ha
      rw [keep a mem aj]
      exact left _ mem aj
    have rgt : ∀ a ∈ S.erase r, j < a →
        ∃ t, ClearGate (nextRoots T hn) C.w b t ∧ t ≤ (C.s a).start := by
      intro a ha ja
      have on := past.on _ ha
      obtain ⟨v,g,le⟩ := right a (Finset.mem_of_mem_erase ha) ja
      have f := ed.left a on (lt _ ha)
      have e := f.take11 (past.valid.leftRoom on (Finset.notMem_erase _ _) (lt _ ha))
      rw [← f.same] at le e
      refine ⟨v,g.copy (c := v) ?_ le_rfl ?_,le⟩
      · intro l hl
        have small : l < (C.s a).start + 10*p a := by omega
        rw [← List.getElem?_take_of_lt small,← e,List.getElem?_take_of_lt small]
      · have k := (past.valid.bar a on).bound
        unfold Span.stop at k
        omega
    obtain ⟨Y,hy,bd,pre,kl,kr,last⟩ := clear_right past rules bnd lft rgt
    have eq : (S.erase r).filter (· ≤ j) = S.filter (· ≤ j) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_erase]
      grind
    rw [eq] at hy
    refine ⟨Y,hy,bd,fun l hl => (same _ hl).trans (pre _ hl),?_,?_,?_⟩
    · intro a ha aj
      exact (kl a (Finset.mem_erase.mpr ⟨by omega,ha⟩) aj).trans (keep a ha aj)
    · intro a ha ja
      by_cases ar : a = r
      · subst a
        by_cases more : ∃ a ∈ S.erase r, j < a
        · obtain ⟨a,ha,ja⟩ := more
          exact (kr _ ha ja).trans (hy.valid.lt _ _ (past.on _ ha) (h.on _ hr) (lt _ ha))
        · rw [last (fun a ha => Nat.le_of_not_gt (fun ja => more ⟨a,ha,ja⟩))]
          exact early
      exact kr _ (Finset.mem_erase.mpr ⟨ar,ha⟩) ja
    · exact fun eq => False.elim (jr.not_ge (eq r hr))
  · have eq : S.filter (· ≤ j) = S :=
      Finset.filter_true_of_mem (fun i hi => Nat.le_of_not_gt (fun lt => any ⟨i,hi,lt⟩))
    rw [eq]
    exact ⟨Z,h,bound,fun _ _ => rfl,fun _ _ _ => rfl,
      fun a ha ja => False.elim (any ⟨a,ha,ja⟩),fun _ => rfl⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hr

end Reach
end Burnside253.Paths.Track
