-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Action

namespace Burnside253.Action
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)

/-- All assertions about F on the right concern words with readable
prefixes or their representatives. There is no global kernel hypothesis. -/
structure Certificate (C : Chart m D.Can) (cap : ℕ := 62) : Prop where
  selected : D.Rel = Selection.nextRel T k
  definition_eq : ∀ W, D.can W = (C.eval W).val
  checks : C.Checks (setData T D).toTower (k+1)
  sound : C.Sound (setData T D).toTower Subtype.val (k+1)
  reflect : C.Reflects Subtype.val
  output : ∀ q : D.Can, q.val ∈ T.Can k ∧ Fits (roots D n) (n+cap) q.val
  small : ∀ A ∈ T.Can k, Fits (roots D n) (n-104) A →
    Readable C.ok A ∧ (C.F A).val = A
  nonempty : ∀ A ∈ T.Can k, Fits (roots D n) (n+cap+40) A →
    (∃ X ∈ D.Can, ∃ U, U <:+: X ∧ A = T.can k U) → A ≠ [] →
    ∃ B, Readable C.ok B ∧ (setData T D).toTower.cls (k+1) A = (setData T D).toTower.cls (k+1) B ∧ (C.F B).val ≠ []

variable {T D} {cap : ℕ} {C : Chart m D.Can}

theorem Certificate.choice (h : Certificate T D C cap) : LocalGeometry.Choice T D cap := by
  refine ⟨h.selected,?_,fun A ha => h.output ⟨A,ha⟩,?_,?_,?_,?_,?_⟩
  · intro W
    rw [h.definition_eq]
    exact (C.eval W).property
  · intro A ha
    rw [h.definition_eq, C.fixes (setData T D).toTower Subtype.val h.checks h.sound ⟨A,ha⟩]
  · intro A ha fit
    obtain ⟨r,e⟩ := h.small A ha fit
    rw [h.definition_eq,C.read _ r,e]
  · intro A
    rw [h.definition_eq,h.definition_eq]
    exact C.mirror (setData T D).toTower Subtype.val h.checks h.sound h.reflect A
  · intro A B
    rw [h.definition_eq,h.definition_eq]
    exact C.kernel (setData T D).toTower Subtype.val h.checks h.sound A B
  · intro A ha f shape ne
    obtain ⟨B,r,e,nb⟩ := h.nonempty A ha f shape ne
    rw [h.definition_eq,C.agree (setData T D).toTower h.checks e,C.read _ r]
    exact nb

theorem Certificate.canonical (h : Certificate T D C cap) (hn : 110 ≤ n) :
    Step.Canonical T D := LocalGeometry.canonical T D hn h.choice

end Burnside253.Action
