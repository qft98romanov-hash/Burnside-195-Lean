-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OldHalves
import Burnside253.Global

/-! A second route to the theorem. The local hypothesis no longer asks for
the kernel criterion, IH9, or the relator tests, and checks IH11 only at
10 and 11. This is an interface, not a construction of its input. -/

namespace Burnside253
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
variable {m n k w : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)

structure Route (C : Chart m D.Can) (cap : ℕ := 62) : Prop where
  selected : D.Rel = Selection.nextRel T k
  definition_eq : ∀ W, D.can W = (C.eval W).val
  ok : ∀ Z, Core T D (T.can k Z) → C.ok Z
  old : ∀ Z, C.F Z = C.F (T.can k Z)
  turn : Anchored T D C
  sound : C.Sound (setData T D).toTower Subtype.val (k+1)
  reflect : C.Reflects Subtype.val
  output : ∀ q : D.Can, q.val ∈ T.Can k ∧ Fits (roots D n) (n+cap) q.val
  small : ∀ A ∈ T.Can k, Fits (roots D n) (n-104) A → (C.F A).val = A
  nonempty : ∀ A ∈ T.Can k, Fits (roots D n) (n+cap+40) A →
    (∃ X ∈ D.Can, ∃ U, U <:+: X ∧ A = T.can k U) → A ≠ [] →
    ∃ B, Readable C.ok B ∧ (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) B ∧ (C.F B).val ≠ []

structure Patch (C : Chart m D.Can) (w : ℕ) : Prop extends Route T D C where
  product : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n 10 0 (setData T D).Rel D.can (k+1) A B
  splice : ∀ a : Wd m, Primitive a → CycRed a →
    (∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j) →
    (∀ L₁ R₁ L₂ R₂ : Wd m,
      L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can →
      L₁ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can) ∧
    (∀ L R : Wd m, L ++ (List.replicate 10 a).flatten ++ R ∈ D.Can →
      L ++ (List.replicate 11 a).flatten ++ R ∈ D.Can)
  pre : ∀ A A₁ : Wd m, A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃
  rows : TwoRows (setData T D).toTower k (w+10)

variable {T D} {C : Chart m D.Can}

theorem Route.certify {cap : ℕ} (h : Route T D C cap) (hn : 208 ≤ n) (hs : Selection.UpTo T k) :
    Certificate T D C cap := by
  refine ⟨h.selected,h.definition_eq,all_checks T (by omega) D h.selected hs h.ok h.old h.turn,
    h.sound,h.reflect,h.output,?_,h.nonempty⟩
  intro A ha f
  refine ⟨?_,h.small A ha f⟩
  intro V hv
  have fit := subword_selected (q := n-104) T D (by omega) h.selected ha hv.isInfix (by omega) (f.infix hv.isInfix)
  exact h.ok V ⟨T.toTower.can_mem k le_rfl _,fit.mono (by omega)⟩

theorem Patch.input (h : Patch T D C w) (hn : 208 ≤ n) (hs : Selection.UpTo T k) :
    Step.Input T D w := by
  refine ⟨⟨(h.toRoute.certify hn hs).canonical (by omega),h.product,?_,h.pre⟩,h.rows⟩
  intro a _ _ _ _ ha hc fresh u v
  obtain ⟨cross,extend⟩ := h.splice a ha hc fresh
  exact splice10 D.Can a cross extend u v

def Patches (n w : ℕ) : Prop :=
  ∀ (k : ℕ) (T : TowerFull 2 n 10 0 ((k+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (k+1) → ∃ (D : RankData 2) (C : Chart 2 D.Can), Patch T D C w

theorem Patches.local_step (h : Patches n w) (hn : 208 ≤ n) : Local n w := by
  intro i U hs
  obtain ⟨D,C,p⟩ := h i U hs
  exact ⟨D,p.input hn hs⟩

theorem via_patches (hn : 208 ≤ n) (odd : n % 2 = 1) (h : Patches n ((n+83)/2)) :
    Infinite (Burnside 2 n) := odd_family (by omega) odd (h.local_step hn)

theorem via253 (h : Patches 253 168) : Infinite (Burnside 2 253) :=
  via_patches (by decide) (by decide) h

theorem via251 (h : Patches 251 167) : Infinite (Burnside 2 251) :=
  via_patches (by decide) (by decide) h

theorem via249 (h : Patches 249 166) : Infinite (Burnside 2 249) :=
  via_patches (by decide) (by decide) h

end Burnside253
