-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
import BurnsideOdd.ExtraLetter12

/-!
Local form of the rank construction. Adapted from BurnsideOdd.Induction,
Prop719, Prop719Act, LowRankB (M. Matveeva, GPL-3.0-only).
Only the rank prefix through IH 12 is built here. No IH 13 at the new rank.
-/
namespace Burnside253.Stage
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d
variable {m n τ k : ℕ}

structure Canonical (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop where
  relSpec : (setData T D).toTower.RelSpecAt (k + 1)
  can_ext : ∀ A, D.can A = D.can (T.can k A)
  ih1 : D.Can = D.can '' T.Can k
  ih2 : D.Can ⊆ T.Can k
  ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can
  ih6 : ∀ A, A ∈ D.Can → D.can A = A
  ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
    D.can A = D.can B
  ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1)

structure Through12 (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop
    extends Canonical T D where
  ih10 : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B
  ih10_succ : ∀ A B, A ∈ D.Can → B ∈ D.Can → (D.dec A B).Refines (T.dec k A B)
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can
  ih12 : ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃

theorem throughQ (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)
    (Qm : Wd m → Prop) (hQ : ∀ u v, Qm u → v <:+: u → Qm v)
    (hQF : ∀ u, Qm u → Fr T D u) (hT : T.toTower.RelSpecUpTo k)
    (relSpec : (setData T D).toTower.RelSpecAt (k + 1))
    (can_ext : ∀ A, D.can A = D.can (T.can k A))
    (ih1 : D.Can = D.can '' T.Can k) (ih2 : D.Can ⊆ T.Can k)
    (ih4 : ∀ A, A ∈ T.Can k →
      (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
        2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can)
    (ih6 : ∀ A, A ∈ D.Can → D.can A = A)
    (ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can)
    (tail : Ind12.TailFree T D) (HQ : Dec719 T D Qm) (hE : SidesQ T D Qm)
    (HX : ExtraLetterWith T D Qm) :
    Through12 T (withDecQ T D Qm) ∧
      ∀ A B, A ∈ D.Can → B ∈ D.Can →
        Qm ((withDecQ T D Qm).dec A B).D₁ ∧ Qm ((withDecQ T D Qm).dec A B).D₂ := by
  have hg := fun A B (hA : A ∈ D.Can) (hB : B ∈ D.Can) =>
    selDecQ_good T D Qm hQ hQF can_ext ih1 ih2 ih6 ih7 ih8 HQ hE HX hA hB
  have hMid : ∀ A B, A ∈ (withDecQ T D Qm).Can → B ∈ (withDecQ T D Qm).Can →
      ((withDecQ T D Qm).dec A B).Holds n τ 0 (setData T (withDecQ T D Qm)).Rel
        (withDecQ T D Qm).can (k + 1) A B := fun A B hA hB => (hg A B hA hB).1.1
  have hrs : Through12 T (withDecQ T D Qm) :=
    { relSpec := relSpec
      can_ext := can_ext
      ih1 := ih1
      ih2 := ih2
      ih4 := ih4
      ih6 := ih6
      ih7 := ih7
      ih8 := ih8
      ih9 := ih9
      ih10 := hMid
      ih10_succ := fun A B hA hB => (hg A B hA hB).1.2
      ih11 := ih11
      ih12 := Ind12.ih12_of_others T hT (withDecQ T D Qm) can_ext ih1 ih6 ih8 ih9 hMid tail }
  exact ⟨hrs, fun A B hA hB => (hg A B hA hB).2⟩

end Burnside253.Stage
