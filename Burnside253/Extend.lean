-- Adapted from Burnside367.Stage, Dec 2026. GPL-3.0-only.
import Burnside253.Cyclic
import Burnside253.Root
import BurnsideOdd.Induction

/-! One rank, including selection, the uniform overlap theorem and IH13.
There is no cross-rank condition on the choice of product triangles. -/
namespace Burnside253.Step
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72c
variable {m n k w d : ℕ}

structure Canonical (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop where
  selected : D.Rel = Selection.nextRel T k
  can_ext : ∀ A, D.can A = D.can (T.can k A)
  ih1 : D.Can = D.can '' T.Can k
  ih2 : D.Can ⊆ T.Can k
  ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
      2 * u.length + (10 * 10 + 4) * a.length ≤ n * a.length) → A ∈ D.Can
  ih6 : ∀ A, A ∈ D.Can → D.can A = A
  ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
    D.can A = D.can B
  ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1)

structure Through12 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop
    extends Canonical T D where
  ih10 : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n 10 0 (setData T D).Rel D.can (k + 1) A B
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
    L₁ ++ (List.replicate 10 A).flatten ++ R₁ ∈ D.Can →
    L₂ ++ (List.replicate 10 A).flatten ++ R₂ ∈ D.Can →
    ∀ N, 10 ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can
  ih12 : ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n 10 (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃

structure Partial (m n : ℕ) (R : ℕ∞) extends Tower m n 10 0 R where
  h7 : toTower.H7
  h11 : toTower.H11
  h12 : toTower.H12 0

theorem new_rel (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (C : Through12 T D) :
    (setData T D).Rel (k+1) = Selection.nextRel T k :=
  (setData_rel_succ T D).trans C.selected

theorem new_ih3 (hn : 1 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞))
    (D : RankData m) (C : Through12 T D) : (setData T D).toTower.IH3At (k+1) :=
  Selection.next_ih3 _ hn le_rfl (fun _ hj => setData_rel_of_le T D hj) (new_rel T D C)

def partialTower (hn : 1 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞))
    (D : RankData m) (C : Through12 T D) :
    Partial m n ((k + 1 : ℕ) : ℕ∞) where
  Rel := (setData T D).Rel
  Can := (setData T D).Can
  can := (setData T D).can
  can_zero := (setData T D).can_zero
  can_succ := fun i hi A => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).can_succ i h A
    · obtain rfl : i = k := by omega
      rw [setData_can_succ, setData_can_of_le T D le_rfl]
      exact C.can_ext A
  ih1_zero := (setData T D).ih1_zero
  ih1 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih1 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih1
  ih2 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih2 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih2
  ih3_zero := (setData T D).ih3_zero
  ih3_pow := fun i hi hi1 => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_pow i h hi1
    · exact (new_ih3 hn T D C).1
  ih3_shift := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_shift i h
    · exact (new_ih3 hn T D C).2.1
  ih3_inv := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_inv i h
    · exact (new_ih3 hn T D C).2.2.1
  ih3_disj := fun i j hi hj hne => by
    rcases cast_le_succ_cases hi with h | rfl <;> rcases cast_le_succ_cases hj with h' | rfl
    · exact (setData T D).ih3_disj i j h h' hne
    · exact (new_ih3 hn T D C).2.2.2 i (by have := cast_le_cast h; omega)
    · exact ((new_ih3 hn T D C).2.2.2 j
        (by have := cast_le_cast h'; omega)).symm
    · exact absurd rfl hne
  ih4 := fun i hi A hA hfrac => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih4 i h A hA hfrac
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ]
      rw [setData_Can_of_le T D le_rfl] at hA
      refine C.ih4 A hA (fun a u hrel hf hu => hfrac a u ?_ hf hu)
      rw [setData_rel_succ]
      exact hrel
  ih6 := fun i hi A hA => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih6 i h A hA
    · rw [setData_can_succ]
      rw [setData_Can_succ] at hA
      exact C.ih6 A hA
  ih8 := fun i hi A B => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih8 i h A B
    · rw [setData_can_succ]
      exact C.ih8 A B
  dec := (setData T D).dec
  ih10 := fun i hi A B hA hB => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih10 i h A B hA hB
    · rw [setData_can_succ, setData_dec_succ]
      rw [setData_Can_succ] at hA hB
      exact C.ih10 A B hA hB
  h7 := fun i hi A => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih7 i h A
    · rw [setData_can_succ]
      exact C.ih7 A
  h11 := fun i hi A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih11 i h A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
    · rw [setData_Can_succ] at h1 h2 ⊢
      exact C.ih11 A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  h12 := fun i hi A A₁ hA hpre => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih12 i h A A₁ hA hpre
    · rw [setData_Can_succ] at hA
      obtain ⟨A₁', D₁, D₃, ht, he, hc⟩ := C.ih12 A A₁ hA hpre
      refine ⟨A₁', D₁, D₃, ht, he, ?_⟩
      rw [setData_can_succ]
      exact hc

/-- The old rank suffices. The can/Can/dec entries of D are arbitrary. -/
theorem descent_before_choice (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hD : D.Rel = Selection.nextRel T k)
    (hn : 110 ≤ n) (sum : w + d = n) (hd : 31 ≤ d) (gap : 82 + d < w) :
    ShortPeriod (setData T D).toTower k w := by
  have rel := (setData_rel_succ T D).trans hD
  have h3 := Selection.next_ih3 (setData T D).toTower (by omega) le_rfl
    (fun _ hj => setData_rel_of_le T D hj) rel
  exact short_period _ hn sum hd gap (setData T D).ih7 (setData T D).ih12 le_rfl h3
    ((setData T D).ih9 k le_rfl) (RootOverlap.ofSelection _ (by omega) rel)
    ((setData T D).ih13 k le_rfl)

/-- Only the relator list at the next rank is filled in. -/
def withRoots (T : TowerFull m n 10 0 (k : ℕ∞)) : RankData m where
  Rel := Selection.nextRel T k
  Can := T.Can k
  can := T.can k
  dec := T.dec k

theorem descent_selected (T : TowerFull m n 10 0 (k : ℕ∞))
    (hn : 110 ≤ n) (sum : w + d = n) (hd : 31 ≤ d) (gap : 82 + d < w) :
    ShortPeriod (setData T (withRoots T)).toTower k w :=
  descent_before_choice T _ rfl hn sum hd gap

structure Parameters (n w d : ℕ) : Prop where
  lower : 188 ≤ n
  sum : w+d = n
  size : 31 ≤ d
  margin : 82+d < w

structure Input (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (w : ℕ) : Prop
    extends Through12 T D where
  rows : TwoRows (setData T D).toTower k (w+10)

variable (p : Parameters n w d) (T : TowerFull m n 10 0 (k : ℕ∞))
  (s : Selection.UpTo T k) (D : RankData m) (H : Input T D w)

def finish : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞) :=
  let hn : 1 ≤ n := le_trans (by decide) p.lower
  let U := partialTower hn T D H.toThrough12
  { toTower := U.toTower
    ih5 := fun i j hj x y c hi hij hx hy hcx hcy => by
      rcases cast_le_succ_cases hj with h | rfl
      · exact (setData T D).ih5 i j h x y c hi hij hx hy hcx hcy
      · exact Selection.next_ih5 U.toTower hn le_rfl s (fun _ h => setData_rel_of_le T D h)
          (new_rel T D H.toThrough12) i x y c hi hij hx hy hcx hcy
    ih7 := U.h7
    ih9 := fun i hi A u hA hu hne => by
      rcases cast_le_succ_cases hi with h | rfl
      · exact (setData T D).ih9 i h A u hA hu hne
      · change A ∈ (setData T D).Can (k+1) at hA
        rw [setData_Can_succ] at hA
        exact H.ih9 A u hA hu hne
    ih11 := U.h11
    ih12 := U.h12
    ih13 := fun i hi => by
      rcases cast_le_succ_cases hi with h | rfl
      · exact (setData T D).ih13 i h
      · have desc := descent_before_choice T D H.selected (le_trans (by decide) p.lower)
          p.sum p.size p.margin
        exact ih13_of_rows U.toTower U.h7 U.h11 U.h12 le_rfl
          (show 32 ≤ w by have := p.margin; omega) desc H.rows }

theorem finish_extends : (finish p T s D H).ExtendsBelow T (k+1) :=
  setData_extends T D

theorem finish_spec (hk : 1 ≤ k) : Selection.UpTo (finish p T s D H) (k+1) :=
  s.step hk (fun _ h => setData_Can_of_le T D h) (fun _ h => setData_rel_of_le T D h)
    (new_rel T D H.toThrough12)

end Burnside253.Step
