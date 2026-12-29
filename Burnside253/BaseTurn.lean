-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Halves

/-! The bounded domain and a based insertion. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind Action LocalGeometry
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
local notation "Letter" => Fin m × Bool

def Strip (q : ℕ) (A : Wd m) : Prop :=
  A ∈ T.Can k ∧ Fits (roots D n) (n+q) A

theorem strip_inv (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    {A : Wd m} {q : ℕ} (h : Strip T D q A) : Strip T D q (FreeGroup.invRev A) := by
  refine ⟨T.invRev_mem_can le_rfl h.1,?_⟩
  intro a ha u hu fu
  have ia : FreeGroup.invRev a ∈ roots D n := by
    unfold roots at ha ⊢
    simp only [Set.mem_ofPred_eq,sel,Selection.root_iff (show 1 ≤ n by omega)] at ha ⊢
    exact ha.inverse le_rfl
  simpa only [FreeGroup.invRev_length] using
    h.2 _ ia _ (infix_invRev hu) (fracPower_invRev fu)

def Insertion (c : ℕ) (A B : Wd m) : Prop :=
  ∃ L V Y a : Wd m, A = L++V++Y ∧ Selection.Root T k a ∧
    V <+: (List.replicate n a).flatten ∧ (n-c)*a.length ≤ 2*V.length ∧
    T.can k (L++FreeGroup.invRev (List.replicate n a).flatten++V++Y) = B

end Burnside253.Paths
