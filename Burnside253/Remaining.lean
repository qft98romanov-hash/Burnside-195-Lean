-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WordStep

/-! Which families can actually obstruct the period step?
At a small cyclic bound one old-normalized thirtieth power suffices. -/
namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
variable {m n i K w : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

def Long (i K : ℕ) (a : Wd m) : Prop :=
  ∃ j b, b ∈ Rt T (i+1) ∧ (List.replicate (K-1) b).flatten <+: a.rotate j

/-- No claim about the canonical form of a product or stabilization at
the next level enters the small-period argument. -/
theorem witness_or_long (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can i → Bounded T (i+1) K X → X ∈ T.Can (i+1))
    {a : Wd m} (ha : Primitive a) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (old : ∃ X ∈ T.Can i, (List.replicate 10 a).flatten <:+: X) :
    Witness T (i+1) a ∨ Long T i K a := by
  by_cases small : ∀ N, Bounded T (i+1) K (List.replicate N a).flatten
  · left
    obtain ⟨j,L,U,h⟩ := seam T hn h7 h11 h12 hi h5 h9 hk ha hne old small
    obtain ⟨e,b⟩ := h 10 le_rfl
    exact ⟨a.rotate j,_,conj_rot _ _,fix _ (by rw [← e];exact T.can_mem i (rk_pred hi) _) b,
      L,U,rfl⟩
  · right
    unfold Bounded at small
    push Not at small
    obtain ⟨N,b,u,hb,f,h,l⟩ := small
    apply large_rotation T (T.ih3At (by omega) hi) hne hb f h
    rwa [show K-1+1=K by omega]

/-- The literal long block is an additional hypothesis on the remaining
families. There are still infinitely many possible families. -/
def Remaining (i w K : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) w (L ++ (List.replicate N a).flatten ++ U)) →
    Long T i K a → Witness T (i+1) a

theorem restrict_occurs (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can i → Bounded T (i+1) K X → X ∈ T.Can (i+1))
    (rest : Remaining T i w K) : Occurs T i w := by
  intro a L U ha ne fam
  have old : ∃ X ∈ T.Can i, (List.replicate 10 a).flatten <:+: X :=
    ⟨_,T.can_mem i (rk_pred hi) _,L,U,(fam 10 le_rfl).1.symm⟩
  exact (witness_or_long T hn h7 h11 h12 hi h5 h9 hk fix ha ne old).elim id
    (rest a L U ha ne fam)

end Burnside253.Inside

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n k K w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can}

theorem Setup.complete (hn : 208 ≤ n) (hs : Selection.UpTo T k) (h : Setup T D f)
    (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can k → Bounded (setData T D).toTower (k+1) K X → X ∈ D.Can)
    (rest : Remaining (setData T D).toTower k w K) : WordStep T D f w := by
  let E := install h.toData (le_trans (by decide) hn)
  have through : Step.Through12 T E := h.through hn hs
  let V := Step.partialTower (le_trans (by decide) hn) T E through
  have h5 : RootOverlap V.toTower k :=
    RootOverlap.ofSelection V.toTower (by omega) (Step.new_rel T E through)
  have share : ∀ X, X ∈ V.Can k → Bounded V.toTower (k+1) K X → X ∈ V.Can (k+1) := by
    intro X hx hb
    rw [show V.Can (k+1) = D.Can from setData_Can_succ T E]
    rw [show V.Can k = T.Can k from setData_Can_of_le T E le_rfl] at hx
    exact fix X hx hb
  have eo : V.can k = (setData T D).can k :=
    (setData_can_of_le T E le_rfl).trans (setData_can_of_le T D le_rfl).symm
  have hh : Remaining V.toTower k w K := by
    unfold Remaining
    rw [eo]
    exact rest
  have all := restrict_occurs V.toTower (by omega) V.h7 V.h11 V.h12 le_rfl h5
    ((setData T E).ih9 k le_rfl) hk share hh
  unfold Occurs at all
  rw [eo] at all
  exact ⟨h,all⟩

/-- The old IH4 threshold already removes all families except those
with at least floor((n-104)/2)-1 copies of a selected root. -/
theorem Setup.reduce (hn : 208 ≤ n) (hs : Selection.UpTo T k) (h : Setup T D f)
    (rest : Remaining (setData T D).toTower k w ((n-104)/2)) : WordStep T D f w := by
  refine h.complete hn hs (by omega) ?_ rest
  intro X hx hb
  have e : (f X).val = X := by
    apply h.small X hx
    intro a ha u hu fu
    rw [← LocalGeometry.rt_eq T D] at ha
    have b := hb a u ha fu hu
    have t := Nat.mul_le_mul_right a.length (show 2*((n-104)/2) ≤ n-104 by omega)
    rw [Nat.mul_assoc] at t
    omega
  exact e ▸ (f X).property

def Reduced (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo T (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), Setup T D f ∧
      Remaining (setData T D).toTower (j+1) w ((n-104)/2)

theorem from_reduced (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Reduced n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply from_words hn ho
  intro j T hs
  obtain ⟨D,f,step,rest⟩ := h j T hs
  exact ⟨D,f,step.reduce hn hs rest⟩

theorem reduced253 (h : Reduced 253 168) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 253}) :=
  from_reduced (by decide) (by decide) h

theorem reduced235 (h : Reduced 235 159) : Infinite (Burnside 2 235) :=
  from_reduced (by decide) (by decide) h

end Burnside253.Paths
