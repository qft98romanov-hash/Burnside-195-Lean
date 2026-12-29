-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairFrame

/-! # Integrate the single-output test with the local construction -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind Inside
variable {m n i w K d : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}

/-- Only one sample at a time. The first alternative requires one
new word with three recorded vertices. The second takes no vertices. -/
def Test (T : Tower m n 10 0 R) (i w K : ℕ) : Prop :=
  ∀ a, Sample T i w K a →
    (∃ X ∈ T.Can (i+1), Marked T i a X) ∨ Sparse T i a

/-- The output of an independent sample argument can be supplied directly. -/
def Samples (T : Tower m n 10 0 R) (i w K : ℕ) : Prop :=
  ∀ a, Sample T i w K a → Witness T (i+1) a

theorem Test.samples (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (old : IH13At T i)
    (test : Test T i w K) : Samples T i w K := by
  intro a s
  rcases test a s with ⟨A,hA,h⟩|h
  · exact h.witness h7 h11 hi hA
  · exact h.witness h7 h11 h12 old hi s.live

theorem Samples.occurs_at (hn : 188 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can i → Bounded T (i+1) K X → X ∈ T.Can (i+1))
    (test : Samples T i w K) : Occurs T i w := by
  intro a L U hp hne f
  have h3 := T.ih3At (by omega : 1 ≤ i+1) hi
  have sub (N : ℕ) (hN : 10 ≤ N) :
      ∃ X ∈ T.Can i, (List.replicate N a).flatten <:+: X ∧ Bounded T (i+1) w X :=
    ⟨_,T.can_mem i (rk_pred hi) _,⟨L,U,(f N hN).1.symm⟩,by rw [(f N hN).1];exact (f N hN).2⟩
  by_cases small : ∀ N, Bounded T (i+1) K (List.replicate N a).flatten
  · obtain ⟨X,hX,occ,_⟩ := sub 10 le_rfl
    obtain ⟨j,P,Q,h⟩ := seam T (by omega) h7 h11 h12 hi h5 h9 hk
      hp hne ⟨X,hX,occ⟩ small
    obtain ⟨e,b⟩ := h 10 le_rfl
    refine ⟨a.rotate j,_,conj_rot a j,?_,P,Q,rfl⟩
    exact fix _ (by rw [← e];exact T.can_mem _ (rk_pred hi) _) b
  obtain ⟨j,hj⟩ := frame_of_large h3 hne (by omega) small
  have live : FreeGroup.mk (a.rotate j) ^ n ∉ relN T.Rel (i+1) :=
    fun e => hne (conj_pow_mem (conj_rot a j) e)
  obtain ⟨X,hX,occ,size⟩ := sub 11 (by decide)
  have ten := (rotation_infix a j 10).trans occ
  have bd := bounded_infix size ((S41.pow_prefix_pow (a.rotate j)
    (by decide : 3 ≤ 10)).isInfix.trans ten)
  have ans := test _ ⟨L515.primitive_rotate hp j,live,⟨X,hX,ten⟩,bd,hj⟩
  obtain ⟨Y,Z,c,can,pow⟩ := ans
  exact ⟨Y,Z,conj_trans (conj_rot _ _) c,can,pow⟩

theorem Test.occurs_at (hn : 208 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (old : IH13At T i) (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can i → Bounded T (i+1) K X → X ∈ T.Can (i+1))
    (test : Test T i w K) : Occurs T i w :=
  Samples.occurs_at (by omega) h7 h11 h12 hi h5 h9 hk fix (test.samples h7 h11 h12 hi old)

theorem Test.occurs (hn : 208 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (old : IH13At T i) (test : Test T i w ((n-104)/2)) : Occurs T i w := by
  refine test.occurs_at hn h7 h11 h12 hi h5 h9 old (by omega) ?_
  intro X can b
  apply T.ih4 i hi X can
  intro c u hc hu occ
  have := b c u hc hu occ
  have l := Nat.mul_le_mul_right c.length (show 2*((n-104)/2)+104 ≤ n by omega)
  rw [Nat.add_mul,Nat.mul_assoc] at l
  omega

variable {V : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m} {f : Wd m → D.Can}

theorem through (hn : 208 ≤ n) (p : Step.Parameters n w d) (H : Step.Through12 V D)
    (h : Test (setData V D).toTower i w ((n-104)/2)) : Inside.Input V D w := by
  let U := Step.partialTower (by omega) V D H
  have h5 : RootOverlap U.toTower i :=
    RootOverlap.ofSelection U.toTower (by omega) (Step.new_rel V D H)
  have test : Test U.toTower i w ((n-104)/2) := by
    intro a s
    exact h a ⟨s.prim,s.live,s.old,s.size,s.mark⟩
  have occ := Test.occurs (T := U.toTower) hn U.h7 U.h11 U.h12 le_rfl h5
    ((setData V D).ih9 i le_rfl) ((setData V D).ih13 i le_rfl) test
  -- The compatibility lemma for Rows uses a valid descent parameter.
  exact ⟨H,(iff_period p V D H).mpr ((occurrence_iff_period p V D H).mp occ)⟩

end Burnside253.Pair


namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind
variable {m n i w d : ℕ} {V : TowerFull m n 10 0 (i : ℕ∞)}
    {D : RankData m} {f : Wd m → D.Can}

theorem of_setup (hn : 208 ≤ n) (p : Step.Parameters n w d) (hs : Selection.UpTo V i)
    (h : Paths.Setup V D f) (test : Test (setData V D).toTower i w ((n-104)/2)) :
    Inside.Input V (Paths.install h.toData (le_trans (by decide) p.lower)) w := by
  apply through hn p (h.through hn hs)
  intro a s
  exact test a ⟨s.prim,s.live,s.old,s.size,s.mark⟩

def Local (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (V : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo V (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), Paths.Setup V D f ∧
      Test (setData V D).toTower (j+1) w ((n-104)/2)

theorem from_local (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Local n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply Inside.odd_family (by omega) ho
  intro j V hs
  obtain ⟨D,f,H,test⟩ := h j V hs
  have p : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  exact ⟨_,of_setup hn p hs H test⟩

theorem at253 (h : Local 253 168) : Infinite (Burnside 2 253) :=
  from_local (by decide) (by decide) h

theorem at235 (h : Local 235 159) : Infinite (Burnside 2 235) :=
  from_local (by decide) (by decide) h

theorem at233 (h : Local 233 158) : Infinite (Burnside 2 233) :=
  from_local (by decide) (by decide) h

theorem at231 (h : Local 231 157) : Infinite (Burnside 2 231) :=
  from_local (by decide) (by decide) h

end Burnside253.Pair

