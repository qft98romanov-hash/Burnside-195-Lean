-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairScript

/-! # A criterion using no marked output

Old IH 13 supplies a threshold for each formal insertion pattern.
Up to a finite choice of patterns and ends, only one sufficiently long
new output needs to have the prescribed OLD quotient class. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R} {a : Wd m}

structure Pattern (m : ℕ) where
  left : Wd m
  block : Wd m
  right : Wd m

def Pattern.word (p : Pattern m) (j : ℕ) :=
  p.left ++ (List.replicate j p.block).flatten ++ p.right

/-- This compares just one endpoint in the old quotient. -/
def Realized (T : Tower m n 10 0 R) (i : ℕ) (p : Pattern m) (j : ℕ) : Prop :=
  ∃ X ∈ T.Can (i+1), T.cls i X = T.cls i (p.word j)

theorem threshold (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (old : IH13At T i) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (p : Pattern m) (hc : Conj (relN T.Rel (i+1)) a p.block) :
    ∃ s, ∀ j, s ≤ j → Realized T i p j → Witness T (i+1) a := by
  have hb : FreeGroup.mk p.block ^ n ∉ relN T.Rel i :=
    fun h => hne (conj_pow_mem hc (T.N_mono (Nat.le_succ i) h))
  obtain ⟨K,M,L,U,Y,le,pow,c⟩ := old _ hb
  have cy : Conj (relN T.Rel i) p.block Y := c
  have hy : FreeGroup.mk Y ^ n ∉ relN T.Rel i := fun h => hb (conj_pow_mem cy h)
  have out (j : ℕ) (hj : M ≤ j) :
      T.can i (List.replicate j p.block).flatten =
        (L ++ (List.replicate (M-K) Y).flatten) ++ (List.replicate (j-M) Y).flatten ++ U := by
    rw [pow j hj, show j-K=M-K+(j-M) by omega,flatten_replicate_add]
    simp only [List.append_assoc]
  obtain ⟨r,P,Q,h⟩ := context_shape T h7 h11 h12 (rk_pred hi) out hy p.left p.right
  refine ⟨r+10,?_⟩
  rintro j hj ⟨X,can,e⟩
  have co := T.can_mono_mem (Nat.le_succ i) hi can
  have id := (T.cls_eq_iff (rk_pred hi)).mp e
  rw [T.ih6 i (rk_pred hi) _ co,Pattern.word,h _ (by omega)] at id
  exact ⟨Y,X,conj_trans hc (conj_mono (T.N_mono (Nat.le_succ i)) cy),can,
    (S41.pow_prefix_pow Y (by omega : 10 ≤ j-r)).isInfix.trans ⟨P,Q,id.symm⟩⟩

theorem uniform (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (old : IH13At T i) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (f : List (Pattern m)) :
    ∃ s, ∀ p ∈ f, Conj (relN T.Rel (i+1)) a p.block →
      ∀ j, s ≤ j → Realized T i p j → Witness T (i+1) a := by
  induction f with
  | nil => exact ⟨0, by simp⟩
  | cons p f ih =>
    obtain ⟨s,hs⟩ := ih
    by_cases hc : Conj (relN T.Rel (i+1)) a p.block
    · obtain ⟨r,hr⟩ := threshold h7 h11 h12 old hi hne p hc
      refine ⟨max r s,?_⟩
      intro q hq c j hj
      rcases List.mem_cons.mp hq with rfl|h
      · exact hr j (by omega)
      · exact hs q h c j (by omega)
    · refine ⟨s,?_⟩
      intro q hq c
      rcases List.mem_cons.mp hq with rfl|h
      · exact (hc c).elim
      · exact hs q h c

/-- Constant decision bits across different outputs are unnecessary.
The exponents that work can be arbitrarily sparse. -/
def Sparse (T : Tower m n 10 0 R) (i : ℕ) (a : Wd m) : Prop :=
  ∃ f : List (Pattern m), ∀ s, ∃ p ∈ f, ∃ r j,
    Trace (T.Rel (i+1)) (a.rotate r) p.block ∧ s ≤ j ∧ Realized T i p j

theorem Sparse.witness (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (old : IH13At T i) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1)) (h : Sparse T i a) :
    Witness T (i+1) a := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨s,hs⟩ := uniform h7 h11 h12 old hi hne f
  obtain ⟨p,hp,r,j,path,le,ok⟩ := hf s
  exact hs p hp path.conjugate j le ok

end Burnside253.Pair
