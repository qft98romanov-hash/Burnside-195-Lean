-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Packing

/-! Adapted from Packing.lean. For eventual stabilization only the
short side of length less than ten periods must have zero score.
Thus we may score floor(length/period) minus nine. -/
namespace Burnside253.Tight
open BurnsideOdd
variable {α : Type*} {S : Set (List α)} {X Y Z : List α}

inductive Earn (S : Set (List α)) : List α → ℕ → Prop
  | skip (X : List α) : Earn S X 0
  | block {a X : List α} {k : ℕ} (ha : a ∈ S) (hp : 0 < a.length) (h : FracPower a X)
      (hl : (k+9) * a.length ≤ X.length) : Earn S X k
  | join {U V : List α} {j k : ℕ} : Earn S U j → Earn S V k → Earn S (U ++ V) (j+k)

theorem Earn.bound {k} (e : Earn S X k) : k ≤ X.length := by
  induction e with
  | skip => omega
  | block ha hp h hl =>
    exact le_trans (Nat.le_add_right _ 9)
      ((Nat.le_mul_of_pos_right _ hp).trans hl)
  | join _ _ l r => rw [List.length_append]; omega

noncomputable def score (S : Set (List α)) (X : List α) : ℕ := by
  classical
  exact Nat.findGreatest (Earn S X) X.length

theorem optimal (S : Set (List α)) (X : List α) : Earn S X (score S X) := by
  classical
  by_cases h : score S X = 0
  · rw [h]; exact .skip X
  · exact Nat.findGreatest_of_ne_zero (P := Earn S X) (n := X.length) rfl h

theorem Earn.le {k} (e : Earn S X k) : k ≤ score S X := by
  classical
  by_contra! he
  exact Nat.findGreatest_is_greatest (P := Earn S X) he e.bound e

theorem add (S : Set (List α)) (X Y : List α) :
    score S X + score S Y ≤ score S (X ++ Y) :=
  (Earn.join (optimal S X) (optimal S Y)).le

theorem mono (S : Set (List α)) {U V : List α} (h : U <:+: V) : score S U ≤ score S V := by
  obtain ⟨L,R,rfl⟩ := h
  have h1 := add S L U
  have h2 := add S (L ++ U) R
  omega

theorem block_lt {a : List α} (ha : a ∈ S) (hp : 0 < a.length) (hf : FracPower a X) :
    X.length < (score S X + 10) * a.length := by
  by_contra! h
  have e : Earn S X (score S X + 1) := .block ha hp hf (by
    rw [show score S X + 1 + 9 = score S X + 10 by omega]; exact h)
  exact Nat.not_succ_le_self _ e.le

variable (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S)
include rot

theorem zero {t : ℕ} (ht : t ≤ 10) (hs : Sec72.Free S t X) : score S X = 0 := by
  suffices aux : ∀ {U k}, Earn S U k → Sec72.Free S t U → k = 0 from aux (optimal S X) hs
  intro U k e
  induction e with
  | skip => intros; rfl
  | @block a U k ha hp hf hl =>
    intro h
    have h1 := Sec72.Free.bnd rot ha h U (List.infix_refl _) hf
    by_contra! bad
    have h2 := Nat.mul_le_mul_right a.length (show t ≤ k+9 by omega)
    omega
  | @join U V j k _ _ ih1 ih2 =>
    intro h
    rw [ih1 (fun a ha hu => h a ha (hu.trans (List.prefix_append U V).isInfix)),
        ih2 (fun a ha hu => h a ha (hu.trans (List.suffix_append U V).isInfix))]

omit rot in
theorem split {Z : List α} {k} (e : Earn S Z k) :
    ∀ X Y, Z = X ++ Y → k ≤ score S X + score S Y + 10 := by
  induction e with
  | skip => intros; omega
  | @block a U k ha hp hf hl =>
    rintro X Y rfl
    rw [List.length_append] at hl
    have f1 := Sec72.fracPower_infix hf (List.prefix_append X Y).isInfix
    have f2 := Sec72.fracPower_infix hf (List.suffix_append X Y).isInfix
    have b1 := block_lt ha hp f1
    have b2 := block_lt ha hp f2
    by_contra! bad
    have m := Nat.mul_le_mul_right a.length
      (show score S X + score S Y + 10 + 1 + 9 ≤ k+9 by omega)
    simp only [Nat.add_mul] at b1 b2 hl m
    omega
  | @join U V j k eu ev i1 i2 =>
    intro X Y h
    rcases List.append_eq_append_iff.mp h with ⟨A,hx,hv⟩|⟨A,hu,hy⟩
    · subst X
      have l := add S U A
      have r := i2 A Y hv
      have := eu.le
      omega
    · subst Y
      have r := add S A V
      have l := i1 X A hu
      have := ev.le
      omega

omit rot in
theorem cut (X Y) : score S (X ++ Y) ≤ score S X + score S Y + 10 :=
  split (optimal S (X ++ Y)) X Y rfl


theorem right (hs : Sec72.Free S 10 Y) : score S (X ++ Y) ≤ score S X + 10 := by
  have h := cut (S:=S) X Y
  rw [zero rot le_rfl hs] at h
  omega

end Burnside253.Tight
