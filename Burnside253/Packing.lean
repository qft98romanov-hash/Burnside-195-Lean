-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.
import BurnsideOdd.Section72Words
import Mathlib.Data.Nat.Find

/-!
Integer version of the excess in §12.2. A disjoint family of periodic
subintervals earns the sum of max(0, floor(L/p) - 20).
Only one selected interval can cross a cut. Its cost is at most 21
(including rounding), or 10 at a short side.
-/
namespace Burnside253.Packing
open BurnsideOdd
variable {α : Type*} {S : Set (List α)} {X Y Z : List α}

inductive Earn (S : Set (List α)) : List α → ℕ → Prop
  | skip (X : List α) : Earn S X 0
  | block {a X : List α} {k : ℕ} (ha : a ∈ S) (hp : 0 < a.length) (h : FracPower a X)
      (hl : (k+20) * a.length ≤ X.length) : Earn S X k
  | join {U V : List α} {j k : ℕ} : Earn S U j → Earn S V k → Earn S (U ++ V) (j+k)

theorem Earn.bound {k} (e : Earn S X k) : k ≤ X.length := by
  induction e with
  | skip => omega
  | block ha hp h hl =>
    exact le_trans (Nat.le_add_right _ 20)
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
    X.length < (score S X + 21) * a.length := by
  by_contra! h
  have e : Earn S X (score S X + 1) := .block ha hp hf (by
    rw [show score S X + 1 + 20 = score S X + 21 by omega]; exact h)
  exact Nat.not_succ_le_self _ e.le

variable (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S)
include rot

theorem zero {t : ℕ} (ht : t ≤ 20) (hs : Sec72.Free S t X) : score S X = 0 := by
  suffices aux : ∀ {U k}, Earn S U k → Sec72.Free S t U → k = 0 from aux (optimal S X) hs
  intro U k e
  induction e with
  | skip => intros; rfl
  | @block a U k ha hp hf hl =>
    intro h
    have h1 := Sec72.Free.bnd rot ha h U (List.infix_refl _) hf
    have h2 := Nat.mul_le_mul_right a.length (show t ≤ k+20 by omega)
    omega
  | @join U V j k _ _ ih1 ih2 =>
    intro h
    rw [ih1 (fun a ha hu => h a ha (hu.trans (List.prefix_append U V).isInfix)),
        ih2 (fun a ha hu => h a ha (hu.trans (List.suffix_append U V).isInfix))]

def Cost (S : Set (List α)) (X Y : List α) (c : ℕ) : Prop :=
  c = 21 ∨ ((c = 10 ∨ c = 20) ∧ (Sec72.Free S c X ∨ Sec72.Free S c Y))

omit rot in
theorem Cost.sub {c} (h : Cost S X Y c) {A B} (l : A <:+: X) (r : B <:+: Y) :
    Cost S A B c := by
  rcases h with h|⟨h,f|f⟩
  · exact .inl h
  · exact .inr ⟨h,.inl (fun a ha hu => f a ha (hu.trans l))⟩
  · exact .inr ⟨h,.inr (fun a ha hu => f a ha (hu.trans r))⟩

theorem split {c : ℕ} {Z : List α} {k} (e : Earn S Z k) :
    ∀ X Y, Z = X ++ Y → Cost S X Y c → k ≤ score S X + score S Y + c := by
  induction e with
  | skip => intros; omega
  | @block a U k ha hp hf hl =>
    rintro X Y rfl hc
    rw [List.length_append] at hl
    have f1 := Sec72.fracPower_infix hf (List.prefix_append X Y).isInfix
    have f2 := Sec72.fracPower_infix hf (List.suffix_append X Y).isInfix
    have b1 := block_lt ha hp f1
    have b2 := block_lt ha hp f2
    by_contra! bad
    have m := Nat.mul_le_mul_right a.length
      (show score S X + score S Y + c + 1 + 20 ≤ k+20 by omega)
    simp only [Nat.add_mul] at b1 b2 hl m
    rcases hc with rfl|⟨hc,h|h⟩
    · omega
    · have := Sec72.Free.bnd rot ha h X (List.infix_refl _) f1
      omega
    · have := Sec72.Free.bnd rot ha h Y (List.infix_refl _) f2
      omega
  | @join U V j k eu ev i1 i2 =>
    intro X Y h hc
    rcases List.append_eq_append_iff.mp h with ⟨A,hx,hv⟩|⟨A,hu,hy⟩
    · subst X
      have l := add S U A
      have r := i2 A Y hv (hc.sub (List.suffix_append _ _).isInfix (List.infix_refl _))
      have := eu.le
      omega
    · subst Y
      have r := add S A V
      have l := i1 X A hu (hc.sub (List.infix_refl _) (List.prefix_append _ _).isInfix)
      have := ev.le
      omega

theorem cut (X Y) : score S (X ++ Y) ≤ score S X + score S Y + 21 :=
  split rot (optimal S (X ++ Y)) X Y rfl (.inl rfl)

theorem left (hs : Sec72.Free S 10 X) : score S (X ++ Y) ≤ score S Y + 10 := by
  have h := split rot (optimal S (X ++ Y)) X Y rfl (c := 10) (.inr ⟨.inl rfl, .inl hs⟩)
  rw [zero rot (by decide) hs] at h
  omega

theorem right (hs : Sec72.Free S 10 Y) : score S (X ++ Y) ≤ score S X + 10 := by
  have h := split rot (optimal S (X ++ Y)) X Y rfl (c := 10) (.inr ⟨.inl rfl, .inr hs⟩)
  rw [zero rot (by decide) hs] at h
  omega

theorem two_sides (hX : Sec72.Free S 20 X) (hY : Sec72.Free S 20 Y) :
    score S (X ++ Y) ≤ 20 := by
  have h := split rot (optimal S (X ++ Y)) X Y rfl (c := 20) (.inr ⟨.inr rfl, .inl hX⟩)
  rw [zero rot le_rfl hX, zero rot le_rfl hY] at h
  omega

end Burnside253.Packing
