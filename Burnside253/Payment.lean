-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DescendingTransport

/-! A narrow adjustment of the comparison rule. Widths stay literal.
Only a pair straddling the last critical boundary uses the tag. -/
namespace Burnside253.Incoming
open Adaptive Descending
variable {n f g p : ℤ} {a b : Bool}

def band (p f g : ℤ) : Prop :=
  175*p+2 ≤ f+g ∧ f < 88*p ∧ g < 88*p

instance (p f g : ℤ) : Decidable (band p f g) := by unfold band; infer_instance

def price (p f g : ℤ) (a b : Bool) (active : Bool) : ℤ :=
  if active = true ∧ band p f g ∧ a ≠ b then if a then 88*p-1 else 87*p+2
  else if active = true ∧ a = false ∧ 87*p+2 < f ∧ f < 88*p ∧ 88*p ≤ g then 87*p+2
  else f

variable {on : Bool}
theorem price_band : price p f g a b on = f ∨
    (87*p < f ∧ f < 88*p ∧ 87*p < price p f g a b on ∧ price p f g a b on < 88*p ∧
      175*p+2 ≤ f+g ∧ (g < 88*p ∨ (price p f g a b on < f ∧ on = true)) ∧
      (a = false → price p f g a b on < f) ∧ (a = true → f ≤ price p f g a b on)) := by
  unfold price band
  cases a <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> simp_all <;> omega

theorem price_sum (pos : 0 < p) (e : on = true → n ≤ 195)
    (h : n*p-20*p < f+g ∧ f+g < n*p+20*p) :
    n*p-20*p < price p f g a b on + price p g f b a on ∧
      price p f g a b on + price p g f b a on < n*p+20*p := by
  have aux : f < 88*p → g < 88*p → n*p ≤ 195*p := by
    intro fl gl
    apply mul_le_mul_of_nonneg_right _ pos.le
    by_contra! bad
    have := mul_le_mul_of_nonneg_right (show 196 ≤ n by omega) pos.le
    omega
  have lim : on = true → n*p ≤ 195*p := fun z => mul_le_mul_of_nonneg_right (e z) pos.le
  cases on
  · simpa [price] using h
  by_cases cond : band p f g ∧ a ≠ b
  · have cond' : band p g f ∧ b ≠ a := by
      unfold band at *; exact ⟨⟨by omega,by omega,by omega⟩,Ne.symm cond.2⟩
    simp only [price,true_and,cond,cond',↓reduceIte]
    unfold band at cond
    have := aux cond.1.2.1 cond.1.2.2
    cases a <;> cases b <;> simp at cond ⊢ <;> omega
  have off : ¬(band p g f ∧ b ≠ a) := by
    intro u; apply cond; unfold band at *; exact ⟨⟨by omega,by omega,by omega⟩,Ne.symm u.2⟩
  simp only [price,true_and,cond,off,↓reduceIte]
  split_ifs <;> first | omega | have := lim (by tauto); omega

variable {A B : Chain} {i : ℕ} {d l s r : Bool}

def proposed (A : Chain) (i : ℕ) (d : Bool) : Site :=
  let t := site A i d
  let u := orientedTag A i d
  ⟨t.p,t.q,fun l s b => price t.p (t.F l s b) (t.F l (!s) b) (u l s b) (u l (!s) b) (entry A i).bonus⟩

/-- Checking the four pairs of columns is a total extension of the rule
to arbitrary arrays. For geometric arrays every check is proved below. -/
def eligible (A : Chain) (i : ℕ) : Prop :=
  ∀ d l s a b : Bool, let v := proposed A i d; let u := site A i d
    v.F l s a < v.F l s b + 21*v.p ∧
    (v.q ≤ v.p → v.F l s a < v.F l s b + 12*v.p) ∧
    (u.F l s a = u.F l s b → u.F l (!s) a = u.F l (!s) b → v.F l s a = v.F l s b)

instance (A : Chain) (i : ℕ) : Decidable (eligible A i) := by
  unfold eligible
  infer_instance

def paySite (A : Chain) (i : ℕ) (d : Bool) : Site :=
  ⟨(entry A i).p, (entry A (next i d)).p,
    if eligible A i then (proposed A i d).F else (site A i d).F⟩

theorem pay_flip (A : Chain) (i : ℕ) (d l s r : Bool) :
    (paySite A i d).F l s r = (paySite A i (!d)).F r s l := by
  unfold paySite; dsimp only; split <;> cases d <;> rfl

theorem pay_as (h : eligible A i) :
    (paySite A i d).F l s r = (proposed A i d).F l s r := by
  rw [paySite];simp only [ite_eq_left h]

theorem pay_plain (h : ¬eligible A i) : paySite A i d = site A i d := by
  unfold paySite
  rw [ite_eq_right h]
  rfl

theorem pay_band (A : Chain) (i : ℕ) (d l s b : Bool) :
    let t := site A i d; let v := paySite A i d
    v.F l s b = t.F l s b ∨ (87*t.p < t.F l s b ∧ t.F l s b < 88*t.p ∧
      87*t.p < v.F l s b ∧ v.F l s b < 88*t.p ∧ (t.F l (!s) b < 88*t.p ∨ (v.F l s b < t.F l s b ∧ (entry A i).bonus = true)) ∧ 175*t.p+2 ≤ t.F l s b+t.F l (!s) b) := by
  dsimp only
  by_cases h : eligible A i
  · rw [pay_as h]
    rcases price_band (on:=(entry A i).bonus) (p:=(site A i d).p) (f:=(site A i d).F l s b)
      (g:=(site A i d).F l (!s) b) (a:=orientedTag A i d l s b)
      (b:=orientedTag A i d l (!s) b) with eq|⟨a,b,c,e,t,f,_⟩
    · exact .inl eq
    exact .inr ⟨a,b,c,e,f,t⟩
  · exact .inl (by rw [pay_plain h])

theorem pay_unchanged (h : Good A n) (hi : live A i) (lb : 196 ≤ n) (d : Bool) :
    paySite A i d = site A i d := by
  have eq (l s b) : (paySite A i d).F l s b = (site A i d).F l s b := by
    have := (h.table _ hi d).sum l s b
    have := mul_le_mul_of_nonneg_right lb (Int.natCast_nonneg (site A i d).p)
    have no : (entry A i).bonus ≠ true := fun e => (by have := h.boost i hi e; omega)
    have cut := pay_band A i d l s b
    rcases cut with e|⟨_,f,_,_,m,_⟩
    · exact e
    have lt := m.resolve_right (fun q => no q.2)
    simp only [Site.H] at *
    omega
  exact congrArg (fun cost => Site.mk (entry A i).p (entry A (next i d)).p cost)
    (show (paySite A i d).F = (site A i d).F from funext fun l => funext fun s => funext (eq l s))

theorem pay_good (h : Good A n) (hi : live A i) (d : Bool) :
    (paySite A i d).Good n := by
  by_cases safe : eligible A i
  swap
  · rw [pay_plain safe];exact h.table _ hi d
  have p := (h.table _ hi d).pos
  refine ⟨p,?_,?_,?_,?_⟩
  · intro l s b
    rw [pay_as safe,pay_as safe]
    simp only [proposed,Bool.not_not]
    exact price_sum (by exact_mod_cast p) (h.boost _ hi) ((h.table _ hi d).sum l s b)
  · intro l a s b
    rw [pay_flip A i d l,pay_flip A i d a,pay_as safe,pay_as safe]
    exact (safe (!d) b s l a).1
  · intro l s a b
    rw [pay_as safe,pay_as safe]
    exact (safe d l s a b).1
  · intro sm l s a b
    rw [pay_as safe,pay_as safe]
    exact (safe d l s a b).2.1 sm

theorem pay_quiet (h : Good A n) (hi : live A i) (off : silent A i d) (l s a b : Bool) :
    (paySite A i d).F l s a = (paySite A i d).F l s b := by
  by_cases safe : eligible A i
  · rw [pay_as safe,pay_as safe]
    exact (safe d l s a b).2.2 (h.quiet hi off _ _ _ _) (h.quiet hi off _ _ _ _)
  · rw [pay_plain safe]
    exact h.quiet hi off _ _ _ _

end Burnside253.Incoming
