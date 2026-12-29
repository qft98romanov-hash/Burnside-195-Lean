-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.AxisSolve

/-! Two indexed chains may have different lengths. A partial matching
tracks precisely the switches available on both sides of a comparison. -/
namespace Burnside253.Incoming
open Descending
variable {A B : Chain} {R : ℕ → ℕ → Prop} {i j t u : ℕ} {d : Bool}

def Together (R : ℕ → ℕ → Prop) (a b : State) : Prop :=
  (∀ i j, R i j → a i = b j) ∧
  (∀ i, a i = true → ∃ j, R i j) ∧ (∀ j, b j = true → ∃ i, R i j)

def linearly (A : Chain) : Prop :=
  ∀ i, live A i → ∀ s, (entry A i).F true s true + (entry A i).F false s false =
                       (entry A i).F true s false + (entry A i).F false s true

def readAt (A : Chain) (a : State) (i : ℕ) :=
  (entry A i).F (a (i-1)) (a i) (a (i+1))

structure Paired (A B : Chain) (R : ℕ → ℕ → Prop) : Prop where
  places : ∀ i j, R i j → live A i ∧ live B j
  unique : ∀ i j t u, R i j → R t u → (i = t ↔ j = u)
  period : ∀ i j, R i j → (entry A i).p = (entry B j).p
  lin : linearly A
  lin' : linearly B
  same : ∀ a b, Together R a b → ∀ i j, R i j → readAt A a i = readAt B b j

def switch (i : ℕ) (s : Bool) : State := fun j => if j = i then s else false

def duo (i t : ℕ) (s r : Bool) : State :=
  fun j => if j = i then s else switch t r j

namespace Paired
variable (h : Paired A B R)
include h

theorem flip : Paired B A (fun i j => R j i) := by
  refine ⟨fun _ _ e => (h.places _ _ e).symm,
    fun _ _ _ _ e f => (h.unique _ _ _ _ e f).symm,
    fun _ _ e => (h.period _ _ e).symm,h.lin',h.lin,?_⟩
  intro a b t i j e
  exact (h.same b a ⟨fun _ _ f => (t.1 _ _ f).symm,t.2.2,t.2.1⟩ j i e).symm

theorem pair_duo (e : R i j) (f : R t u) (s r : Bool) :
    Together R (duo i t s r) (duo j u s r) := by
  refine ⟨?_,?_,?_⟩
  · intro a b ab
    simp only [duo,switch,h.unique _ _ _ _ ab e,h.unique _ _ _ _ ab f]
  · intro a h₁
    by_cases p : a=i
    · exact ⟨_,p.symm ▸ e⟩
    by_cases q : a=t
    · exact ⟨_,q.symm ▸ f⟩
    simp [duo,switch,p,q] at h₁
  · intro a h₁
    by_cases p : a=j
    · exact ⟨_,p.symm ▸ e⟩
    by_cases q : a=u
    · exact ⟨_,q.symm ▸ f⟩
    simp [duo,switch,p,q] at h₁

end Paired

private theorem read_duo (hi : live A i) (d s r : Bool) :
    readAt A (duo i (next i d) s r) i = (site A i d).F false s r := by
  have p := hi.1
  cases d <;> simp [readAt,site,next,duo,switch,show i-1 ≠ i by omega,
    show i-1 ≠ i+1 by omega,show i+1 ≠ i-1 by omega]

private theorem read_far (hi : live A i) (ne : t ≠ i-1) (ne' : t ≠ i+1) (s r : Bool) :
    readAt A (duo i t s r) i = (entry A i).F false s false := by
  have p := hi.1
  simp [readAt,duo,switch,ne.symm,ne'.symm,show i-1 ≠ i by omega]

theorem linear_flat (h : linearly A) (hi : live A i)
    (eq : ∀ s, (site A i d).F false s false = (site A i d).F false s true) :
    flat (site A i d) := by
  intro l s
  cases l
  · exact eq s
  have a := h _ hi s
  have b := eq s
  cases d <;> simp only [site,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> omega

namespace Paired
variable (h : Paired A B R)
include h

theorem width (e : R i j) (f : R (next i d) (next j d)) (s r : Bool) :
    (site A i d).F false s r = (site B j d).F false s r := by
  obtain ⟨a,b⟩ := h.places _ _ e
  rw [← read_duo a,← read_duo b]
  exact h.same _ _ (h.pair_duo e f _ _) _ _ e

theorem flat_of_gap (e : R i j) (f : R (next i d) u) (l : u ≠ j-1) (r : u ≠ j+1) :
    flat (site A i d) := by
  obtain ⟨a,b⟩ := h.places _ _ e
  apply linear_flat h.lin a
  intro s
  have val (z) := h.same _ _ (h.pair_duo e f s z) _ _ e
  simp only [read_duo a,read_far b l r] at val
  exact (val false).trans (val true).symm

theorem flat_iff (e : R i j) (f : R (next i d) (next j d)) :
    flat (site A i d) ↔ flat (site B j d) := by
  obtain ⟨a,b⟩ := h.places _ _ e
  constructor
  · intro v
    apply linear_flat h.lin' b
    intro s
    rw [← h.width e f,← h.width e f,v]
  · intro v
    apply linear_flat h.lin a
    intro s
    rw [h.width e f,h.width e f,v]

theorem quiet (e : R i j) (f : R (next i d) (next j d)) :
    silent A i d ↔ silent B j d := by
  obtain ⟨a,b⟩ := h.places _ _ f
  have l := (h.places _ _ e).1.1
  have r := (h.places _ _ e).2.1
  have flip : R (next (next i d) (!d)) (next (next j d) (!d)) := by
    cases d <;> simp [next,Nat.sub_add_cancel l,Nat.sub_add_cancel r,e]
  simp only [silent,a,b,not_true_eq_false,false_or,h.flat_iff e f,h.flat_iff f flip]

end Paired
end Burnside253.Incoming

