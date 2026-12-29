-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Paired

/-! Missing sites can be suppressed. Neighbours brought together by
such a suppression cannot interact if they are separated on the other side. -/
namespace Burnside253.Incoming
open Descending
variable {A B : Chain} {n : ℤ} {R : ℕ → ℕ → Prop} {i j t u : ℕ} {d : Bool}

def OrderedPairs (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i j t u, R i j → R t u → (i < t ↔ j < u)

def Pinned (A : Chain) (n : ℤ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i, live A i → (∀ j, ¬R i j) →
    solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b

theorem pin_of_small (h : Valid A n) (hn : 210 ≤ n)
    (small : ∀ i, live A i → (∀ j, ¬R i j) →
      ∃ a, a i = false ∧ readAt A a i < 52*(entry A i).p) :
    Pinned A n R := by
  intro i hi miss
  obtain ⟨a,s,r⟩ := small i hi miss
  rw [readAt,s] at r
  obtain ⟨p,q⟩ := h.forced53 hi hn (s:=false) (l:=a (i-1)) (b:=a (i+1)) r
  exact ⟨p,fun d k b => by rw [q];cases b <;> rfl⟩

namespace Paired
variable (h : Paired A B R)
include h

theorem at_zero (e : R i j) (s : Bool) :
    (entry A i).F false s false = (entry B j).F false s false := by
  have a := (h.places _ _ e).1.1
  have b := (h.places _ _ e).2.1
  simpa [readAt,duo,switch,show i-1 ≠ i by omega,show j-1 ≠ j by omega] using
    h.same _ _ (h.pair_duo e e s false) _ _ e

theorem table (e : R i j) (l s r : Bool)
    (hl : ¬R (i-1) (j-1) → l = false) (hr : ¬R (i+1) (j+1) → r = false) :
    (entry A i).F l s r = (entry B j).F l s r := by
  have a := h.at_zero e s
  have left : (entry A i).F l s false = (entry B j).F l s false := by
    by_cases u : R (i-1) (j-1)
    · exact h.width (d:=false) e u s l
    rw [hl u,a]
  have right : (entry A i).F false s r = (entry B j).F false s r := by
    by_cases u : R (i+1) (j+1)
    · exact h.width (d:=true) e u s r
    rw [hr u,a]
  have x := h.lin _ (h.places _ _ e).1 s
  have y := h.lin' _ (h.places _ _ e).2 s
  cases l <;> cases r <;> omega

theorem silent_gap (ord : OrderedPairs R) (e : R i j) (f : R (next i d) u)
    (gap : ¬R (next i d) (next j d)) : silent A i d := by
  have p := (h.places _ _ e).1.1
  have q := (h.places _ _ e).2.1
  have off : u ≠ next j d := fun eq => gap (eq ▸ f)
  have a := ord _ _ _ _ e f
  have b := ord _ _ _ _ f e
  have sep : u+1 < j ∨ j+1 < u := by
    cases d <;> simp [next] at a b off <;> omega
  have rev : R (next (next i d) (!d)) j := by
    cases d <;> simp [next,Nat.sub_add_cancel p,e]
  exact .inr ⟨h.flat_of_gap e f (by omega) (by omega),
    h.flat_of_gap f rev (by omega) (by omega)⟩

theorem fixed_side (ord : OrderedPairs R) (pin : Pinned A n R) (e : R i j)
    (gap : ¬R (next i d) (next j d)) :
    silent A i d ∨ (live A (next i d) ∧ solve A n (next i d) = false ∧
      ∀ k b, request n (walk A (next i d) d) k b = !b) := by
  by_cases on : live A (next i d)
  · by_cases there : ∃ u, R (next i d) u
    · obtain ⟨u,f⟩ := there
      exact .inl (h.silent_gap ord e f gap)
    have s := pin _ on (fun j v => there ⟨j,v⟩)
    exact .inr ⟨on,s.1,s.2 d⟩
  exact .inl (.inl on)

end Paired
end Burnside253.Incoming

