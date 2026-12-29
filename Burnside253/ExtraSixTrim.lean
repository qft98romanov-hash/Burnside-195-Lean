-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrimVisit

/-! The final request at a trimmed table is enough to contradict a
periodic sequence of continuing requests. -/
namespace Burnside253.Incoming
open Adaptive Descending
open Paths.Track.Records (Trimmed)
variable {A B : Chain} {n : ℤ} {i j t r u a k m : ℕ} {s : Bool}

private theorem trim_visit (trim : Trimmed A B u) (lo : 0 < i) (stop : i+m ≤ u+1)
    (diff : request n (walk A i true) k s ≠ request n (walk B i true) k s) :
    let T := fun j => atSite A (i+j) true
    ∀ j, j < m → ∃ z, (T j).calc.Continues n (phase (T j) (idx T k j)) z := by
  let T := fun j => atSite A (i+j) true
  have visit (j : ℕ) (hj : j < m) : ∃ z,
      request n (walk A (i+j) true) (idx T k j) z ≠
      request n (walk B (i+j) true) (idx T k j) z := by
    induction j with
    | zero => exact ⟨s,diff⟩
    | succ j ih =>
      obtain ⟨v,ne⟩ := ih (by omega)
      have lt : i+j < u := by omega
      have liveA := trim.pref.liveA (by omega : 0 < i+j) lt.le
      rw [walk_eq liveA,walk_eq (trim.pref.liveB (by omega) lt.le),←trim.pref.cell lt] at ne
      rw [request,request] at ne
      split at ne
      · exact (ne rfl).elim
      · rw [idx,← Nat.add_assoc]
        exact ⟨_,ne⟩
  intro _ j hj
  obtain ⟨v,ne⟩ := visit j hj
  refine ⟨v,?_⟩
  change (atSite A (i+j) true).calc.Continues n (phase (atSite A (i+j) true) (idx T k j)) v
  have le : i+j ≤ u := by omega
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at ne ⊢
    exact trim.continues_at ne
  rw [walk_eq (trim.pref.liveA (by omega) lt.le),walk_eq (trim.pref.liveB (by omega) lt.le),←trim.pref.cell lt] at ne
  intro same
  change (atSite A (i+j) true).calc.pass _ _ _ false =
    (atSite A (i+j) true).calc.pass _ _ _ true at same
  rw [request,request,ite_eq_left same,ite_eq_left same] at ne
  exact ne rfl

theorem Repeated.interior_trim (rep : Repeated A i a r) (v : Valid A n)
    (last : i+2*r < a) (space : i+2*r = u)
    (test : PrefixMatch A B (u+1) ∨ Trimmed A B u) :
    EqualHead A B n i i := by
  rcases test with pref|trim
  · refine pref.interior v (r:=r) (t:=i) ⟨rep.start,rep.pos,?_,?_⟩ (by omega)
    · intro j lo hi
      exact rep.per j lo (by omega)
    · intro j lo hi
      exact rep.eq j lo (by omega)
  have pos := rep.pos
  have start := rep.start
  apply trim.pref.head start (by omega)
  intro s
  by_contra diff
  let T := fun j => atSite A (i+1+j) true
  have linked : Linked T r := by
    intro j _
    change (entry A (next ((i+1)+j) true)).p =
      (entry A ((i+1)+(j+1))).p ∧
      (entry A (next ((i+1)+(j+1)) false)).p = (entry A ((i+1)+j)).p
    simp [next,← Nat.add_assoc]
  apply no_two (T:=T) (n:=n) pos _ linked _
    (trim_visit trim (by omega) (by omega) diff)
  · intro j hj
    unfold T
    rw [← Nat.add_assoc]
    exact rep.cell (by omega) (by omega)
  · intro j hj
    exact pay_good v.toGood (trim.pref.liveA (by omega : 0 < i+1+j) (by omega)) true

theorem Repeated.before_trim (rep : Repeated A t a r) (v : Valid A n)
    (last : t+3*r < a) (space : t+3*r = u)
    (test : PrefixMatch A B (u+1) ∨ Trimmed A B u) (lo : 0 < i) (hi : i ≤ t) :
    EqualHead A B n i i := by
  rcases test with pref|trim
  · refine pref.before v (r:=r) (t:=t) ⟨rep.start,rep.pos,?_,?_⟩ (by omega) lo hi
    · intro j lo hi
      exact rep.per j lo (by omega)
    · intro j lo hi
      exact rep.eq j lo (by omega)
  have pos := rep.pos
  have start := rep.start
  apply trim.pref.head lo (by omega)
  intro s
  apply trim.pref.back hi (by omega) _ 0 s
  intro k z
  by_contra diff
  let T := fun j => atSite A (t+1+j) true
  have linked : Linked T r := by
    intro j _
    change (entry A (next ((t+1)+j) true)).p =
      (entry A ((t+1)+(j+1))).p ∧
      (entry A (next ((t+1)+(j+1)) false)).p = (entry A ((t+1)+j)).p
    simp [next,← Nat.add_assoc]
  apply no_three (T:=T) (J:=idx T k) (n:=n) pos _ linked (fun _ _ => rfl) _
    (trim_visit trim (by omega) (by omega) diff)
  · intro j hj
    unfold T
    rw [← Nat.add_assoc]
    exact rep.cell (by omega) (by omega)
  · intro j hj
    exact pay_good v.toGood (trim.pref.liveA (by omega : 0 < t+1+j) (by omega)) true

end Burnside253.Incoming
