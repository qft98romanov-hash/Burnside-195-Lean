-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextTightQuery

/-! Four equal periods at the leading edge of a query. The query
cannot begin at the first one. Its predecessor interacts with the
first site, and that site's incoming cell differs from the next. -/
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d s : ℕ}
    {R : ℕ → ℕ → Prop}
private theorem edge_cont (x : State) (liveA : live A i) {k : ℕ} {s : Bool}
    (go : (atSite A i true).calc.Continues n (phase (atSite A i true) k) s) :
    (atSite (relabel A x) i true).calc.Continues n
      (phase (atSite (relabel A x) i true) k) (swap (x i) s) := by
  have mir := relabel_mirror A x
  have liveX := (mir.places i).mpr liveA
  have phase' := (mirror_clock mir liveX true k).1
  unfold Site.Continues
  rw [phase',mirror_pass mir liveX,mirror_pass mir liveX]
  simp only [swap_swap,swap_none,id_eq]
  cases bit : x (next i true)
  · exact go
  · exact Ne.symm go


variable (pref : PrefixMatch A B u) (end' : EndTest A B n u)
include pref end'

private theorem edge_through (x : State) {k : ℕ} {s : Bool}
    (diff : request n (walk A i true) k s ≠ request n (walk B i true) k s)
    (lo : 0 < i) (stop : i+d ≤ u+1) (hr : 0 < r) (space : 2*r ≤ d)
    (mode : 3*r ≤ d ∨ k = 0)
    (per : ∀ j, j+r < d → atSite (relabel A x) (i+(j+r)) true =
      atSite (relabel A x) (i+j) true) (good : Valid A n) : False := by
  let T := fun j => atSite (relabel A x) (i+j) true
  have visit (j : ℕ) (hj : j < d) : ∃ z,
      request n (walk A (i+j) true) (idx T k j) z ≠
      request n (walk B (i+j) true) (idx T k j) z := by
    induction j with
    | zero => exact ⟨s,diff⟩
    | succ j ih =>
      obtain ⟨v,ne⟩ := ih (by omega)
      have lt : i+j < u := by omega
      have liveA := pref.liveA (by omega : 0 < i+j) lt.le
      have liveX := ((relabel_mirror A x).places _).mpr liveA
      have clock : tick (T j) = tick (atSite A (i+j) true) :=
        (mirror_clock (relabel_mirror A x) liveX true 0).2
      rw [walk_eq liveA,walk_eq (pref.liveB (by omega) lt.le),←pref.cell lt] at ne
      rw [request,request] at ne
      split at ne
      · exact (ne rfl).elim
      · rw [idx,clock,← Nat.add_assoc]
        exact ⟨_,ne⟩
  have linked : Linked T r := by
    intro j _
    change (entry (relabel A x) (next (i+j) true)).p =
      (entry (relabel A x) (i+(j+1))).p ∧
      (entry (relabel A x) (next (i+(j+1)) false)).p = (entry (relabel A x) (i+j)).p
    simp [next,← Nat.add_assoc]
  have alive (j : ℕ) (hj : j < d) := pref.liveA (by omega : 0 < i+j) (by omega)
  have tables (j : ℕ) (hj : j < d) : (T j).t.Good n :=
    pay_good (good.relabel x).toGood (((relabel_mirror A x).places _).mpr (alive j (by omega))) true
  suffices cont : ∀ j, j < d → ∃ b, (T j).calc.Continues n (phase (T j) (idx T k j)) b from by
    rcases mode with big|rfl
    · exact no_three (J:=idx T k) hr (fun j hj => per j (by omega)) linked (fun _ _ => rfl)
        (fun j hj => tables _ (by omega)) (fun j hj => cont _ (by omega))
    · exact no_two hr (fun j hj => per j (by omega)) linked (fun j hj => tables _ (by omega))
        (fun j hj => cont _ (by omega))
  intro j hj
  obtain ⟨v,ne⟩ := visit j hj
  refine ⟨_,edge_cont x (alive j hj) (k:=idx T k j) (s:=v) ?_⟩
  have le : i+j ≤ u := by omega
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at ne ⊢
    exact end' _ _ ne
  rw [walk_eq (alive j hj),walk_eq (pref.liveB (by omega) lt.le),←pref.cell lt] at ne
  intro same
  change (atSite A (i+j) true).calc.pass _ _ _ false =
    (atSite A (i+j) true).calc.pass _ _ _ true at same
  rw [request,request,ite_eq_left same,ite_eq_left same] at ne
  exact ne rfl


theorem edge_four (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u+1 → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u+1 → ¬ silent A j true)
    (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R) (first : R i s) (bs : s ≤ a)
    (last : R (u+1) (a+3)) (per : Repeated C a (a+3) 1) :
    s < a ∧ live C (a-1) ∧ ¬silent C (a-1) true ∧ atSite C a true ≠ atSite C (a+1) true := by
  have len := range_closed p ord full sound le_rfl first last le_rfl (by omega)
  let z := i+(a-s)
  have zu : z+2=u := by unfold z; omega
  have iz : i ≤ z := by unfold z; omega
  have align (j : ℕ) (lj : s ≤ j) (hj : j ≤ a+3) : R (i+(j-s)) j := by
    have h := follow_closed p ord full sound le_rfl first (show i+(j-s) ≤ u+1 by omega)
    rwa [Nat.add_sub_of_le lj] at h
  have h₀ : R z a := align a bs (by omega)
  have h₁ : R (z+1) (a+1) := by
    rw [show z+1=i+(a+1-s) by unfold z; omega]
    exact align _ (by omega) (by omega)
  have h₂ : R (z+2) (a+2) := by
    rw [show z+2=i+(a+2-s) by unfold z; omega]
    exact align _ (by omega) (by omega)
  have h₃ : R (z+3) (a+3) := by rwa [show z+3=u+1 by omega]
  have c₁ := p.block_cell pay h₁ (by simpa using h₀) h₂
  have c₂ := p.block_cell pay h₂ (by simpa using h₁) h₃
  have dup : atSite (relabel A (solve A n)) (z+2) true =
      atSite (relabel A (solve A n)) (z+1) true :=
    c₂.trans ((per.cell (i:=a+1) (by omega) (by omega)).trans c₁.symm)
  have lt : s < a := by
    by_contra! bad
    have start : z = i := by unfold z; omega
    have p₁ := p.period _ _ h₁
    have p₀ := p.period _ _ h₀
    rw [(relabel_mirror A (solve A n)).periods] at p₁ p₀
    have drop : (entry A (z+1)).p ≤ (entry A z).p :=
      (p₁.trans ((per.per _ le_rfl (by omega)).trans p₀.symm)).le
    obtain ⟨b,ne⟩ := pref.starts_zero fixed (by omega) (by omega) (start.symm ▸ head) drop
    refine edge_through pref end' (solve A n) ne (r:=1) (d:=2) (by omega) (by omega)
      (by decide) (by decide) (.inr rfl) ?_ v
    intro j hj
    obtain rfl : j = 0 := by omega
    exact dup
  have prev : R (z-1) (a-1) := by
    rw [show z-1=i+(a-1-s) by unfold z; omega]
    exact align _ (by omega) (by omega)
  have first' : R (next (z-1) true) (next (a-1) true) := by
    rw [next,next,ite_eq_left rfl,ite_eq_left rfl,Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)]
    exact h₀
  have room : i ≤ z-1 := by unfold z; omega
  refine ⟨lt,(p.places _ _ prev).2,?_,?_⟩
  · intro quiet
    exact sound (z-1) room (by omega)
      (((relabel_mirror A (solve A n)).silent_iff (p.places _ _ prev).1 true).mp
        ((p.quiet (d:=true) prev first').mpr quiet))
  · intro same
    have eq := (p.block_cell pay h₀ prev h₁).trans (same.trans c₁.symm)
    apply pref.no_repeat_three end' v fixed lo head (solve A n) room (r:=1)
      (by decide) (by omega)
    intro j lj hj
    rcases (show j = z ∨ j = z+1 by omega) with rfl|rfl
    · exact eq.symm
    · exact dup

end Burnside253.Incoming.PrefixMatch
