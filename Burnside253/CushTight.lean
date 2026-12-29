-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushFirst
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
open Paths.Track.Records (Trimmed)
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}

private theorem rename_advance (x : State) (liveA : live A i) {k : ℕ} {s : Bool}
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

private theorem run_short (x : State) {k : ℕ} {s : Bool}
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
  refine ⟨_,rename_advance x (alive j hj) (k:=idx T k j) (s:=v) ?_⟩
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


variable (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u+1 → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u+1 → ¬ silent A j true)
include p ord full sound

include fixed head lo

theorem limit_padded (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R)
    (start : i ≤ t) (hit : R t a)
    (last : R b c) (stop : b ≤ u+1) (per : Repeated C (a-1) (a+3*r) r) :
    c < a+3*r := by
  by_contra! short
  have hr := per.pos
  have eq := range_closed p ord full sound start hit last stop (by omega)
  have a0 := (p.places _ _ hit).2.1
  obtain start|early := start.eq_or_lt
  swap
  · obtain ⟨q,hq⟩ := full (t-1) (by omega) (by omega)
    have before := (ord _ _ _ _ hq hit).mp (by omega)
    have diff := range_closed p ord full sound (show i ≤ t-1 by omega) hq hit (by omega) before.le
    obtain rfl : q = a-1 := by omega
    have old : Repeated C (a-1) (a-1+3*r+1) r := by
      rw [show a-1+3*r+1=a+3*r by omega]
      exact per
    have limit := pref.block_limit_tight end' fixed head lo p ord full sound v pay
      (show i ≤ t-1 by omega) hq last stop old
    omega
  subst t
  have align (j : ℕ) (hj : j ≤ 3*r) := follow_closed p ord full sound le_rfl hit
    (show i+j ≤ u+1 by omega)
  have cells (j : ℕ) (lj : 0 < j) (hj : j < 3*r) :
      atSite (relabel A (solve A n)) (i+j) true = atSite C (a+j) true := by
    apply p.block_cell pay (align _ hj.le)
    · rw [show i+j-1 = i+(j-1) by omega,show a+j-1 = a+(j-1) by omega]
      exact align _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact align _ hj
  have same : (entry A (i+r)).p = (entry A i).p := by
    have h1 := p.period _ _ hit
    have h2 := p.period _ _ (align r (by omega))
    rw [(relabel_mirror A (solve A n)).periods] at h1 h2
    exact h2.trans ((per.per a (by omega) (by omega)).trans h1.symm)
  obtain ⟨j,lj,hj,s,test⟩ := pref.first_zero fixed lo (by omega) hr head same
  apply run_short pref end' (solve A n) test (d:=2*r) (by omega) (by omega) hr le_rfl (.inr rfl) _ v
  intro y hy
  have l := cells (j+y-i) (by omega) (by omega)
  have z := cells (j+(y+r)-i) (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ j+y)] at l
  rw [Nat.add_sub_of_le (show i ≤ j+(y+r) by omega),
    show a+(j+(y+r)-i) = a+(j+y-i)+r by omega] at z
  exact z.trans ((per.cell (by omega) (by omega)).trans l.symm)

#print axioms limit_padded
end Burnside253.Incoming.PrefixMatch
