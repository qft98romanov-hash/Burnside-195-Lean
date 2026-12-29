-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeftLimit
import Burnside253.TrimVisit
import Burnside253.IncomingShort
import Burnside253.ViewOutput

/-! A query entering the first internal site with arbitrary counter
uses at most three blocks. A chain of winning heads must instead
reach a non-increase within one block and start a query at zero, for
which two blocks suffice. Both estimates include the trimmed column. -/
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
open Paths.Track.Records (Trimmed)
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}

/-- The outermost query can use a column with only its zero bit shared. -/
def EndTest (A B : Chain) (n : ℤ) (u : ℕ) : Prop :=
  ∀ k s, request n (walk A u true) k s ≠ request n (walk B u true) k s →
    (atSite A u true).calc.Continues n (phase (atSite A u true) k) s

theorem end_test (pref : PrefixMatch A B (u+1)) : EndTest A B n u := by
  intro k s ne
  have pos := pref.lastA.1
  by_cases hu : 0 < u
  · have lt := Nat.lt_succ_self u
    rw [walk_eq (pref.liveA hu lt.le),walk_eq (pref.liveB hu lt.le),←pref.cell lt] at ne
    intro same
    rw [request,request,ite_eq_left same,ite_eq_left same] at ne
    exact ne rfl
  obtain rfl : u = 0 := by omega
  exact (ne rfl).elim

/-- The ordinary test immediately after the first non-increase
starts at counter zero, even when the head itself was reached late. -/
theorem starts_zero (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (lo : 0 < i) (hi : i+1 < u) (head : HeadChange A n i)
    (drop : (entry A (i+1)).p ≤ (entry A i).p) :
    ∃ s, request n (walk A (i+1) true) 0 s ≠ request n (walk B (i+1) true) 0 s := by
  have left : allow A n (solve A n) i false = allow B n zero i false := by
    have prev : next i false < u := by simp [next];omega
    funext s
    rw [allow_zero,allow]
    simp only [h.quiet hi,h.left prev,← h.read prev,← h.read (by omega : i < u)]
    rw [show next i false = i-1 from rfl]
    split
    · rfl
    split
    · next gt => rw [head.2.resolve_left gt.not_ge];cases s <;> rfl
    · rfl
  have diff : allow A n (solve A n) i true ≠ allow B n zero i true := by
    intro eq
    have opp : step A n (solve A n) i = step B n zero i := by
      simp only [step,h.liveA lo (by omega),h.liveB lo (by omega),↓reduceIte,left,eq,
        pick,optimal,basis,site,h.paidAt (i:=i) (by omega),h.read (i:=i) (by omega)]
    rw [← solve_eq,head.1,fixed _ (h.liveB lo (by omega))] at opp
    contradiction
  have cmp (b : Bool) : allow B n zero i true b = if silent A i true then !b
      else if (entry A i).p < (entry A (i+1)).p then !b else
        request n (walk B (i+1) true) 0 b := by
    simp only [allow_zero,← h.quiet hi,← h.read (i:=i) (by omega),← h.read (i:=next i true) hi]
    rfl
  by_contra! same
  apply diff
  funext b
  rw [cmp,allow,show next i true = i+1 from rfl,ite_eq_right drop.not_gt,
    ite_eq_right drop.not_gt,same]

theorem first_zero (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (lo : 0 < i) (last : i+r < u) (hr : 0 < r)
    (head : HeadChange A n i) (same : (entry A (i+r)).p = (entry A i).p) :
    ∃ v, i < v ∧ v ≤ i+r ∧ ∃ s,
      request n (walk A v true) 0 s ≠ request n (walk B v true) 0 s := by
  obtain ⟨z,l,hz,drop⟩ := drop_between (p:=fun j => (entry A j).p)
    (show i < i+r by omega) same
  suffices stop : ∃ j, i ≤ j ∧ j ≤ z ∧ HeadChange A n j ∧
      (entry A (j+1)).p ≤ (entry A j).p from by
    obtain ⟨j,lj,uj,hj,dj⟩ := stop
    exact ⟨j+1,by omega,by omega,h.starts_zero fixed (by omega) (by omega) hj dj⟩
  by_contra bad
  have all (j : ℕ) (low : i ≤ j) (le : j ≤ z) : HeadChange A n j := by
    induction j,low using Nat.le_induction with
    | base => exact head
    | succ j lj ih =>
      have ch := ih (by omega)
      have higher : (entry A j).p < (entry A (j+1)).p := by
        by_contra! nothi
        exact bad ⟨j,lj,by omega,ch,nothi⟩
      have left : allow A n (solve A n) j false = allow B n zero j false := by
        have prev : next j false < u := by simp [next];omega
        funext s
        rw [allow_zero,allow]
        simp only [h.quiet (i:=j) (by omega),h.left prev,← h.read prev,
          ← h.read (by omega : j < u)]
        rw [show next j false = j-1 from rfl]
        split
        · rfl
        split
        · next gt => rw [ch.2.resolve_left gt.not_ge];cases s <;> rfl
        · rfl
      refine ⟨Bool.eq_true_of_not_eq_false ?_,.inl (by simpa only [Nat.add_sub_cancel] using higher.le)⟩
      intro off
      have right : allow A n (solve A n) j true = allow B n zero j true := by
        funext s
        simp only [allow,← h.quiet (i:=j) (by omega),
          ← h.read (i:=j) (by omega),← h.read (i:=j+1) (by omega),
          show next j true = j+1 from rfl,higher,off,↓reduceIte]
        cases s <;> simp [zero]
      have opp : step A n (solve A n) j = step B n zero j := by
        simp only [step,h.liveA (show 0 < j by omega) (by omega),h.liveB (show 0 < j by omega)
          (by omega),↓reduceIte,left,right,pick,optimal,basis,site,h.paidAt (i:=j) (by omega),h.read (i:=j) (by omega)]
      rw [← solve_eq,ch.1,fixed _ (h.liveB (by omega) (by omega))] at opp
      contradiction
  exact bad ⟨z,l,le_rfl,all z l le_rfl,drop⟩

private theorem rename_cont (x : State) (liveA : live A i) {k : ℕ} {s : Bool}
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

private theorem through (x : State) {k : ℕ} {s : Bool}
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
  refine ⟨_,rename_cont x (alive j hj) (k:=idx T k j) (s:=v) ?_⟩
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


theorem no_repeat_three (v : Valid A n) (fixed : ZeroTest B n)
    (lo : 0 < i) (ch : HeadChange A n i)
    (x : State) (start : i ≤ t) (hr : 0 < r) (stop : t+3*r+1 ≤ u+1)
    (per : ∀ j, t < j → j+r < t+3*r+1 →
      atSite (relabel A x) (j+r) true = atSite (relabel A x) j true) : False := by
  have seen := pref.seen_all fixed lo ch (show i ≤ t+1 by omega) (by omega)
  rcases seen with head|⟨k,s,test⟩
  · have same : (entry A (t+1+r)).p = (entry A (t+1)).p := by
      have per' := congrArg (fun z : Cell => z.t.p) (per (t+1) (by omega) (by omega))
      change (entry (relabel A x) (t+1+r)).p = (entry (relabel A x) (t+1)).p at per'
      rw [(relabel_mirror A x).periods,(relabel_mirror A x).periods] at per'
      exact per'
    obtain ⟨j,lj,hj,s,test⟩ := pref.first_zero fixed (by omega) (by omega) hr head same
    apply through pref end' x test (d:=2*r) (by omega) (by omega) hr le_rfl (.inr rfl) _ v
    intro y hy
    rw [← Nat.add_assoc]
    exact per _ (by omega) (by omega)
  · apply through pref end' x test (d:=3*r) (by omega) (by omega) hr (by omega) (.inl le_rfl) _ v
    intro y hy
    rw [← Nat.add_assoc]
    exact per _ (by omega) (by omega)

end Burnside253.Incoming.PrefixMatch

