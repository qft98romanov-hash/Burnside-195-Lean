-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewOutput
import Burnside253.Price72

/-! Eight translates cannot fit after a first change.  The ordinary
request bounds the covered part. On the remaining part only one
original index can still be matched. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

variable {R : ℕ → ℕ → Prop} {c d : ℕ}

theorem PrefixMatch.seen72 (h : PrefixMatch A B u) (v : Valid A n) (w : Valid B n)
    (fixed : ZeroTest B n) (lb : 195 ≤ n) (lo : 0 < i) (hi : i < u) (ch : Seen A B n i)
    (low : ∀ l b, (entry A i).F l (solve A n i) b ≤ 72*(entry A i).p) : False := by
  rcases ch with head|test
  · rw [head.1,h.read hi] at low
    have eq := (w.forced72 (h.liveB lo hi.le) (by omega) low).1
    rw [zero_iff.mpr fixed] at eq
    contradiction
  obtain ⟨⟨k,s,c⟩,_⟩ := h.test_more lo hi test
  have key := v.force72 (h.liveA lo hi.le) (by omega) (d:=true) (s:=solve A n i) low k s
  exact c ((key false).trans (key true).symm)

def Thick (C : Chain) (j : ℕ) : Prop :=
  (¬ ∀ l b, (entry C j).F l false b ≤ 72*((entry C j).p:ℤ)) ∧
  ∀ l b, (entry C j).F l false b ≤ 48*((entry C j).p:ℤ) →
    (∀ y z, (paySite C j true).F y false z < (paySite C j true).F y true z) → False

theorem Repeated.thick_iff (p : Repeated C a b r) (lo : a < j) (hi : j+r < b) :
    Thick C (j+r) ↔ Thick C j := by
  unfold Thick
  have pay : paySite C (j+r) true = paySite C j true := congrArg Cell.t (p.cell lo hi)
  rw [p.eq j lo hi,pay]

/-- Only sites of the second list that have no first-list source
are required to be small when the corresponding bits are put back. -/
def Returned (C : Chain) (R : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ j, live C j → a < j → j < b → (∀ i, ¬R i j) →
    (∃ i t, R i t ∧ t ≤ j+1 ∧ j ≤ t+1) ∧ ¬Thick C j

theorem Returned.near (h : Returned C R a b) (on : live C j) (lo : a < j) (hi : j < b) :
    ∃ i t, R i t ∧ t ≤ j+1 ∧ j ≤ t+1 := by
  by_cases m : ∃ i, R i j
  · obtain ⟨i,v⟩ := m
    exact ⟨i,j,v,by omega,by omega⟩
  exact (h _ on lo hi (not_exists.mp m)).1

theorem Returned.hit (h : Returned C R a b) (on : live C j) (lo : a < j) (hi : j < b) (w : Thick C j) :
    ∃ i, R i j := by
  by_contra! bad
  exact (h _ on lo hi bad).2 w

namespace PrefixMatch
variable (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j < u → ∃ t, R j t)
include h fixed head lo p

theorem thick_image (v : Valid A n) (w : Valid B n) (lb : 195 ≤ n)
    (pay : PaidBlock (relabel A (solve A n)) C R)
    (start : i ≤ t) (stop : t < u) (mid : R t a)
    (prev : R (t-1) (a-1)) (nxt : R (t+1) (a+1)) : Thick C a := by
  have seen := h.seen_all fixed lo head start stop
  have per := p.period _ _ mid
  rw [(relabel_mirror A (solve A n)).periods] at per
  have table (l b : Bool) : (entry C a).F l false b =
      (entry A t).F (swap (solve A n (t-1)) l) (solve A n t) (swap (solve A n (t+1)) b) := by
    rw [← p.table mid l false b (fun f => (f prev).elim) (fun f => (f nxt).elim),
      relabel_entry (p.places _ _ mid).1]
    change (entry A t).F _ (swap _ false) _ = _
    have eq (x : Bool) : swap x false = x := by cases x <;> rfl
    rw [eq]
  constructor
  · intro low
    apply h.seen72 v w fixed lb (by omega) stop seen
    intro l b
    have x := low (swap (solve A n (t-1)) l) (swap (solve A n (t+1)) b)
    rw [←per,table,swap_swap,swap_swap] at x
    exact x
  intro l b low all
  rw [←per,table] at low
  apply h.seen_bound v w fixed lb (by omega) stop seen _ _ low
  intro e f
  have z := all (swap (solve A n (t-1)) e) (swap (solve A n (t+1)) f)
  rw [←pay mid prev nxt,(relabel_mirror A (solve A n)).pay_words (p.places _ _ mid).1,
    (relabel_mirror A (solve A n)).pay_words (p.places _ _ mid).1] at z
  have sf (x : Bool) : swap x false = x := by cases x <;> rfl
  have st (x : Bool) : swap x true = !x := by cases x <;> rfl
  change (paySite A t true).F (swap (solve A n (t-1)) (swap (solve A n (t-1)) e))
    (swap (solve A n t) false) (swap (solve A n (t+1)) (swap (solve A n (t+1)) f)) <
    (paySite A t true).F (swap (solve A n (t-1)) (swap (solve A n (t-1)) e))
    (swap (solve A n t) true) (swap (solve A n (t+1)) (swap (solve A n (t+1)) f)) at z
  simpa only [swap_swap,sf,st] using z

include ord full

theorem no_eight (v : Valid A n) (w : Valid B n) (lb : 195 ≤ n)
    (pay : PaidBlock (relabel A (solve A n)) C R)
    (first : R i c) (earlier : c ≤ a) (last : ∀ t b, R t b → t ≤ u)
    (back : Returned C R a (a+7*r)) (endOn : live C (a+7*r))
    (per : Repeated C a (a+7*r) r) : False := by
  have hr := per.pos
  have live' (j) (l : a ≤ j) (d : j ≤ a+7*r) : live C j :=
    ⟨per.start.trans_le l,d.trans endOn.2⟩
  have small : Repeated C a (a+4*r) r :=
    ⟨per.start,hr,fun _ l _ => per.per _ l (by omega),fun _ l _ => per.eq _ l (by omega)⟩
  have final (z j) (e : R z j) (high : a+4*r ≤ j) : z = u := by
    rcases (last _ _ e).eq_or_lt with eq|lt
    · exact eq
    obtain ⟨t,l,_,s⟩ := h.block fixed head lo p ord full first e lt earlier (by omega)
    exact ((h.block_limit fixed head lo p ord full v pay l s e lt small).not_ge high).elim
  obtain ⟨s,x,sx,xl,xh⟩ := back.near (live' (a+4*r+1) (by omega) (by omega)) (by omega) (by omega)
  obtain ⟨t,y,ty,yl,yh⟩ := back.near (live' (a+7*r-1) (by omega) (by omega)) (by omega) (by omega)
  have su := final _ _ sx (by omega)
  have tu := final _ _ ty (by omega)
  have xy := (p.unique _ _ _ _ sx ty).mp (su.trans tu.symm)
  have one : r = 1 := by omega
  subst r
  obtain ⟨z,o,zo,ol,oh⟩ := back.near (live' (a+3) (by omega) (by omega)) (by omega) (by omega)
  have zu : z < u := ((ord _ _ _ _ zo sx).mpr (by omega)).trans_eq su
  have hit (j) (l : a ≤ j) (d : j ≤ a+2) :=
    h.block fixed head lo p ord full first zo zu (show c ≤ j by omega) (by omega)
  obtain ⟨k,lk,hk,rk⟩ := hit (a+1) (by omega) (by omega)
  obtain ⟨b,b1,b2,rb⟩ := hit a le_rfl (by omega)
  obtain ⟨e,e1,e2,re⟩ := hit (a+2) (by omega) le_rfl
  have be := h.range fixed head lo p ord full b1 rb re e2 (by omega)
  have bk := h.range fixed head lo p ord full b1 rb rk hk (by omega)
  have key : Thick C (a+1) := by
    apply h.thick_image fixed head lo p v w lb pay lk hk rk
    · rwa [show k-1=b by omega,Nat.add_sub_cancel]
    · rwa [show k+1=e by omega]
  have adv (j : ℕ) (l : a < j) (d : j < a+6) :
      Thick C j → Thick C (j+1) := (per.thick_iff l (by omega)).mpr
  have key2 := adv _ (by omega) (by omega) key
  have key3 := adv _ (by omega) (by omega) key2
  have key4 := adv _ (by omega) (by omega) key3
  obtain ⟨z,hz⟩ := back.hit (live' (a+4) (by omega) (by omega)) (by omega) (by omega) key4
  have eq := final _ _ hz (by omega)
  have := (p.unique _ _ _ _ hz sx).mp (eq.trans su.symm)
  omega

end PrefixMatch
end Burnside253.Incoming
