-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewRepeat
import Burnside253.PaidSync

/-! Consecutive matching in a second indexing of the output.
The cells repeat there, while the first discrepancy was detected
in the original indexing. A change of bit names connects the two tests. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

variable {R : ℕ → ℕ → Prop} {c d : ℕ}

def PaidBlock (A C : Chain) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ {i j}, R i j → R (i-1) (j-1) → R (i+1) (j+1) →
    (paySite A i true).F = (paySite C j true).F

theorem Paired.block_cell (p : Paired A C R) (pay : PaidBlock A C R) (mid : R i a)
    (prev : R (i-1) (a-1)) (after : R (i+1) (a+1)) :
    atSite A i true = atSite C a true := by
  change Cell.mk (Site.mk (entry A i).p (entry A (i+1)).p (paySite A i true).F)
    (entry A (i-1)).p = Cell.mk (Site.mk (entry C a).p (entry C (a+1)).p (paySite C a true).F)
    (entry C (a-1)).p
  rw [pay mid prev after,p.period _ _ mid,p.period _ _ prev,p.period _ _ after]


namespace PrefixMatch
variable (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j < u → ∃ t, R j t)
include h fixed head lo p ord full

theorem follow (start : i ≤ t) (hit : R t a) (ok : t+d < u) :
    R (t+d) (a+d) := by
  induction d with
  | zero => exact hit
  | succ d ih =>
    have before := ih (by omega)
    have seen := h.seen_all fixed lo head (show i ≤ t+d by omega) (by omega)
    have snd := (h.seen_next fixed (show 0 < t+d by omega) (show t+d+1 < u by omega) seen).1
    obtain ⟨v,hv⟩ := full (t+d+1) (by omega) ok
    by_contra bad
    exact snd (((relabel_mirror A (solve A n)).silent_iff
      (p.places _ _ before).1 true).mp (p.silent_gap (d:=true) ord before hv bad))

theorem range (start : i ≤ t) (hit : R t a) (last : R b c) (stop : b < u) (le : a ≤ c) :
    t+(c-a) = b := by
  have tb : t ≤ b := le_of_not_gt fun gt => le.not_gt ((ord _ _ _ _ last hit).mp gt)
  have pair := h.follow fixed head lo p ord full start hit (show t+(b-t) < u by omega)
  rw [Nat.add_sub_of_le tb] at pair
  have := (p.unique _ _ _ _ pair last).mp rfl
  omega

theorem block (first : R i a) (last : R b c) (stop : b < u)
    (low : a ≤ j) (high : j ≤ c) : ∃ t, i ≤ t ∧ t < u ∧ R t j := by
  have eq := h.range fixed head lo p ord full le_rfl first last stop (by omega)
  have hit := h.follow fixed head lo p ord full le_rfl first (show i+(j-a) < u by omega)
  rw [Nat.add_sub_of_le low] at hit
  exact ⟨_,by omega,by omega,hit⟩

theorem block_limit (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R) (start : i ≤ t) (hit : R t a)
    (last : R b c) (stop : b < u) (per : Repeated C a (a+4*r) r) :
    c < a+4*r := by
  by_contra! short
  have hr := per.pos
  have eq := h.range fixed head lo p ord full start hit last stop (by omega)
  have align (j : ℕ) (hj : j ≤ 4*r) := h.follow fixed head lo p ord full start hit
    (show t+j < u by omega)
  have cells (j : ℕ) (lj : 0 < j) (hj : j < 4*r) :
      atSite (relabel A (solve A n)) (t+j) true = atSite C (a+j) true := by
    apply p.block_cell pay (align _ hj.le)
    · rw [show t+j-1 = t+(j-1) by omega,show a+j-1 = a+(j-1) by omega]
      exact align _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact align _ hj
  apply h.no_repeat v fixed lo head (solve A n) start hr (by omega)
  · have e := p.period _ _ (align r (by omega))
    have f := p.period _ _ hit
    rw [(relabel_mirror A (solve A n)).periods] at e f
    exact e.trans ((per.per a le_rfl (by omega)).trans f.symm)
  · intro j lj hj
    have l := cells (j-t) (by omega) (by omega)
    have z := cells (j+r-t) (by omega) (by omega)
    rw [Nat.add_sub_of_le lj.le] at l
    rw [Nat.add_sub_of_le (show t ≤ j+r by omega),
      show a+(j+r-t) = a+(j-t)+r by omega] at z
    exact z.trans ((per.cell (by omega) (by omega)).trans l.symm)

end PrefixMatch
end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain)
open Incoming (PaidBlock relabel)
variable {m n k N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

theorem Contact.paidBlock (c : Contact g f x) (h : Records g A) (hf : Records f B) :
    PaidBlock (relabel A x) B (MatchSites N M (g.v x) Y) := by
  intro i j e prev nxt
  funext l s r
  exact c.paid h hf e l s r (fun k => (k prev).elim) (fun k => (k nxt).elim)

end Burnside253.Paths.Track
