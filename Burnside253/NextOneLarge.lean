-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextOneLargePeak
import Burnside253.SharpEdit

/-! With one strict phase the three central tables have the same
period. A non-silent edge forces adjacent sources. The exact
equal-period cost is less than 11 periods on either side. -/
namespace Burnside253.Incoming

open Descending
variable {A C : Chain} {n : ℤ} {i j t u b d : ℕ} {R : ℕ → ℕ → Prop}

theorem Repeated.one_entry (per : Repeated C t u 1)
    (lo : t < j) (hi : j < u) : entry C j = entry C (t+1) := by
  induction j,lo using Nat.le_induction with
  | base => rfl
  | succ j lo ih => exact (per.eq j lo hi).trans (ih (by omega))

theorem Repeated.one_loud (per : Repeated C t u 1)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (lo : t < j) (hi : j+1 < u) : ¬silent C j true := by
  obtain ⟨d,low,high,bad⟩ := loud
  intro quiet
  apply bad
  have valid : live C (j+1) := by
    by_contra no
    have emp : entry C (j+1) = blank := by simp [entry,no]
    have same := (per.one_entry (j:=d) low (by omega)).trans
      (per.one_entry (j:=j+1) (by omega) hi).symm
    have same' := (per.one_entry (j:=d+1) (by omega) high).trans
      (per.one_entry (j:=j+1) (by omega) hi).symm
    exact bad (.inr (by simp [flat,site,next,same,same',emp,blank]))
  have yes := quiet.resolve_left (not_not.mpr valid)
  right
  simp only [flat,site,next,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    per.one_entry lo (by omega),per.one_entry (j:=j+1) (by omega) hi,
    per.one_entry low (by omega),per.one_entry (j:=d+1) (by omega) high] at yes ⊢
  exact yes

theorem Paired.return_zero (pair : Paired (relabel A (solve A n)) C R)
    (mid : R i j) (prev : R (i-1) (j-1)) (nxt : R (i+1) (j+1)) :
    Sweep.len A Paths.zero i =
      (entry C j).F (solve A n (i-1)) (solve A n i) (solve A n (i+1)) := by
  rw [← pair.table mid _ _ _ (fun a => (a prev).elim) (fun a => (a nxt).elim),
    relabel_entry (pair.places _ _ mid).1]
  have off (z : Bool) : swap z z = false := by cases z <;> rfl
  simp only [Sweep.len,Paths.zero,site,↓reduceIte,relabelEntry,off]

theorem Paired.return_peak (pair : Paired (relabel A (solve A n)) C R)
    (mid : R i j) (prev : R (i-1) (j-1)) (nxt : R (i+1) (j+1))
    (ok : Valid A n) (hi : live A i) (act : solve A n i = true) :
    ∃ l r, (n-21)*((entry C j).p:ℤ) < 2*(entry C j).F l true r := by
  obtain ⟨l,r,big⟩ := best_peak ok hi
  have per := pair.period _ _ mid
  rw [(relabel_mirror A (solve A n)).periods] at per
  refine ⟨swap (solve A n (i-1)) l,swap (solve A n (i+1)) r,?_⟩
  rw [← per,← pair.table mid _ true _ (fun a => (a prev).elim) (fun a => (a nxt).elim),
    relabel_entry (pair.places _ _ mid).1]
  simp only [relabelEntry,swap_swap,act,show swap true true = false from rfl] at big ⊢
  exact big

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
variable {m n k N K t u i j b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {F G W : Wd m}

theorem Records.equal_edge (hl : Records l C) (hj : live C j)
    (d : Bool) (per : (entry C (next j d)).p = (entry C j).p) (a s b r : Bool) :
    (site C j d).F a s b < (site C j d).F a s r + 11*((entry C j).p:ℤ) - 1 := by
  have hp : 0 < (entry C j).p := (hl.force_valid.table j hj d).pos
  have cap : OverlapCap (nextRoots T one).family (site C j d).p
      (site C j d).q ((entry C j).p-1) := by
    intro x y start width hx hy px py ne mt
    change x.p = (entry C j).p at px
    change y.p = (entry C (next j d)).p at py
    have := (overlap hx hy ne mt).2.2 (by omega)
    omega
  have ed := (hl.edit hj d a s).edit l.rules.selected
  have cost := ed.exact_cost hp cap
  cases b <;> cases r <;> omega

theorem Records.equal_row (hl : Records l C) (hj : live C j)
    (left : (entry C (j-1)).p = (entry C j).p)
    (right : (entry C (j+1)).p = (entry C j).p) (a s b l r : Bool) :
    (entry C j).F a s b + 4 ≤ (entry C j).F l s r + 22*((entry C j).p:ℤ) := by
  have row := hl.equal_edge hj false left b s a l
  have col := hl.equal_edge hj true right l s b r
  simp only [site,Bool.false_eq_true,↓reduceIte] at row col
  omega


end Burnside253.Paths.Track
