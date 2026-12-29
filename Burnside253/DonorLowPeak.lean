-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextExposed
import Burnside253.NextOneLargePeak
import Burnside253.NextTwelve
import Burnside253.NextWindowHub

/-! A strict local minimum gets the central comparison. Else a non-silent
edge of non-increasing period gives a sharper upper bound for a missing
peak. Periodicity propagates both facts throughout the interior. -/
namespace Burnside253.Incoming.Repeated
open Descending
variable {C : Chain} {t u r c b : ℕ} {n : ℤ}

theorem fill_high (per : Repeated C t u r) (run : ∀ j, t < j → j < c → StrongPeak C n j)
    (many : t+r+1 ≤ c) (lo : t < b) (hi : b < u) : StrongPeak C n b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases first : b < c
    · exact run _ lo first
    have pos := per.pos
    have step := per.eq (b-r) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : r ≤ b)] at step
    have past := ih (b-r) (by omega) (by omega) (by omega)
    refine ⟨?_,?_⟩
    · unfold MeanPeak
      rw [step]
      exact past.1
    have same := per.thick_iff (j:=b-r) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : r ≤ b)] at same
    exact same.mpr past.2

theorem fill_loud (per : Repeated C t u r)
    (valid : ∀ j, t ≤ j → j ≤ u → live C j)
    (run : ∀ j, t < j → j < c → ¬silent C j true)
    (many : t+r+1 ≤ c) (lo : t < b) (hi : b+1 < u) : ¬silent C b true := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases first : b < c
    · exact run _ lo first
    have pos := per.pos
    have step := per.eq (b-r) (by omega) (by omega)
    have nxt := per.eq (b-r+1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : r ≤ b)] at step
    rw [show b-r+1+r = b+1 by omega] at nxt
    intro quiet
    apply ih (b-r) (by omega) (by omega) (by omega)
    have inside : live C (next b true) := valid (b+1) (by omega) (by omega)
    have flat' := quiet.resolve_left (not_not.mpr inside)
    right
    simp only [flat,site,next,Bool.not_true,Bool.false_eq_true,↓reduceIte,step,nxt] at flat' ⊢
    exact flat'

end Burnside253.Incoming.Repeated

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live silent next)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L E R U M V F G X Z W : Wd m}

theorem Contact.no_all_high [Hub.Stable T] {x : Descending.State} (ct : Contact g l x)
    (ix : Index (nextRoots T one) N p O) (hl : Records l C) (il : Index (nextRoots T one) K v Y)
    (absent : Missing N K (g.v x) Y b) (lt : t < b) (gt : b < u)
    (safe : t+2 ≤ b ∧ b+2 ≤ u) (lb : 195 ≤ n)
    (valid : ∀ j, t ≤ j → j ≤ u → live C j)
    (all : ∀ j, t < j → j < u → Incoming.StrongPeak C n j)
    (loud : ∀ j, t < j → j+1 < u → ¬silent C j true) : False := by
  refine ct.no_exposed (j:=b) ix il hl (hl.isOn.mp (valid _ (by omega) (by omega)))
    (hl.isOn.mp (valid _ (by omega) (by omega)))
    (loud _ (by omega) (by omega)) (loud _ (by omega) (by omega)) absent lb (all b lt gt).1 ?_
  intro l r small
  exact (all b lt gt).2.2 l r (by omega)

end Burnside253.Paths.Track
