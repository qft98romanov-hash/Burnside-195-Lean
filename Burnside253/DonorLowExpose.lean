-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorLowPeak
import Burnside253.DonorLowRestore
import Burnside253.NextOneLarge

/-! A central payer restores to one entry in the repeated table. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


open Descending (State)
variable {x : State}

open Descending (silent)
namespace Contact
variable (ct : Contact g l x) (h : Records g A) (hl : Records l C)
include ct h hl

theorem no_intrusion [Stable T] (il : Index (nextRoots T one) K v Y) (pl : v c = v (c-1)) (pr : v c = v (c+1)) (ix : Index (nextRoots T one) N p O) (hit : MatchSites N K (g.v x) Y i c)
    (lo : On K (c-1)) (up : On K (c+1))
    (left : ¬silent C (c-1) true) (right : ¬silent C c true) :
    (On N (i-1) → x (i-1)=true → ((g.v x).s (i-1)).start ≤ (Y.s (c-1)).start) ∧
    (On N (i+1) → x (i+1)=true → (Y.s (c+1)).start ≤ ((g.v x).s (i+1)).start) := by
  let R := fun a b => MatchSites N K (g.v x) Y b a
  have flip := (ct.paired h hl).flip
  have ord : Incoming.OrderedPairs R := fun _ _ _ _ e f => (ct.order _ _ _ _ e f).symm
  have pos := hit.1.1
  have cpos := hit.2.1.1
  constructor
  · intro on _
    by_contra! gt
    apply left
    by_cases miss : Missing N K (g.v x) Y (c-1)
    · have mid := ct.no_hidden_edge (i:=i-1) (t:=c-1) il (by rw [Nat.sub_add_cancel cpos];exact pl.symm) ix hl lo
      rw [Nat.sub_add_cancel cpos] at mid
      exact (mid hit.2.1 (.inl miss) on gt
        (((g.valid x).lt _ _ on hit.1 (by omega)).trans_eq hit.2.2)).1
    have live' := hl.isOn.mpr lo
    have yes := (Incoming.silent_reversed live'
      (by rw [Nat.sub_add_cancel cpos];exact hl.isOn.mpr hit.2.1)).mp
    apply yes
    rw [Nat.sub_add_cancel cpos]
    obtain ⟨b,q⟩ : ∃ b, MatchSites N K (g.v x) Y b (c-1) := by
      by_contra! no
      exact miss ⟨lo,no⟩
    exact flip.silent_gap (d:=false) ord hit q (fun m => gt.ne' m.2.2)
  intro on _
  by_contra! lt
  apply right
  by_cases miss : Missing N K (g.v x) Y (c+1)
  · exact (ct.no_hidden_edge (t:=c) il pr ix hl hit.2.1 up (.inr miss) on
      (hit.2.2.symm.trans_lt ((g.valid x).lt _ _ hit.1 on (by omega))) lt).1
  obtain ⟨b,q⟩ : ∃ b, MatchSites N K (g.v x) Y b (c+1) := by
    by_contra! no
    exact miss ⟨up,no⟩
  exact flip.silent_gap (d:=true) ord hit q (fun m => lt.ne m.2.2)

variable (il : Index (nextRoots T one) K v Y)
    (per : Incoming.Repeated C t u 1)
    (ss : StrictShift Y v K F.length W.length t u 1)
    {a' b' : Bool}

include il ss per in
theorem central_pin [Stable T] (ix : Index (nextRoots T one) N p O) (miss : Missing N K (g.v x) Y j)
    (low : t+2 ≤ j) (high : j+2 ≤ u)
    (small : l.w (Cube.patch j a' false b') j < 51*v j)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (mch : MatchSites N K (g.v x) Y i c) (bit : x i=true)
    (near : j = c-1 ∨ j = c+1) (late : t+2 ≤ c) (early : c+2 ≤ u) :
    g.w (Cube.patch i false true false) i < 73*p i := by
  have on (y : ℕ) (a : t ≤ y) (b : y ≤ u) := (ss.range y ⟨a,b⟩).1
  have live' := hl.isOn.mpr miss.1
  have pos := miss.1.1
  have short : (entry C j).F a' false b' < 51*((entry C j).p:ℤ) := by
    rw [hl.reading _ live',hl.period _ live']
    exact_mod_cast small
  have before := on (c-1) (by omega) (by omega)
  have after := on (c+1) (by omega) (by omega)
  have pl := (ss.move (c-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel mch.2.1.1] at pl
  have pr := (ss.move c (by omega) (by omega)).2.2.symm
  obtain ⟨left,right⟩ := ct.no_intrusion h hl il pl pr ix mch before after
    (per.one_loud loud (by omega) (by omega)) (per.one_loud loud (by omega) (by omega))
  obtain ⟨a,b,pin⟩ := ct.restore_cell il h hl mch bit before after pl pr left right
    (by rcases near with rfl|rfl;exact .inl miss;exact .inr miss)
  rw [per.one_entry (j:=c) (by omega) (by omega),
    ←per.one_entry (j:=j) (by omega) (by omega)] at pin
  have before' := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel pos] at before'
  have row := hl.equal_row live' before' (per.per _ (by omega) (by omega)) a false b a' b'
  have eqp : (entry C j).p=p i := by
    rw [per.one_entry (j:=j) (by omega) (by omega),←per.one_entry (j:=c) (by omega) (by omega),
      hl.period _ (hl.isOn.mpr mch.2.1),mch.period (g.valid x).toOrdered l.pin_start ct.word]
  omega

end Contact
end Burnside253.Paths.Track
