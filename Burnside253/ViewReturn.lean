-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewCount
import Burnside253.CoreReturn
import Burnside253.Carried
import Burnside253.RichGap
import Burnside253.ViewTail
import Burnside253.ViewFirst

/-! If all turned sites remain on the list then we can undo all
turns in the output cube. Every new site then has width below 52. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}

theorem Contact.returned [Stable T] (c : Contact g f x) (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q Y) (hf : Records f C) (lb : 195 ≤ n)
    {a b : ℕ} (start : 0 < a) (bound : b ≤ M)
    (core : ∀ j, a < j → j < b → Essential (nextRoots T hn) Y.w (q j) (Y.s j))
    (all : ∀ i, On N i → x i = true → ∃ j, MatchSites N M (g.v x) Y i j) :
    Incoming.Returned C (MatchSites N M (g.v x) Y) a b := by
  classical
  let R := MatchSites N M (g.v x) Y
  let z : State := fun j => decide (∃ i, R i j ∧ x i = true)
  have crit j : z j = true ↔ ∃ i, R i j ∧ x i = true := decide_eq_true_iff
  have support (j : ℕ) (hj : z j = true) : ∃ i, R i j := by
    obtain ⟨i,v,_⟩ := (crit j).mp hj
    exact ⟨_,v⟩
  have bits : MatchBits N M (g.v x) Y x z := by
    refine ⟨?_,all,fun j _ => support j⟩
    intro i j e
    apply Bool.eq_iff_iff.mpr
    rw [crit]
    constructor
    · exact fun b => ⟨i,e,b⟩
    rintro ⟨t,r,b⟩
    rw [e.left_unique r (g.valid x).toOrdered,b]
  obtain ⟨word,same⟩ := c.after_iff bits
  have eq : renameBits x x = zero := by
    funext i
    unfold renameBits
    cases x i <;> rfl
  rw [eq,g.start] at word same
  intro j hj lo hi no
  have on := hf.isOn.mp hj
  constructor
  · have left : On M (j-1) := ⟨by omega,by omega⟩
    have right : On M (j+1) := ⟨by omega,by omega⟩
    obtain ⟨i,oi,bit,l,r,_⟩ := c.protected_triple iy Stable.mix ix (core _ lo hi)
      left on right (by omega) (by omega) ⟨on,fun i h => no i h⟩
    obtain ⟨t,m⟩ := all _ oi bit
    rw [m.2.2] at l r
    have := (iy.le_start left m.2.1).mpr l
    exact ⟨_,_,m,(iy.le_start m.2.1 right).mpr r,by omega⟩
  intro thick
  have bit : z j = false := by
    by_contra! b
    obtain ⟨i,v⟩ := support _ (Bool.eq_true_of_not_eq_false b)
    exact no _ v
  have missing : ¬f.mark z j 47 := by
    intro rich
    apply thick.1
    intro l r
    rw [hf.reading _ hj,hf.period _ hj]
    have short := f.dropped_row Stable.mix on g ix word.symm
      (fun i hi e => no i ((same _ _).mpr ⟨hi,on,e⟩)) rich
      (Cube.patch j l false r) (by simp [Cube.patch,bit])
    exact_mod_cast short.le
  have small : f.w z j < 48*q j :=
    lt_of_not_ge (fun w => missing (Marked.of_long ((f.valid z).bar _ on) w))
  have sm : Incoming.readAt C z j ≤ 48*(entry C j).p := by
    rw [hf.read_at on,hf.period _ hj]
    exact_mod_cast small.le
  rw [Incoming.readAt,bit] at sm
  apply thick.2 _ _ sm
  have low := hf.untagged on (x:=z) missing
  rw [bit] at low
  exact fun a r => hf.paid_low hf.force_valid hj lb (low a r)

theorem Contact.hit (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
    (hi : On N i) (long : 52*p i ≤ ((g.v x).s i).width) :
    ∃ j, MatchSites N M (g.v x) Y i j := by
  have bar := (g.valid x).bar i hi
  rw [c.word] at bar
  obtain ⟨j,hj,s,_⟩ := Pin.locate iy f.pin_start bar long
  exact ⟨_,hi,hj,congrArg Span.start s⟩

end Burnside253.Paths.Track
