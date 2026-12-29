-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushFew
import Burnside253.CushCount
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

namespace Contact
variable {x : Descending.State}

theorem no_free_high [Stable T] (ct : Contact g l x)
    (ix : Index (nextRoots T one) N p O)
    (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (lb : 195 ≤ n) (core : Essential (nextRoots T one) Y.w (v j) (Y.s j))
    (lt : On K (j-1)) (gt : On K (j+1)) (miss : Missing N K (g.v x) Y j)
    (high : Incoming.StrongPeak C n j) (free : (g.fee x K Y j).card = 0) : False := by
  obtain ⟨a,gap⟩ := (g.valid x).toOrdered.gap (M:=Y.s j)
    (fun i hi e => miss.2 i ⟨hi,miss.1,e⟩)
  have site : InCut N K (g.v x) Y a j := ⟨miss.1,gap⟩
  obtain ⟨b,d,yes,left,right,small⟩ := ct.free_turn il Stable.mix ix site core lt gt free
  have live' := hl.isOn.mpr miss.1
  have bound : (entry C j).F b false d < 51*((entry C j).p:ℤ) := by
    rw [hl.reading _ live',hl.period _ live'];exact_mod_cast small
  obtain ⟨e,f,big⟩ : ∃ e f, ((n:ℤ)-44)*((entry C j).p:ℤ) < (entry C j).F e false f + (entry C j).F e false f := by
    by_contra! no
    rcases high.1 with ⟨r,lo⟩|⟨l,lo⟩
    · have := no false r;have := no true r;omega
    have := no l false;have := no l true;omega
  have pos := mul_le_mul_of_nonneg_right (show (195:ℤ) ≤ n by omega)
    (Int.natCast_nonneg (entry C j).p)
  rw [sub_mul] at big
  have tbl := hl.force_valid.table _ live' true
  have loud : ¬ Descending.silent C (j-1) true := by
    intro silent
    have prev := Incoming.silent_reversed (hl.isOn.mpr lt)
      (by rw [Nat.sub_add_cancel miss.1.1];exact live')
    rw [Nat.sub_add_cancel miss.1.1] at prev
    have eq := hl.force_valid.toGood.quiet live' (prev.mpr silent) f false e b
    have le := tbl.col b false f d
    simp only [Descending.site,Bool.false_eq_true,↓reduceIte] at eq le
    omega
  have next : ¬ Descending.silent C j true := by
    intro silent
    have eq := hl.force_valid.toGood.quiet live' silent e false f d
    have le := tbl.row e b false d
    simp only [Descending.site,Bool.false_eq_true,↓reduceIte] at eq le
    omega
  exact ct.no_exposed ix il hl lt gt loud next miss lb high.1
    (fun a b small => high.2.2 a b (by omega))

end Contact
#print axioms Contact.no_free_high
end Burnside253.Paths.Track
