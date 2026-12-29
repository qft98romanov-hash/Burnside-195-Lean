import Burnside253.CubeCore
import Burnside253.GlueFlat
import Burnside253.HubRecognition
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastCost
import Burnside253.FastLoss
import Burnside253.FastRefine
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track
open Burnside253.Step (withRoots)
open Descending (Chain entry live site)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X : Wd m}

theorem TailChart.fixed_strip38 [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 162 ≤ n) (mem : X ∈ Decided.fixedWords T) :
    Strip T (withRoots T) 28 X := by
  obtain ⟨C,c⟩ := ChartOf.of_fixed mem
  have test := c.membership.mp mem
  obtain @⟨N,p,O,hn,_,g,ix,h,_⟩ := c
  rw [← g.start]
  apply h.state_fit ix (by omega)
  intro i hi
  have on := h.isOn.mp hi
  have f := h.full_loss test on
  have v := (g.next on (x:=zero) rfl).side.cost8 mix (by omega) g.rules.selected
  rw [g.start] at v
  have t : 2*(O.s i).width ≤ (n+28)*p i := by rw [Nat.add_mul];omega
  unfold Sweep.bound
  rw [h.length_at hi,g.start]
  change 2 * ((O.s i).width : ℤ) ≤ (↑n + 28) * ((entry C i).p : ℤ)
  rw [h.period i hi]
  exact_mod_cast t

theorem TailChart.fixed_strip35 [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 162 ≤ n) (odd : n%2=1) (mem : X ∈ Decided.fixedWords T) :
    Strip T (withRoots T) 27 X := by
  obtain ⟨C,c⟩ := ChartOf.of_fixed mem
  have test := c.membership.mp mem
  obtain @⟨N,p,O,hn,_,g,ix,h,_⟩ := c
  rw [← g.start]
  apply h.state_fit ix (by omega)
  intro i hi
  have on := h.isOn.mp hi
  let j := (n+25)/2
  have v := (g.next on (x:=zero) rfl).side.cost8 mix (by omega) g.rules.selected
  rw [g.start] at v
  have half := h.fixed_half (Incoming.zero_iff.mpr test) on (j:=j) (by unfold j;omega) (by unfold j;omega) (by omega)
  have eq := Nat.mul_le_mul_right (p i) (show (j+1)+(j+1) ≤ n+27 by unfold j;omega)
  rw [Nat.add_mul,Nat.add_mul n] at eq
  have t : 2*(O.s i).width ≤ (n+27)*p i := by rw [Nat.add_mul];omega
  unfold Sweep.bound
  rw [h.length_at hi,g.start]
  change 2 * ((O.s i).width : ℤ) ≤ (↑n + 27) * ((entry C i).p : ℤ)
  rw [h.period i hi]
  exact_mod_cast t
end Burnside253.Paths.Hub
