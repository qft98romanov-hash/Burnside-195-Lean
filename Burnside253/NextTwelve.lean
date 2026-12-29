-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextTriples

/-! Two bounds on the size of a central interval.  If all places
have sources, four places are impossible. Without any matching
assumption divide twelve places into four disjoint triples. -/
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


variable {x : Descending.State}

def Centered (O : Config m) (N K : ℕ) (H Y : Config m)
    (U M : Wd m) (a b : ℕ) : Prop :=
  ∀ i j, MatchSites N K H Y i j → a ≤ j → j ≤ b → Meets U M (O.s i)

namespace Contact
variable (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (ix : Index (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V)
    (oa : On K a) (ob : On K b)
    (middle : Centered O N K (g.v x) Y U M a b)
include ct il ix word seam oa ob middle

theorem miss_four (len : a+3 ≤ b) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ Missing N K (g.v x) Y j := by
  by_contra bad
  have hit (j) (lo : a ≤ j) (hi : j ≤ b) :
      ∃ i, MatchSites N K (g.v x) Y i j := by
    by_contra! no
    exact bad ⟨j,lo,hi,⟨oa.1.trans_le lo,hi.trans ob.2⟩,no⟩
  obtain ⟨s₁,e₁⟩ := hit a le_rfl (by omega)
  obtain ⟨s₂,e₂⟩ := hit (a+1) (by omega) (by omega)
  obtain ⟨s₃,e₃⟩ := hit (a+2) (by omega) (by omega)
  obtain ⟨s₄,e₄⟩ := hit b (by omega) le_rfl
  have l := (ct.order _ _ _ _ e₁ e₂).mpr (by omega)
  have m := (ct.order _ _ _ _ e₂ e₃).mpr (by omega)
  have r := (ct.order _ _ _ _ e₃ e₄).mpr (by omega)
  have bound := seam.three ix word e₁.1 e₄.1 (middle _ _ e₁ le_rfl (by omega))
    (middle _ _ e₄ (by omega) le_rfl)
  omega

theorem no_twelve [Stable T] (core : ∀ j, a < j → j < b → Essential (nextRoots T one) Y.w (v j) (Y.s j)) (h : Records g A) (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V) : b < a+11 := by
  by_contra! len
  have on (j) (lo : a ≤ j) (hi : j ≤ b) : On K j := ⟨oa.1.trans_le lo,hi.trans ob.2⟩
  have tri (j) (lo : a ≤ j) (hi : j+2 ≤ b) :=
    h.triple ix ct il cost fitL fitR word (core (j+1) (by omega) (by omega)) (on j lo (by omega)) (on (j+1) (by omega) (by omega))
      (on (j+2) (by omega) hi) (by omega) (by omega)
      (fun i t m p q => middle i t m (by omega) (by omega))
  obtain ⟨s₁,h₁,e₁,_,r₁⟩ := tri a le_rfl (by omega)
  obtain ⟨s₂,h₂,_,l₂,r₂⟩ := tri (a+3) (by omega) (by omega)
  obtain ⟨s₃,h₃,_,l₃,r₃⟩ := tri (a+6) (by omega) (by omega)
  obtain ⟨s₄,h₄,e₄,l₄,_⟩ := tri (a+9) (by omega) (by omega)
  have order {i j z w} (hi : On N i) (hj : On N j)
      (right : ((g.v x).s i).start ≤ (Y.s z).start)
      (left : (Y.s w).start ≤ ((g.v x).s j).start)
      (lo : a ≤ z) (hi' : w ≤ b) (lt : z < w) : i < j := by
    have start := (il.strict (on z lo (by omega)) (on w (by omega) hi') lt).1
    have val := right.trans_lt (start.trans_le left)
    rcases lt_trichotomy i j with cut|rfl|op
    · exact cut
    · exact (lt_irrefl _ val).elim
    · exact (val.not_ge ((g.valid x).lt j i hj hi op).le).elim
  have l := order h₁ h₂ r₁ l₂ (by omega) (by omega) (by omega)
  have m := order h₂ h₃ r₂ l₃ (by omega) (by omega) (by omega)
  have r := order h₃ h₄ r₃ l₄ (by omega) (by omega) (by omega)
  have bound := seam.three ix word h₁ h₄ e₁ e₄
  omega

end Contact
end Burnside253.Paths.Track

