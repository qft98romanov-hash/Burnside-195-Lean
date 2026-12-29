-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ChooseForce
import Burnside253.TrackSheet

/-! A short vertex repeats its bits on every interior matching table.
No initial strip bound is imposed on the cube, and no priority is compared. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
open Descending (Chain State entry live site)
open Cube (patch)
variable {m n k N i j r q K u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {L a U : Wd m} {A : Chain}
    {g : Cube T D hn N p O} {x y : State}

namespace Records
variable (rec : Records g A)
include rec

/-- Cost inequalities need only the edges of the cube. -/
theorem force_valid : Incoming.Valid A n := by
  constructor
  refine Descending.of_edits (S:=(nextRoots T hn).family) ?_ ?_ ?_ (fun _ ht => rec.ends ht) (by intro i hi; rw [rec.boost _ hi];simp;omega)
  · intro t ht
    rw [rec.period t ht]
    exact ((g.valid zero).bar t (rec.isOn.mp ht)).pos
  · intro t ht l b d
    let z : State := fun v => if v = t-1 then l else d
    obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,per,_,_,_,_,w,v⟩ :=
      (g.pair (rec.isOn.mp ht) z).side
    have left : z (t-1) = l := by simp [z]
    have right : z (t+1) = d := by simp [z,show t+1 ≠ t-1 by omega]
    have read := fun s => (Sheet.length_update ht z s).symm.trans
      (rec.length_at ht (Function.update z t s))
    have end₀ := (read false).trans (congrArg Nat.cast w)
    have end₁ := (read true).trans (congrArg Nat.cast v)
    rw [left,right] at end₀ end₁
    obtain ⟨lo,up,_⟩ := ready.cost g.rules.selected corr
    have lower : (n:ℤ)*a.length+2 ≤ (U.length:ℤ)+G.length+20*a.length := by exact_mod_cast lo
    have upper : (U.length:ℤ)+G.length+2 ≤ (n:ℤ)*a.length+20*a.length := by exact_mod_cast up
    have period : (site A t true).p = a.length := (rec.period _ ht).trans per
    cases b <;> simp only [Adaptive.Site.H,Bool.not_false,Bool.not_true,end₀,end₁,period] <;> omega
  · intro t ht d l b v w
    cases v <;> cases w
    · exact .inl rfl
    · exact (rec.edit ht d l b).edit g.rules.selected
    · exact (rec.edit ht d l b).symm.edit g.rules.selected
    · exact .inl rfl

end Records
end Burnside253.Paths.Track
