-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorBridge

/-! Extract the line of the last whole donor cell. The length
inequality for unequal periods gives the bound on every free side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

local notation "H₁" => mark.sheet F.length
theorem Donor.locate (donor : Donor T one X U c π d H₁)
    (sl : GridSlice D R c π L) (eq : R=F++ten W++G)
    (st : Stream12 T one W) (lo : F.length ≤ c) (hi : L ≤ F.length+10*W.length)
    (le : d ≤ L) (src : U <+: D) (pre : U <+: X)
    (ne : ∀ {w : Square.Label m}, w ∈ Marks.all (nextRoots T one).family X →
      w.start ≤ π+((H₁).lo ((H₁).ends d-1)-c) → U.length ≤ w.stop →
      w.line.p ≠ a.length) :
    ∃ (x₀ : Line (Fin m × Bool)) (l r : ℕ), (nextRoots T one).family.current x₀ ∧
      Reads X x₀ l r ∧ l < U.length ∧ U.length < l+12*x₀.p ∧ (l+47*x₀.p ≤ r ∧ U.length+36*x₀.p < r) ∧
      (∃ t, x₀.clean t ∧ t+47*x₀.p ≤ r ∧ U.length < t+11*x₀.p) ∧
      l < π+((H₁).lo ((H₁).ends d-1)-c) ∧
      ∀ s t, l ≤ s → t ≤ r → Geometry.Side (nextRoots T one).family X s t → 2*t ≤ 2*s+5*x₀.p := by
  obtain ⟨w,hit,after,_,before,fit,near,long⟩ := donor.last
  have data := Marks.mem_iff.mp hit
  have two := donor.1
  unfold Grid.whole at two
  obtain ⟨idx,low,high⟩ := ((H₁).contains_iff (a:=c) (b:=d)
    (i:=(H₁).ends d-1)).mpr ⟨by omega,by omega⟩
  obtain ⟨t,start,endp,clean⟩ := data.rich
  have endU := donor.2.1
  have near_t : U.length < t+11*w.line.p := by
    by_cases small : t ≤ U.length
    · have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src (by omega) le endU.ge
      exact sub.clean_clip st eq lo (le.trans hi) data.current
        (data.run.toReads.restrict start small (by omega)) clean (by omega) endU.le
    omega
  have cell := sl.mark_letters mark eq src pre idx low (high.trans le) fit
  have diff := ne hit before.le (by omega)
  unfold Grid.hi at fit
  have width := (mark.cells eq).width
  exact ⟨w.line,w.start,w.stop,data.current,data.run.toReads,by omega,near,⟨data.long,long⟩,⟨t,clean,by omega,near_t⟩,before,
    (unequal_cost mark data.run.toReads diff before.le (by omega) cell).2⟩
end Burnside253.Paths.Track

