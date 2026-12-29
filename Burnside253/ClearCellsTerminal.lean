-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearCellsGrid
import Burnside253.ClearEnd

/-! Apply the terminal obstruction to the actual flanks. The four
middle marks are kept by undoing turns with the outside two as guards. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (State)
open Windows.Terminal (back grid endOK)
variable {m n k N i j r s c d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {P Q a F G W Z : Wd m}

private theorem maximal_length (test : ℕ → Prop) (n : ℕ) (zero : test 0) :
    ∃ l, l ≤ n ∧ test l ∧ ∀ t, t ≤ n → test t → t ≤ l := by
  classical
  let l := Nat.findGreatest test n
  refine ⟨l,Nat.findGreatest_le _,?_,?_⟩
  · by_cases eq : l = 0
    · rwa [eq]
    exact Nat.findGreatest_of_ne_zero (P:=test) (n:=n) rfl eq
  intro t tn ht
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P:=test) bad tn ht

namespace Track.Cube

variable (g : Cube T D one N p O) (ha : NewFree T W) (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅)
    (mark : CyclicMark T one W a P Q i)
    (leftOK : ∀ y, (nextRoots T one).family.current y → ∀ b, b ≤ F.length+10*W.length →
      Reads (g.v x).w y F.length b → endOK i W.length P.length a.length (b-F.length))
    (rightOK : ∀ y, (nextRoots T one).family.current y → ∀ b, F.length ≤ b →
      Reads (g.v x).w y b (F.length+10*W.length) →
      endOK (back i W.length P.length) W.length P.length a.length (F.length+10*W.length-b))
include g ha eq none mark leftOK rightOK
theorem terminal_flanks :
    ∃ j b e, j ≤ N ∧ F.length ≤ b ∧ e ≤ F.length+10*W.length ∧
      endOK i W.length P.length a.length (b-F.length) ∧
      endOK (back i W.length P.length) W.length P.length a.length (F.length+10*W.length-e) ∧
      (∀ t ∈ active N x, t ≤ j → ((g.v x).s t).stop ≤ b) ∧
      (∀ t ∈ active N x, j < t → e ≤ ((g.v x).s t).start) := by
  have valid := g.valid x
  obtain ⟨j,hj,left,right⟩ := valid.toOrdered.window_split none
  have mp := mark.mark_pos
  have vp := ha.1.length_pos
  obtain ⟨l,hl,lok,lmax⟩ := maximal_length (endOK i W.length P.length a.length)
    (10*W.length) (by intro bad;omega)
  obtain ⟨r,hr,rok,rmax⟩ := maximal_length
    (endOK (back i W.length P.length) W.length P.length a.length)
    (10*W.length) (by intro bad;omega)
  refine ⟨j,F.length+l,F.length+10*W.length-r,hj,by omega,by omega,?_,?_,?_,?_⟩
  · rwa [Nat.add_sub_cancel_left]
  · rwa [show F.length+10*W.length-(F.length+10*W.length-r)=r by omega]
  · intro t ht tj
    have on := (mem_active.mp ht).1
    have start := left _ on tj
    obtain ⟨_,y,cy,_,rd⟩ := valid.bar t on
    by_contra! bad
    have short : ((g.v x).s t).stop ≤ F.length+10*W.length := by
      by_contra! big
      have := window_less_two ha valid.can eq cy
        (rd.toReads.restrict start (by omega) big.le) le_rfl le_rfl
      omega
    have := lmax _ (by omega : ((g.v x).s t).stop-F.length ≤ 10*W.length)
      (leftOK _ cy _ short (rd.toReads.restrict start (by omega) le_rfl))
    omega
  · intro t ht jt
    have stop := right _ ht jt
    obtain ⟨_,y,cy,_,rd⟩ := valid.bar t (mem_active.mp ht).1
    by_contra! bad
    have short : F.length ≤ ((g.v x).s t).start := by
      by_contra! big
      have := window_less_two ha valid.can eq cy
        (rd.toReads.restrict big.le (by omega) stop) le_rfl le_rfl
      omega
    have := rmax _ (by omega : F.length+10*W.length-((g.v x).s t).start ≤ 10*W.length)
      (rightOK _ cy _ short (rd.toReads.restrict le_rfl (by omega) stop))
    omega

/-- The first and sixth of the six complete marks serve as guards.
The retained segment starts at the end of the first and ends at the
start of the sixth, so none of the four intervening marks is cut. -/
theorem terminal_indices :
    let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
    ∃ j r s, j ≤ N ∧ r+5 < H.size ∧
      F.length ≤ H.lo r ∧ H.hi (r+5) ≤ F.length+10*W.length ∧
      H.hi r ≤ H.lo (r+5) ∧
      (∀ t ∈ active N x, t ≤ j → ((g.v x).s t).stop ≤ H.lo r) ∧
      (∀ t ∈ active N x, j < t → H.hi (r+5) ≤ ((g.v x).s t).start) ∧
      ClearCopy O (g.v x) (active N x) j (H.hi r) (H.lo (r+5)-H.hi r) s ∧
      4 ≤ H.whole (H.hi r) (H.lo (r+5)) := by
  let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
  obtain ⟨j,b,e,hj,lo,hi,lb,rb,early,late⟩ :=
    g.terminal_flanks ha eq none mark leftOK rightOK
  obtain ⟨r,fit,first,last,ord,num⟩ :=
    Terminal.six_between mark.phase mark.mark_pos mark.mark_fit mark.start lb rb
  have l : F.length ≤ H.lo r := lo.trans first
  have u : H.hi (r+5) ≤ F.length+10*W.length := last.trans hi
  have left : ∀ t ∈ active N x, t ≤ j → ((g.v x).s t).stop ≤ H.lo r :=
    fun t ht tj => (early _ ht tj).trans first
  have right : ∀ t ∈ active N x, j < t → H.hi (r+5) ≤ ((g.v x).s t).start :=
    fun t ht jt => last.trans (late _ ht jt)
  have large : 10*a.length ≤ H.width := mark.start
  change H.hi r ≤ H.lo (r+5) at ord
  have e1 : H.hi r = H.lo r + H.width := rfl
  have e2 : H.hi (r+5) = H.lo (r+5) + H.width := rfl
  have pos := H.pos
  have firstGate : ClearGate (nextRoots T one) (g.v x).w (H.lo r)
      (H.lo r+10*a.length) :=
    mark.mark_gate (r:=r) eq (show H.hi r ≤ F.length+10*W.length by omega)
  have lastGate : ClearGate (nextRoots T one) (g.v x).w (H.lo (r+5))
      (H.lo (r+5)+10*a.length) := mark.mark_gate (r:=r+5) eq u
  have wp := firstGate.bounds.1
  have bound := lastGate.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy (j:=j)
    (c:=H.lo r+10*a.length) (w:=H.lo (r+5)-(H.lo r+10*a.length))
    g.rules (by omega) (by omega)
    (fun t ht tj => ⟨_,firstGate,left t ht tj⟩)
    (fun t ht jt => ⟨H.lo (r+5)+10*a.length,by rw [Nat.add_sub_of_le (by omega)];exact lastGate,
      by have := right t ht jt;omega⟩)
  exact ⟨j,r,_,hj,fit,l,u,ord,left,right,cp.trim (a:=H.hi r) (b:=H.lo (r+5)-H.hi r) (by omega) (by omega),num⟩

theorem clear_terminal :
    ∃ j c d s, j ≤ N ∧ F.length ≤ c ∧ d ≤ F.length+10*W.length ∧ c ≤ d ∧
      ClearCopy O (g.v x) (active N x) j c (d-c) s ∧
      4 ≤ (grid F.length i W.length P.length mark.mark_pos mark.mark_fit).whole c d := by
  let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
  obtain ⟨j,r,s,hj,_,lo,hi,mid,_,_,cp,num⟩ := g.terminal_indices ha eq none mark leftOK rightOK
  exact ⟨j,_,_,s,hj,lo.trans (Nat.le_add_right _ _),
    (Nat.le_add_right _ _).trans hi,mid,cp,num⟩

omit leftOK rightOK in
theorem clear_mark :
    ∃ j c d s, j ≤ N ∧ F.length ≤ c ∧ d ≤ F.length+10*W.length ∧ c ≤ d ∧
      ClearCopy O (g.v x) (active N x) j c (d-c) s ∧
      4 ≤ (grid F.length i W.length P.length mark.mark_pos mark.mark_fit).whole c d :=
  g.clear_terminal ha eq none mark (mark.leftOK ha.1 eq) (mark.rightOK ha.1 eq)

end Track.Cube
end Burnside253.Paths
