-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearKeep
import Burnside253.ClearArmRun
import Burnside253.GlueHidden

/-! A copy inside a tenth power without internal active images.
Two actual ten-period guards suffice. Each may be chosen independently. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State)
open FreeGroup (invRev)
variable {m n k N a b c d i j r s t u w q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {S : Finset ℕ} {F G W Z : Wd m}

/-- Restrict the copied region and keep both blocking letters. -/
theorem ClearCopy.trim (cp : ClearCopy O Y S j c w s) (lo : c ≤ a) (hi : a+b ≤ c+w) :
    ClearCopy O Y S j a b (s+(a-c)) := by
  have sp := cp.oldPos
  have yp := cp.pos
  have ob := cp.oldBound
  have yb := cp.bound
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i le
    have eq := cp.letter (a-c+i) (by omega)
    rwa [show c-1+(a-c+i)=a-1+i by omega,
      show s-1+(a-c+i)=s+(a-c)-1+i by omega] at eq
  · intro i hi ij
    exact (cp.left _ hi ij).trans_le (by omega)
  · intro i hi ji
    exact lt_of_le_of_lt (by omega) (cp.right _ hi ji)
  · intro left
    have := cp.first left
    omega
  · intro right
    have := cp.last right
    omega
  · intro left
    have := cp.first left
    have h := congrArg (List.take (a+b+1)) (cp.prefix_same left)
    simp only [List.take_take,Nat.min_eq_left (by omega : a+b+1 ≤ c+w+1),
      Nat.min_eq_left (by omega : a+b+1 ≤ s+w+1)] at h
    rwa [show s+(a-c)=a by omega]
  · intro right
    have h := congrArg (List.drop (a-c)) (cp.suffix_same right)
    rwa [List.drop_drop,List.drop_drop,show c-1+(a-c)=a-1 by omega,
      show s-1+(a-c)=s+(a-c)-1 by omega] at h

/-- Every subreading of the window on a current line is shorter than
two turns of the window. The subreading need not be maximal. -/
theorem window_less_two (ha : NewFree T W) (old : Y.w ∈ T.Can k)
    (eq : Y.w = F++ten W++G) {y : Line (Fin m × Bool)}
    (cy : (nextRoots T one).family.current y)
    (rd : Reads Y.w y a b) (lo : F.length ≤ a) (hi : b ≤ F.length+10*W.length) :
    b < a+2*W.length := by
  obtain ⟨V,hv,r,rfl⟩ := cy
  let P := Transport.part Y.w a b
  have size : P.length = b-a := Transport.size rd.bound
  have pw : FracPower W P := by
    apply fracPower_of_letters ha.1.length_pos (ρ:=a-F.length)
    intro j hj
    rw [size] at hj
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,eq,
      show a+j=F.length+(a-F.length+j) by omega,at_middle _ _ _
        (by rw [ten,length_flatten_replicate];omega),ten,Sec72.getElem?_pow (by omega)]
  have pv : FracPower V P := by
    apply fracPower_of_letters ((nextRoots T one).primitive _ hv).length_pos (ρ:=r+a)
    intro j hj
    rw [size] at hj
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,
      rd.at_pos _ (by omega) (by omega),lineOf_pw,Nat.add_assoc]
  have := (ha.stream_bounds one old ⟨F,G,eq.symm⟩ hv pw pv).2
  omega

namespace Cube
variable (g : Cube T D one N p O)

/-- Input and output coordinates between two guards after the
external active images have been excluded from their positions. -/
theorem clear_between (ha : NewFree T W)
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅)
    (first : ClearGate (nextRoots T one) (g.v x).w a b)
    (last : ClearGate (nextRoots T one) (g.v x).w c d)
    (left : F.length+2*W.length ≤ a) (right : d ≤ F.length+8*W.length)
    (ordered : b ≤ c) :
    ∃ j s, j ≤ N ∧ ClearCopy O (g.v x) (active N x) j b (c-b) s := by
  have valid := g.valid x
  obtain ⟨j,hj,l,r⟩ := valid.toOrdered.window_split none
  obtain ⟨ab,_⟩ := first.bounds
  obtain ⟨cd,bd⟩ := last.bounds
  have pos := ha.1.length_pos
  have early : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ a := by
    intro i hi ij
    have on := (mem_active.mp hi).1
    have start := l i on ij
    by_contra! bad
    obtain ⟨_,y,cy,_,run⟩ := valid.bar i on
    have rd := run.toReads.restrict (a:=F.length) (b:=F.length+2*W.length)
      start (by omega) (by omega)
    exact lt_irrefl _ (window_less_two ha valid.can eq cy rd le_rfl (by omega))
  have late : ∀ i ∈ active N x, j < i → d ≤ ((g.v x).s i).start := by
    intro i hi ji
    have stop := r _ hi ji
    by_contra! bad
    obtain ⟨_,y,cy,_,run⟩ := valid.bar i (mem_active.mp hi).1
    have rd := run.toReads.restrict (a:=F.length+8*W.length) (b:=F.length+10*W.length)
      (by omega) (by omega) stop
    have := window_less_two ha valid.can eq cy rd (by omega) le_rfl
    omega
  obtain ⟨s,copy⟩ := (g.reach x).clear_copy (j:=j) (c:=b) (w:=c-b) g.rules
    (by omega) (by omega) (fun i hi ij => ⟨a,first,early i hi ij⟩)
    (fun i hi ji => ⟨d,by rwa [Nat.add_sub_of_le ordered],late i hi ji⟩)
  exact ⟨j,s,hj,copy⟩

end Cube
end Burnside253.Paths.Track
