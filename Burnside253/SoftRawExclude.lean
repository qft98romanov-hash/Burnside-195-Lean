-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawShield

/-! A clip in the original word cannot reach the inner edge of an arm
with two marks. Both physical positions of the far end are allowed. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k i j s d R b e l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {F G W a P Q X U : Wd m}

/-- When the entire window is copied, three further complete marks
remain after the inner edge of an arm containing at most five. -/
theorem ClipCount.behind {mark : CyclicMark T one W a P Q i}
    (count : ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length)) :
    3 ≤ (mark.sheet F.length).whole d (F.length+10*W.length) := by
  have four := count.four
  have one := count.outer
  have sum := (mark.sheet F.length).one_cut F.length d (F.length+10*W.length)
  have total : (mark.sheet F.length).whole F.length (F.length+10*W.length) =
      9 + Terminal.delta i W.length P.length :=
    Terminal.total mark.phase mark.mark_pos mark.mark_fit
  omega

/-- Stronger than forbidding an inner clip: no old mark even starts
on the specified arm (including its outer endpoint). -/
theorem ClipCount.no_start {mark : CyclicMark T one W a P Q i}
    (count : ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length))
    (sl : GridSlice O.w Y.w F.length s R)
    (fit : U.length = s+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (far : R=F.length+10*W.length ∨ Far T one O.w (s+(R-F.length)))
    (mk : Marks.marked (nextRoots T one).family O.w l r)
    (start : s ≤ l) (early : l < U.length) : False := by
  rcases far with window|wall
  · have late := sl.raw_exit st eq le_rfl hi mk start
    have small := sl.soft_clip mark hw eq hi (b:=d) (e:=R)
      (by omega) le_rfl mk (by omega) late.le
    rw [window] at small
    have := count.behind
    omega
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have small := sl.raw_bound st eq le_rfl hi wall data.current data.run.toReads start (by omega)
  have := data.long
  omega

/-- A mark crossing the arm from the outside would contain both
whole cells. Equality of its right endpoint with the edge is forbidden. -/
theorem ClipCount.exclude {mark : CyclicMark T one W a P Q i}
    (count : ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length))
    (sl : GridSlice O.w Y.w F.length s R)
    (fit : U.length = s+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (far : R=F.length+10*W.length ∨ Far T one O.w (s+(R-F.length)))
    (two : 2 ≤ (mark.sheet F.length).whole F.length d)
    (mk : Marks.marked (nextRoots T one).family O.w l r)
    (early : l < U.length) : r < U.length := by
  by_contra! endp
  rcases le_total l s with before|start
  · have small := sl.soft_clip mark hw eq hi le_rfl le mk
      (before.trans (Nat.le_add_right _ _)) (fit.ge.trans endp)
    omega
  exact count.no_start sl fit le st eq hw hi far mk start early

/-- Inside the common arm a reader on the operand has less than twelve
periods before the edge. Its full mark necessarily extends past it. -/
theorem GridSlice.raw_reader (sl : GridSlice O.w Y.w F.length s R)
    (pre : U <+: X) (src : U <+: O.w)
    (fit : U.length = s+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (hi : R ≤ F.length+10*W.length)
    (mk : Marks.marked (nextRoots T one).family X l r)
    (start : s ≤ l) (early : l < U.length) (endp : U.length ≤ r) :
    U.length < r ∧ ArmReader T one X U := by
  have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src (by omega : F.length ≤ d) le fit.ge
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have rd := data.run.toReads.restrict (a:=z.start) (b:=U.length) le_rfl early.le endp
  obtain ⟨y,cy,py,read⟩ := sub.transfer data.current rd start fit.le
  have bound := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
  have long := data.long
  have beyond := sub.clean_remainder st eq le_rfl (le.trans hi) data start fit.le endp
  exact ⟨by omega,_,_,_,data.current,data.run.toReads,early,by omega,.inl beyond.le,by omega⟩

end Burnside253.Paths.Track
