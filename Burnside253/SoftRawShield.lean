-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawFar
import Burnside253.SideFaceClipEnds

/-! A right boundary consisting of a triangle side and a tracked
maximal image cuts off every reading that starts to its left. In
particular this applies to partial readings without maximality. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k l r t s c R p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {F G W A : Wd m} {x : Line (Fin m × Bool)} {I : Span}

/-- Stopping at a maximal bar costs strictly less than eleven periods
of the entering line. The two periods need not be equal. -/
theorem raw_overlap (bar : Bar D A p I) (cx : D.family.current x)
    (rd : Reads A x l r) (early : l < I.start) : r < I.start+11*x.p := by
  obtain ⟨large,y,cy,rfl,run⟩ := bar
  by_contra! long
  have ne : x ≠ y := by
    rintro rfl
    exact run.left (I.start-1) (by omega) (rd.at_pos _ (by omega) (by have := x.pos;omega))
  have agree := rd.common run.toReads (l:=I.start) (r:=min r I.stop)
    early.le le_rfl (min_le_left _ _) (min_le_right _ _)
  have one := (overlap cx cy ne agree).1
  have two := (overlap cy cx ne.symm agree.symm).1
  have past : r < I.stop := by
    by_contra! bad
    exact early.ne (large.2 cx rd early.le bad).1
  rw [min_eq_left past.le] at one
  omega

/-- A single endpoint costs at most ten periods on the absorbed side
and eleven in the overlap, with both bounds strict. -/
theorem Far.stop (far : Far T one A t) (cx : (nextRoots T one).family.current x)
    (rd : Reads A x l r) (early : l < t) : r < t+21*x.p := by
  obtain ⟨I,q,bar,le,side⟩ := far
  have overlap' := raw_overlap bar cx rd (early.trans_le le)
  obtain ⟨y,cy,per,back⟩ := reverse_read cx rd
  have fit := rd.bound
  by_cases short : r < t
  · omega
  have mid := back.restrict (a:=A.length-min I.start r) (b:=A.length-t)
    (by omega) (by omega) (by omega)
  have length := side.bound cy mid (by omega) le_rfl
  omega

/-- A stream reading followed by a real right boundary is strictly
shorter than 33 periods from its starting position in the copy. -/
theorem GridSlice.raw_bound (sl : GridSlice O.w Y.w c s R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (hi : R ≤ F.length+10*W.length)
    (far : Far T one O.w (s+(R-c)))
    (cx : (nextRoots T one).family.current x) (rd : Reads O.w x l r)
    (left : s ≤ l) (right : l < s+(R-c)) : r < l+33*x.p := by
  have past := far.stop cx rd right
  let a := min r (s+(R-c))
  have part := rd.restrict (a:=l) (b:=a) le_rfl (le_min rd.order right.le) (min_le_left _ _)
  obtain ⟨y,cy,per,ry⟩ := sl.transfer cx part left (min_le_right _ _)
  have order := sl.order
  have length := stream_short (c:=12) st.short eq cy ry (by omega) (by unfold a;omega)
  unfold a at length
  omega

/-- The other case is an exposed copy up to the end of the window.
Any long mark starting inside the copy must cross that end. -/
theorem GridSlice.raw_exit (sl : GridSlice O.w Y.w c s R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (hi : R ≤ F.length+10*W.length)
    (mk : Marks.marked (nextRoots T one).family O.w l r) (start : s ≤ l) :
    s+(R-c) < r := by
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  by_contra! stop
  obtain ⟨y,cy,per,read⟩ := sl.transfer data.current data.run.toReads start stop
  have := sl.order
  have length := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
  have := data.long
  omega

end Burnside253.Paths.Track
