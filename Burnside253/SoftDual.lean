import Burnside253.SideSoftSeam
import Burnside253.SideRight
import Burnside253.SideShape
import Burnside253.SideAllowed
import Burnside253.SideGridReadersAll
import Burnside253.SideFaceClipEnds
import Burnside253.SoftRawFar
-- SPDX-License-Identifier: GPL-3.0-only

/-! Two grids in opposite orientations. Exact complementarity
uses the strict inequality at the left endpoint of a cell. -/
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

structure Opposed (H H' : Grid) (L : ℕ) : Prop where
  size : H.size = H'.size
  at_pair : ∀ u v, u+v+1 = H.size → H.lo u + H'.hi v = L ∧ H.hi u + H'.lo v = L

namespace Opposed

theorem symm (a : Opposed H H' L) : Opposed H' H L := by
  refine ⟨a.size.symm,?_⟩
  intro u v uv
  have eq := a.size
  obtain ⟨l,r⟩ := a.at_pair v u (by omega)
  exact ⟨by omega,by omega⟩

theorem complement (a : Opposed H H' L) (fit : c ≤ L) :
    H.ends (L-c) + H'.starts c = H.size := by
  have size := a.size
  have h₁ : H.ends (L-c) ≤ H.size := min_le_left .. 
  have h₂ : H'.starts c ≤ H'.size := min_le_left ..
  rcases lt_trichotomy (H.ends (L-c)+H'.starts c) H.size with lt|eq|gt
  · let v := H.size-(H.ends (L-c)+1)
    have spec : H.ends (L-c)+v+1 = H.size := by unfold v;omega
    have e := (a.at_pair _ _ spec).2
    have h : H'.lo v < c := by
      by_contra! bad
      exact Nat.lt_irrefl _ ((H.ends_spec (b:=L-c)).mpr ⟨by omega,by omega⟩)
    have := H'.starts_spec.mpr ⟨show v < H'.size by omega,h⟩
    omega
  · exact eq
  let u := H.ends (L-c)-1
  let v := H.size-H.ends (L-c)
  have e := (a.at_pair u v (by unfold u v;omega)).2
  have l := (H.ends_spec.mp (show u < H.ends (L-c) by unfold u;omega)).2
  have r := (H'.starts_spec.mp (show v < H'.starts c by unfold v;omega)).2
  omega

theorem middle (a : Opposed H H' L) (fit : d ≤ L) :
    H.whole c (L-d) = H.size - (H.starts c + H'.starts d) := by
  have := a.complement fit
  unfold Grid.whole;omega

end Opposed

theorem opposed_sheet (mark : CyclicMark T one W a P Q i) (eq : X = F++ten W++G) :
    Opposed (mark.sheet F.length) (mark.rev.sheet (invRev G).length) X.length := by
  obtain ⟨_,sum,turn,_⟩ := Terminal.back_spec mark.phase mark.mark_pos mark.mark_fit
  have len : X.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  constructor
  · simp only [CyclicMark.sheet,Terminal.grid,FreeGroup.invRev_length,turn]
  intro u v uv
  change u+v+1 = 9+delta i W.length P.length at uv
  rw [show 8+delta i W.length P.length=u+v by omega,Nat.add_mul] at sum
  simp only [CyclicMark.sheet,Terminal.grid,Grid.hi,Grid.lo,FreeGroup.invRev_length]
  constructor <;> omega

theorem sheet_zero (mark : CyclicMark T one W a P Q i) (q : ℕ) :
    (mark.sheet q).starts q = 0 := by
  by_contra! bad
  have h := ((mark.sheet q).starts_spec.mp (Nat.pos_of_ne_zero bad)).2
  change q+i+0*W.length < q at h
  omega

theorem sheet_whole (mark : CyclicMark T one W a P Q i) (q u : ℕ) :
    (mark.sheet q).whole q u = (mark.sheet q).ends u := by
  rw [Grid.whole,sheet_zero,Nat.sub_zero]

theorem GridSlice.reduce_end (sl : GridSlice U V c π d) (low : c ≤ e) (high : e ≤ d) :
    GridSlice U V c π e :=
  ⟨low,high.trans sl.bound,le_trans (by omega) sl.oldBound,fun t ht => sl.copy t (by omega)⟩

theorem GridSlice.reflect (sl : GridSlice U V c π d) :
    GridSlice (invRev U) (invRev V) (V.length-d) (U.length-(π+(d-c))) (V.length-c) := by
  have fit := sl.oldBound
  have ord := sl.order
  have cap := sl.bound
  refine ⟨by omega,by rw [FreeGroup.invRev_length];omega,by rw [FreeGroup.invRev_length];omega,?_⟩
  intro h ht
  have e := sl.copy (d-c-1-h) (by omega)
  unfold invRev
  rw [List.getElem?_reverse (by rw [List.length_map];omega),
    List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
    List.length_map,List.length_map,
    show U.length-1-(U.length-(π+(d-c))+h)=π+(d-c-1-h) by omega,
    show V.length-1-(V.length-d+h)=c+(d-c-1-h) by omega,e]

theorem GridSlice.merge (left : GridSlice U V c π r) (right : GridSlice U V l s d)
    (cross : l ≤ r) (off : π+l = s+c) (cl : c ≤ l) :
    GridSlice U V c π d := by
  have ord := right.order
  have bound := right.oldBound
  refine ⟨by omega,right.bound,by omega,?_⟩
  intro t ht
  by_cases hit : c+t < r
  · exact left.copy _ (by omega)
  have h := right.copy (c+t-l) (by omega)
  rwa [show s+(c+t-l) = π+t by omega,show l+(c+t-l)=c+t by omega] at h

theorem GridSlice.sew (left : GridSlice U V c π r)
    (right : GridSlice (invRev U) (invRev V) c' π' (V.length-l))
    (ord : c ≤ l) (edge : l ≤ r)
    (align : π + (V.length-c') = U.length-π'+c) (ok : π' ≤ U.length) :
    GridSlice U V c π (V.length-c') := by
  have cap := left.bound
  have old := right.oldBound
  have high := right.order
  have back := right.reflect
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_invRev,FreeGroup.invRev_length,
    FreeGroup.invRev_length,show V.length-(V.length-l) = l by omega] at back
  exact left.merge back edge (by omega) ord

end Burnside253.Paths.Track

