-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceSingle
import Burnside253.SideFaceReach

/-! A left face for a gap with two guards. The right-hand guard protects
the prefix against later turns. The first guard locates the right end of
the output side in this prefix. No lower bound on the exponent is used. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N z p u v b d e f₀ c₀ π : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Z Y C : Config m}

private theorem face_letters (cut : Square.FaceCut T D one O.w Z.w (O.s z) (Z.s z) p f₀ c₀ π)
    (bar : Bar (nextRoots T one) Y.w p (Y.s z))
    (endp : (Y.s z).stop < d)
    (old : d ≤ C.w.length) (pre : SamePrefix Y.w C.w d)
    (align : Z.w.length - (Z.s z).stop = C.w.length - (Y.s z).stop)
    (post : (invRev Z.w).take (Z.w.length - (Z.s z).stop + 10*p) =
      (invRev C.w).take (C.w.length - (Y.s z).stop + 10*p)) :
    ∃ f, (Y.s z).start ≤ f ∧ f ≤ (Y.s z).stop ∧
      (Z.s z).stop + f = (Y.s z).stop + f₀ ∧
      f₀ + (d-f) ≤ Z.w.length ∧
      (∀ j, j < d-f → Z.w[f₀+j]? = Y.w[f+j]?) := by
  let f := (Y.s z).stop - ((Z.s z).stop-f₀)
  have a := cut.stop
  have b := cut.short
  have width := bar.large
  have start : (Y.s z).start ≤ f := by unfold f Span.stop at *;omega
  have stop : f ≤ (Y.s z).stop := Nat.sub_le _ _
  have eq : (Z.s z).stop + f = (Y.s z).stop + f₀ := by
    unfold f Span.stop at *;omega
  have suffix : C.w.drop f = Z.w.drop f₀ := by
    refine Reach.clear_drop C.w Z.w (c:=f+1) (s:=f₀+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    have small : i < C.w.length - (Y.s z).stop + 10*p := by omega
    have small' : i < Z.w.length - (Z.s z).stop + 10*p := by omega
    rw [← List.getElem?_take_of_lt small,← post,List.getElem?_take_of_lt small']
  refine ⟨f,start,stop,eq,by omega,?_⟩
  intro j hj
  have keep := congrArg (fun W => W[j]?) suffix
  simp only [List.getElem?_drop] at keep
  exact keep.symm.trans (pre (f+j) (by omega)).symm

theorem face_glue (cut : Square.FaceCut T D one O.w Z.w (O.s z) (Z.s z) p f₀ c₀ π)
    (bar : Bar (nextRoots T one) Y.w p (Y.s z))
    (gate : ClearGate (nextRoots T one) Y.w u v)
    (left : (Y.s z).stop ≤ u) (gap : v ≤ d)
    (bound : d ≤ Y.w.length)
    (old : d ≤ C.w.length) (pre : SamePrefix Y.w C.w d)
    (align : Z.w.length - (Z.s z).stop = C.w.length - (Y.s z).stop)
    (post : (invRev Z.w).take (Z.w.length - (Z.s z).stop + 10*p) =
      (invRev C.w).take (C.w.length - (Y.s z).stop + 10*p)) :
    ∃ f c, LeftFace T one O Y z f c π d ∧ c < v ∧ ExactFace T D one O Y Z z p f c π d := by
  have lt := gate.bounds.1
  obtain ⟨f,start,stop,eq,room,letters⟩ := face_letters (C:=C) cut bar (by omega)
    old pre align post
  let c := f+(c₀-f₀)
  have low : f ≤ c := Nat.le_add_right _ _
  have eq' : c₀ + f = c + f₀ := by have := cut.cut;unfold c;omega
  have side : Geometry.Side (nextRoots T one).family Y.w f (min c d) :=
    face_side cut.output (by omega) (fun j hj => letters j (by omega))
  have early : c < v := by
    have less := face_before side gate (stop.trans left)
    omega
  have output : Geometry.Side (nextRoots T one).family Y.w f c := by
    rwa [min_eq_left (by omega : c ≤ d)] at side
  have len := congrArg List.length cut.suffix
  rw [List.length_drop,List.length_drop] at len
  have pos := cut.pos
  refine ⟨f,c,⟨cut.old,cut.absorbed,start,stop,low,output,by omega,bound,by omega,?_⟩,
    early,f₀,c₀,cut,eq,eq',letters⟩
  intro j hj
  have e := congrArg (fun W => W[j]?) cut.suffix
  simp only [List.getElem?_drop] at e
  rw [← e,show c₀+j = f₀+(c-f+j) by omega,letters (c-f+j) (by omega)]
  congr 1
  omega

namespace Cube
variable {q : ℕ → ℕ} (g : Cube T D one N q O) {x : State}

theorem left_face_exact (hz : z ∈ active N x)
    (first : ClearGate (nextRoots T one) (g.v x).w u v)
    (second : ClearGate (nextRoots T one) (g.v x).w b e)
    (left : ((g.v x).s z).stop ≤ u) (gap : v ≤ b)
    (right : ∀ i ∈ active N x, z < i → e ≤ ((g.v x).s i).start) :
    ∃ f c π, LeftFace T one O (g.v x) z f c π (b+1) ∧ c < v ∧
      ExactFace T D one O (g.v x) (g.v (patch z false true false)) z (q z) f c π (b+1) := by
  obtain ⟨C,_,bound,pre,keep,align,post⟩ :=
    g.face_suffix hz second (left.trans (first.bounds.1.le.trans gap)) right
  rw [keep] at align post
  have on := (mem_active.mp hz).1
  obtain ⟨a,l,r,cut⟩ := (g.single_side on).2.side.face_cut (one:=one) g.rules.selected
  obtain ⟨f,c,h⟩ := face_glue (C:=C) cut ((g.valid x).bar _ on) first left
    (Nat.le_succ_of_le gap) (second.bounds.1.trans_le second.bounds.2)
    bound pre align post
  exact ⟨f,c,r,h⟩

theorem left_face (hz : z ∈ active N x)
    (first : ClearGate (nextRoots T one) (g.v x).w u v)
    (second : ClearGate (nextRoots T one) (g.v x).w b e)
    (left : ((g.v x).s z).stop ≤ u) (gap : v ≤ b)
    (right : ∀ i ∈ active N x, z < i → e ≤ ((g.v x).s i).start) :
    ∃ f c π, LeftFace T one O (g.v x) z f c π (b+1) ∧ c < v ∧
      SingleFace T one O (g.v (patch z false true false)) z π := by
  obtain ⟨f,c,r,h,early,single⟩ := g.left_face_exact hz first second left gap right
  exact ⟨f,c,r,h,early,single.single⟩

end Cube
end Burnside253.Paths.Track
