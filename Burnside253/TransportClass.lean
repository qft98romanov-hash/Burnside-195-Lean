-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportCore

/-! A normalized turn acts on the old class of a selected interval.
Its phase and the anchor in the new reading are evaluated relative
to the left boundary, so the ambient prefixes may differ. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k s t u s' t' u' q d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B C E M : Wd m} {D : RankData m} {I J : Span}
local notation "cv" => T.toTower.cls k

/-- Equality of old classes between the corresponding cuts suffices
for literal equality, including overlapping gates. -/
theorem Gates.copy (g : Gates T A B s t u) (h : Gates T C E s' t' u')
    (su : s ≤ u) (st' : s' ≤ t') (su' : s' ≤ u')
    (can : B ∈ T.Can k) (can' : C ∈ T.Can k) (out : E ∈ T.Can k)
    (same : part A s t = part C s' t')
    (cls : cv (part B s u) = cv (part E s' u')) :
    part B s u = part E s' u' := by
  obtain ⟨X,hx,xa,xb⟩ := g.left
  obtain ⟨Y,hy,ya,yb⟩ := g.right
  rw [same] at xa ya
  have cb : B.take s ++ part B s u ++ B.drop u ∈ T.Can k := by rw [join _ su];exact can
  have cc : C.take s' ++ part C s' t' ++ C.drop t' ∈ T.Can k := by rw [join _ st'];exact can'
  have mix := splice hx hy xa xb ya yb cc cb
  rw [h.pre,h.suf] at mix
  have ans : E.take s' ++ part B s u ++ E.drop u' = E.take s' ++ part E s' u' ++ E.drop u' := by
    apply Bridge.can_eq mix (by rw [join _ su'];exact out)
    simp only [T.toTower.cls_append,cls]
  exact List.append_cancel_left (List.append_cancel_right ans)

/-- The signed action of turning the mark starting at offset d. -/
def action (T : TowerFull m n 10 0 (k : ℕ∞)) (M : Wd m) (q d : ℕ) :=
  let P := T.toTower.cls k (M.take d)
  let a := (M.drop d).take q
  P * (T.toTower.cls k (List.replicate n a).flatten)⁻¹ * P⁻¹ * T.toTower.cls k M

/-- The class at the tenth copy in the unreduced complement. -/
def anchor (T : TowerFull m n 10 0 (k : ℕ∞)) (M : Wd m) (q d : ℕ) :=
  T.toTower.cls k (M.take d) * T.toTower.cls k (ten (invRev ((M.drop d).take q)))

theorem effect (edge : Square.Side T D q A B I J)
    (sel : D.Rel = Selection.nextRel T k)
    (pr : A.take s = B.take s) (sf : A.drop t = B.drop u)
    (li : s ≤ I.start) (ri : I.start+q ≤ t)
    (lj : s ≤ J.start) (rj : J.stop ≤ u) :
    cv (part B s u) = action T (part A s t) q (I.start-s) ∧
      ∃ z, J.start ≤ s+z ∧ s+z+q ≤ J.stop ∧
        cv ((part B s u).take z) = anchor T (part A s t) q (I.start-s) := by
  obtain ⟨L,U,R,a,S,X,G,Y,h,g,per,old,out,st,st',wd,wd'⟩ := edge
  have start : A.take I.start = L := by rw [old,st,List.append_assoc,List.take_left]
  have phase : (A.drop I.start).take q = a := by
    have first := S41.pow_prefix_pow a (show 1 ≤ n from h.pos)
    rw [S41.pow_one] at first
    have big := h.large
    have sub : a <+: U := List.prefix_of_prefix_length_le first ⟨S,h.eq⟩ (by omega)
    rw [old,st,per,List.append_assoc,List.drop_left,List.take_append_of_le_length (by omega)]
    exact (List.prefix_iff_eq_take.mp sub).symm
  rw [take_eq A li (by omega : I.start ≤ t)] at start
  rw [phase_eq A li ri] at phase
  have stp : s ≤ t := by omega
  have sup : s ≤ u := by unfold Span.stop at rj;omega
  constructor
  · have turn : cv B = (cv L * (cv (U++S))⁻¹ * (cv L)⁻¹) * cv A := by
      rw [out,← g.result,old,Diamond.leftClass T L U R S]
    rw [h.eq,← start] at turn
    have oldc : cv A = cv (A.take s) * cv (part A s t) * cv (A.drop t) := by
      rw [← T.toTower.cls_append,← T.toTower.cls_append,join _ stp]
    have newc : cv B = cv (A.take s) * cv (part B s u) * cv (A.drop t) := by
      rw [pr,sf,← T.toTower.cls_append,← T.toTower.cls_append,join _ sup]
    rw [oldc,newc,T.toTower.cls_append] at turn
    apply mul_left_cancel (a:=cv (A.take s))
    apply mul_right_cancel (b:=cv (A.drop t))
    rw [turn]
    unfold action
    rw [phase]
    group
  obtain ⟨P,Q,b,l,r,eq⟩ := h.anchor sel g
  have cut : B.take P.length = P := by rw [out,b,List.append_assoc,List.take_left]
  unfold Span.stop at rj ⊢
  rw [take_eq B (by omega : s ≤ P.length) (by omega : P.length ≤ u),← pr] at cut
  have cls := (T.toTower.cls_eq_iff le_rfl).mpr eq
  rw [← cut,← start,T.toTower.cls_append,T.toTower.cls_append,T.toTower.cls_append,
    mul_assoc] at cls
  refine ⟨P.length-s,by omega,by omega,?_⟩
  unfold anchor
  rw [phase]
  exact mul_left_cancel cls

end Burnside253.Paths.Track.Transport
