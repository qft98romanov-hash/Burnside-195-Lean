-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearArmCopy
import Burnside253.ClearTrim

/-! An unchanged arm cannot contain the interior of three consecutive
copies of a long maximal run. The arm is allowed to omit 21 periods
from its two outside copies. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N j i s l r c w a d B e f : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U W X Z : Wd m}

theorem arm_no_three {mark : ℕ → ℕ → Prop} {v : ℕ}
    (arm : ArmWords (nextRoots T one) Z (a+e) (a+2*v+B-f) 52 mark)
    (first : Bar (nextRoots T one) Z d ⟨a,B⟩) (middle : Bar (nextRoots T one) Z d ⟨a+v,B⟩)
    (last : Bar (nextRoots T one) Z d ⟨a+2*v,B⟩)
    (left : e ≤ 21*d) (right : f ≤ 21*d)
    (front : NoSpill (nextRoots T one) Z a B e)
    (back : NoSpill (nextRoots T one) (invRev Z) (Z.length-(a+2*v+B)) B f)
    (big : 22*d < B) (gap : B < v+d) : False := by
  have pos := first.pos
  have total : a+2*v+B ≤ Z.length := last.bound
  obtain ⟨_,x,cx,px,rx⟩ := first
  obtain ⟨_,y,cy,py,ry⟩ := middle
  obtain ⟨_,z,cz,pz,rz⟩ := last
  change Run Z x a (a+B) at rx
  change Run Z y (a+v) (a+v+B) at ry
  change Run Z z (a+2*v) (a+2*v+B) at rz
  let t := max (a+B) (a+v)
  have tb : a+B ≤ t := le_max_left _ _
  have tv : a+v ≤ t := le_max_right _ _
  have tu : t+20*y.p ≤ min (a+2*v) (a+v+B) := by unfold t;omega
  obtain ⟨L,R,mk,hL,hR⟩ := arm.clear _ cy t (by omega) (by omega)
    (ry.toReads.restrict tv (by omega) (by omega))
  obtain ⟨u,cu,extent,rd⟩ := arm.project L R mk (by omega) (by omega)
  by_cases low : L ≤ a+e
  · exact front _ cu (rd.restrict (by omega) (by omega) (by omega))
  by_cases high : a+2*v+B-f ≤ R
  · obtain ⟨z',cz',_,rev⟩ := reverse_read cu rd
    exact back _ cz' (rev.restrict (by omega) (by omega) (by omega))
  have long := extent (by omega) (by omega)
  have short := arm.short u cu _ _ (by omega) (by omega) rd
  omega


theorem Records.three_bound [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream53 T one W) (eq : Z = F++ten W++G)
    (on : i ∈ active N (Incoming.solve A n)) (early : (O.s i).start ≤ s)
    (first : Bar (nextRoots T one) Z d ⟨a,B⟩)
    (middle : Bar (nextRoots T one) Z d ⟨a+W.length,B⟩)
    (last : Bar (nextRoots T one) Z d ⟨a+2*W.length,B⟩)
    (lo : F.length < a) (hi : a+2*W.length+B < F.length+10*W.length)
    (left : e ≤ 21*d) (right : f ≤ 21*d)
    (front : NoSpill (nextRoots T one) Z a B e)
    (back : NoSpill (nextRoots T one) (invRev Z) (Z.length-(a+2*W.length+B)) B f)
    (big : 22*d < B) (gap : B < W.length+d)
    (same : ∀ t, t < 2*W.length+B-(e+f) → Z[a+e+t]? = O.w[s+t]?) :
    U.length < s+(2*W.length+B-(e+f)) := by
  by_contra! fit
  have pos := first.pos
  have bound := last.bound
  change a+2*W.length+B ≤ Z.length at bound
  have arm := h.copy_left (s:=s) (l:=a+e) (r:=a+2*W.length+B-f) ix tg fixed pre src
    on early (by omega) (by omega) (fun t th => same t (by omega)) stream eq
    (by omega) (by omega)
  exact arm_no_three arm.1 first middle last left right front back big gap

theorem Records.three_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream53 T one W) (eq : Y.w = F++ten W++G)
    (cp : ClearCopy O Y (active N (Incoming.solve A n)) j (a+e) w s)
    (on : i ∈ active N (Incoming.solve A n)) (before : i ≤ j)
    (first : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (middle : Bar (nextRoots T one) Y.w d ⟨a+W.length,B⟩)
    (last : Bar (nextRoots T one) Y.w d ⟨a+2*W.length,B⟩)
    (lo : F.length < a) (hi : a+2*W.length+B < F.length+10*W.length)
    (left : e ≤ 21*d) (right : f ≤ 21*d)
    (front : NoSpill (nextRoots T one) Y.w a B e)
    (back : NoSpill (nextRoots T one) (invRev Y.w) (Y.w.length-(a+2*W.length+B)) B f)
    (big : 22*d < B) (gap : B < W.length+d) (wide : 2*W.length+B-(e+f) ≤ w) :
    U.length < s+(2*W.length+B-(e+f)) := by
  have early := cp.left _ on before
  unfold Span.stop at early
  exact h.three_bound ix tg fixed pre src stream eq on (by omega) first middle last lo hi left right front back big gap
    (fun t th => cp.at_pos t (by omega))

end Burnside253.Paths.Track

