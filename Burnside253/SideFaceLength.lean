-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceBalance
import Burnside253.TrackBridge

/-! A separator in the interior permits an IH11 splice of the two
half-states. Its old class is that of the initial word. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N j i z c w s a b u v d e : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {A B P Q : Wd m}
local notation "cv" => T.toTower.cls k

theorem ClearGate.literal (gate : ClearGate (nextRoots T one) A a b) :
    ∃ L y R, Selection.Root T k y ∧ A = L ++ ten y ++ R ∧
      L.length = a ∧ (L++ten y).length = b := by
  obtain ⟨x,⟨y,hy,r,rfl⟩,rfl,rd⟩ := gate
  change Selection.Root T k y at hy
  change Reads A _ a (a+10*y.length) at rd
  let M := (A.drop a).take (10*y.length)
  have le := rd.bound
  have size : M.length = 10*y.length := by
    unfold M
    rw [List.length_take,List.length_drop]
    omega
  have fr : FracPower y M := by
    apply fracPower_of_letters hy.prim.length_pos (ρ:=r+a)
    intro i hi
    rw [size] at hi
    unfold M
    rw [List.getElem?_take_of_lt hi,List.getElem?_drop,rd.at_pos _ (by omega) (by omega),
      lineOf_pw,Nat.add_assoc]
  obtain ⟨j,eq⟩ := Sec72.eq_rotate_pow_of_frac fr size
  have cut : M = ten (y.rotate j) := eq
  have ll : (A.take a).length = a := by rw [List.length_take];omega
  refine ⟨A.take a,_,(A.drop a).drop (10*y.length),hy.rotate one le_rfl j,?_,ll,?_⟩
  · rw [←cut,List.append_assoc]
    unfold M
    rw [List.take_append_drop,List.take_append_drop]
  · rw [List.length_append,ll,←cut,size];rfl

namespace Track
variable {O Z Y C : Config m} {p : ℕ → ℕ} {x : State}

private theorem shared (pre : SamePrefix A B d) (eq : A = P++Q)
    (le : P.length ≤ d) : ∃ R, B = P++R := by
  have pref : B.take P.length = P := by
    calc
      _ = A.take P.length := by
        apply List.ext_getElem?
        intro i
        by_cases lo : i < P.length
        · rw [List.getElem?_take_of_lt lo,List.getElem?_take_of_lt lo,pre i (lo.trans_le le)]
        · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
            List.getElem?_eq_none (by rw [List.length_take];omega)]
      _ = _ := by rw [eq,List.take_left]
  exact ⟨B.drop P.length,by simpa only [pref] using (List.take_append_drop P.length B).symm⟩

theorem gate_length (old : O.w ∈ T.Can k) (left : C.w ∈ T.Can k) (right : Z.w ∈ T.Can k)
    (cls : cv O.w = cv Z.w * (cv Y.w)⁻¹ * cv C.w)
    (pre : SamePrefix Y.w C.w c) (post : SamePrefix (invRev Y.w) (invRev Z.w) d)
    (gate : ClearGate (nextRoots T one) Y.w a b) (before : b ≤ c) (after : Y.w.length-a ≤ d) :
    O.w.length+Y.w.length = C.w.length+Z.w.length := by
  obtain ⟨P,y,Q,hy,eq,lo,hi⟩ := gate.literal
  obtain ⟨R,l⟩ := shared pre eq (hi.le.trans before)
  have rev : invRev Y.w = invRev (ten y++Q) ++ invRev P := by
    rw [eq,List.append_assoc,FreeGroup.invRev_append]
  have len : (invRev (ten y++Q)).length ≤ d := by
    rw [FreeGroup.invRev_length]
    rw [eq,List.append_assoc,List.length_append] at after
    omega
  obtain ⟨S,r⟩ := shared post rev len
  have r' := congrArg invRev r
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
    ←List.append_assoc] at r'
  rw [l] at left
  rw [r'] at right
  have can : invRev S ++ ten y ++ R ∈ T.Can k :=
    T.ih11 k le_rfl y (invRev S) Q P R hy.prim hy.red hy.fresh right left 10 le_rfl
  have eo : O.w = invRev S ++ ten y ++ R := by
    apply Bridge.can_eq old can
    rw [cls,r',l,eq]
    simp only [T.toTower.cls_append]
    group
  rw [eo,l,r',eq]
  simp only [List.length_append]
  omega

namespace Cube
variable (g : Cube T D one N p O)

theorem face_balance (hj : j ≤ N)
    (first : ClearGate (nextRoots T one) (g.v x).w a b)
    (mid : ClearGate (nextRoots T one) (g.v x).w u v)
    (last : ClearGate (nextRoots T one) (g.v x).w c e)
    (before : b ≤ u) (after : v ≤ c)
    (left : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ a)
    (right : ∀ i ∈ active N x, j < i → e ≤ ((g.v x).s i).start) :
    O.w.length + (g.v x).w.length = (g.v (beforeIndex x j)).w.length +
      (g.v (fromIndex x (j+1))).w.length := by
  have ab := first.bounds.1
  have uv := mid.bounds.1
  obtain ⟨C,reach,_,pre,_⟩ := (g.reach x).clear_right (j:=j) (b:=c) g.rules
    (last.bounds.1.trans_le last.bounds.2)
    (fun i hi le => (left _ hi le).trans (by omega)) (fun i hi lt => ⟨e,last,right i hi lt⟩)
  obtain ⟨Z,reach',_,post⟩ := (g.reach x).clear_back (j:=j) (b:=(g.v x).w.length-b) g.rules
    (by have := first.bounds.2;omega)
    (fun i hi le => ⟨_,first.mirror,Nat.sub_le_sub_left (left _ hi le) _⟩)
  rw [←active_beforeIndex] at reach
  rw [←active_fromIndex] at reach'
  rw [reach.unique g.rules (g.reach _)] at pre
  rw [reach'.unique g.rules (g.reach _)] at post
  have old := (g.valid zero).can
  rw [g.start] at old
  exact gate_length old (g.valid _).can (g.valid _).can (g.class_balance x hj)
    pre post mid (by omega) (by omega)
end Cube
end Track
end Burnside253.Paths
