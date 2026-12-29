-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextWindowHub
import Burnside253.NextReflect
import Burnside253.NextBudgetShort

/-! The eleven-period retained gate determines a common left endpoint
of the two isolated turns. Their right cuts cost less than ten periods
each, even without a later visible marker. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Descending (State Chain entry live)
open Square (Bar Span)
open Burnside253.Step (withRoots)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {x : State}
    {L U R a S X G Y : Wd m}
theorem Ready.seed31Sharp (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    (upper : U.length+52*a.length ≤ n*a.length) :
    ∃ Q, Pair.Cut (X++G++Y) (eleven (invRev a)) Q ∧
      X.length+21*a.length ≤ Q.length ∧ Q.length+11*a.length ≤ X.length+G.length ∧
      X.length+U.length+G.length+31*a.length < Q.length+n*a.length+10*a.length ∧
      Q.length+n*a.length < X.length+U.length+G.length+41*a.length ∧
      T.toTower.cls k Q = T.toTower.cls k L * T.toTower.cls k (Track.offset a true) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,_,hh,_,_⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have len : 42*a.length ≤ d₂.length+V.length := by omega
  have long : 31+11 ≤ n := by
    by_contra! low
    have := Nat.mul_le_mul_right a.length (show n ≤ 41 by omega)
    have := h.root.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := (List.replicate 31 (invRev a)).flatten
  let t := eleven (invRev a)
  have lb : b.length = 31*a.length := by
    unfold b;rw [length_flatten_replicate,FreeGroup.invRev_length]
  have lt : t.length = 11*a.length := by rw [show t = eleven (invRev a) from rfl,eleven,length_flatten_replicate,FreeGroup.invRev_length]
  have both : b++t <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++t = (List.replicate (31+11) (invRev a)).flatten by rw [flatten_replicate_add];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++t <+: d₂++V :=
    List.prefix_of_prefix_length_le both base (by simp only [List.length_append,lb,lt];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ t).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++t++E = V := by
    have aux : d₂++(C++t++E) = d₂++V := calc
      _ = (d₂++C)++t++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have lengths := congrArg List.length hv
  have lens := congrArg List.length hp
  have shift := congrArg List.length hC
  simp only [List.length_append,lb,lt] at lengths lens shift
  refine ⟨L'++d₃++C,⟨E++H++Y,?_⟩,?_,?_,?_,?_,?_⟩
  · change _ = _ ++ t ++ _
    rw [← hv,← List.append_assoc X,← List.append_assoc X,← hp]
    simp only [List.append_assoc]
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · have eq : T.can k (L'++d₃++C) = T.can k (L++b) := by
      rw [cut.hL,← hC,← setData_can_of_le T D le_rfl]
      apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
      have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
    exact ((T.toTower.cls_eq_iff le_rfl).mpr eq).trans (T.toTower.cls_append _ _ _)


namespace Track
open Hub
variable {O O' : Config m} {A B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q O'}
local notation "cv" => T.toTower.cls k

private theorem left_of_gate {F : Roots (Fin m × Bool)} {p : ℕ} {I J : Span}
    {P V W A : Wd m}
    (first : Bar F (P++A++V) p I) (second : Bar F (P++A++W) p J)
    (l : I.start ≤ P.length) (r : J.start ≤ P.length)
    (l' : P.length+p ≤ I.stop) (r' : P.length+p ≤ J.stop)
    (w : p ≤ A.length) : J.start ≤ I.start := by
  by_contra! bad
  obtain ⟨_,x,_,xp,rx⟩ := first
  obtain ⟨_,y,_,yp,ry⟩ := second
  have copy (s : ℕ) (hs : s < P.length+A.length) : (P++A++V)[s]? = (P++A++W)[s]? := by
    rw [← List.length_append] at hs
    rw [List.getElem?_append_left hs,List.getElem?_append_left hs]
  let t := J.start-1
  have eq : t+1=J.start := by unfold t;omega
  have pos := x.pos
  apply ry.left _ eq
  calc
    _ = (P++A++V)[t]? := (copy t (by omega)).symm
    _ = some (x.letter t) := rx.at_pos _ (by omega) (by omega)
    _ = some (x.letter (t+p)) := by rw [←xp,x.periodic]
    _ = (P++A++V)[t+p]? := (rx.at_pos _ (by omega) (by omega)).symm
    _ = (P++A++W)[t+p]? := copy _ (by omega)
    _ = some (y.letter (t+p)) := ry.at_pos _ (by omega) (by omega)
    _ = _ := by rw [←yp,y.periodic]

namespace Cube
variable (g : Cube T D hn N p O)

theorem pin_gate (hi : On N i) :
    let z := patch i false true false
    ∃ Q, Pair.Cut (g.v z).w (eleven (invRev (O.phase p i))) Q ∧
      ((g.v z).s i).start ≤ Q.length ∧ Q.length+p i ≤ ((g.v z).s i).stop ∧
      ((g.v z).s i).start+(O.s i).width+g.w z i+31*p i < Q.length+n*p i+10*p i ∧
      Q.length+n*p i < ((g.v z).s i).start+(O.s i).width+g.w z i+41*p i ∧
      cv Q = cv (O.pre i) * cv (offset (O.phase p i) true) := by
  obtain ⟨L,U,R,a,S,X,G,Y,r,w,per,old,out,st,st',wd,wd'⟩ := (g.pin_step hi).side
  obtain ⟨e,b⟩ := Config.at_ready r old st per
  have upper : ((g.v zero).s i).width + 52*p i ≤ n*p i := by
    have hh := (g.valid zero).high i hi (by simp [active_zero])
    simp only [active_zero,debt,Finset.notMem_empty,ite_false,Nat.add_zero] at hh
    omega
  rw [g.start,wd,per] at upper
  obtain ⟨Q,cut,lo,up,s,t,eq⟩ := r.seed31Sharp g.rules.selected w upper
  dsimp only [Cube.w,Span.stop]
  rw [out,e,b,wd,per,wd',st']
  exact ⟨Q,cut,by omega,by omega,s,t,eq⟩

theorem pin_transfer (f : Cube T D hn M q O') (hi : On N i) (hj : On M j)
    (span : O.s i = O'.s j) (pr : p i = q j)
    (base : O.pre i = O'.pre j) (phase : O.phase p i = O'.phase q j) :
    f.w (patch j false true false) j < g.w (patch i false true false) i + 20*p i := by
  let z := patch i false true false
  obtain ⟨P,⟨V,ex⟩,lo,up,_,s,eq⟩ := g.pin_gate hi
  obtain ⟨Q,⟨W,ey⟩,lo',up',t,_,eq'⟩ := f.pin_gate hj
  rw [←base,←phase] at eq'
  rw [←phase] at ey
  have c := (g.valid z).can
  let y := patch j false true false
  have d := (f.valid y).can
  change (g.v z).w = _ at ex
  change (f.v y).w = _ at ey
  rw [ex] at c
  rw [ey] at d
  have gate := gate11 ((g.phase_root hi).inverse le_rfl)
  obtain rfl := gate.left_eq (T:=T.toTower) le_rfl c d (eq.trans eq'.symm)
  have a := (g.valid z).bar _ hi
  have b := (f.valid y).bar _ hj
  rw [ex] at a
  rw [ey,←pr] at b
  rw [←pr] at up' t
  have h := left_of_gate a b lo lo' up up' (by
    rw [eleven,length_flatten_replicate,FreeGroup.invRev_length,g.phase_length hi];omega)
  have e := left_of_gate b a lo' lo up' up (by
    rw [eleven,length_flatten_replicate,FreeGroup.invRev_length,g.phase_length hi];omega)
  rw [←span] at t
  unfold z y at *
  omega

end Cube
end Track
end Burnside253.Paths
