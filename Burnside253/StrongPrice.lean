-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongMargin
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

theorem NarrowFork.tight (nf : NarrowFork T) (mix : Mix T) (hn : n=195) :
  ∀ {F H R a S X Y U b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q : Wd m},
    Ready T (withRoots T) F H R a S →
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R' →
    L'++d₃=X++P → e₃++R'=Q++Y →
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y →
    H++B++U <+: (List.replicate n a).flatten →
    113*a.length < H.length+B.length+U.length →
    Selection.Root T k b → a.length < b.length → FracPower b U →
    RecoverArm T (F++H++R) (F++(H++B)) U b → H.length ≤ 95*a.length →
    8*a.length < U.length → U.length < 11*a.length → B.length < 10*a.length →
    e₁=Q++invRev B →
    H.length ≤ (P++V++Q).length → (10*a.length < U.length ∨ d₂.length+a.length < P.length) →
    b.length ≤ U.length →
    P.length < d₂.length+a.length ∧ 10*a.length < U.length ∧
    92*a.length < H.length ∧ H.length < 94*a.length ∧ 8*a.length < B.length ∧
    9*a.length < b.length ∧ b.length < 10*a.length ∧ U.length < a.length+b.length ∧
    H.length < 83*a.length+U.length ∧ 30*a.length < B.length+2*U.length := by
  intro F H R a S X Y U b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q
    r cut hp hq hm sub large hb lt fr recov sh wide cap ss be hg alt qU
  have one : OneCap T a := nf r sub (by rw [List.length_append];omega) hb lt fr recov sh wide qU
  have strict := one.margins mix (by omega) r cut hp hq hm
  have long : 10*a.length < U.length := by omega
  have ha := r.root
  have fw : FracPower a U := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨i,x⟩ := (frac_iff ha.prim [] U []).mp fw
  obtain ⟨j,y⟩ := (frac_iff hb.prim [] U []).mp fr
  have cx : (nextRoots T r.pos).family.current (lineOf a ha.prim i) := ⟨_,ha,i,rfl⟩
  have cy : (nextRoots T r.pos).family.current (lineOf b hb.prim j) := ⟨_,hb,j,rfl⟩
  have diff : lineOf a ha.prim i ≠ lineOf b hb.prim j := fun e =>
    lt.ne (congrArg Line.p e)
  have mt := x.common y le_rfl le_rfl le_rfl le_rfl
  rw [Nat.add_sub_cancel_left,List.length_nil] at mt
  have z : U.length < a.length + b.length := (overlap cx cy diff mt).2.1
  have top : b.length < 10*a.length := by
    by_contra! bad
    exact (nextRoots T r.pos).family.exclude cx cy bad 0 0
      (fun i hi => mt _ (by omega) (by change i < 10*a.length at hi;omega))
  have len := congrArg List.length r.eq
  have size := congrArg List.length cut.hv
  simp only [be,List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at size len hg
  rw [hn] at len
  omega
#print axioms NarrowFork.tight
end Burnside253.Paths.WindowTurn
