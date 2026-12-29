-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ResidueLine
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open First BurnsideOdd.S71d Burnside253.Stage
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}

/-- This condition is the only outstanding implication in the induction.
It is restricted to two configurations, both at consecutive ranks. -/
def Remainder (T : TowerFull m n 10 0 (k : ℕ∞))
    (T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)) : Prop :=
  ∀ {F H R a S X Y U b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q : Wd m},
    Ready T' (withRoots T') F H R a S →
    ((setData T' (withRoots T')).toTower.ctxS (k+1+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R' →
    L'++d₃=X++P → e₃++R'=Q++Y →
    ((setData T' (withRoots T')).toTower.ctxS (k+1+1) 10).MaxOcc X (P++V++Q) Y →
    H++B++U <+: (List.replicate n a).flatten →
    113*a.length < H.length+B.length+U.length →
    Selection.Root T' (k+1) b → a.length < b.length → FracPower b U →
    RecoverArm T' (F++H++R) (F++(H++B)) U b → H.length ≤ 95*a.length →
    8*a.length < U.length → U.length < 11*a.length → B.length < 10*a.length →
    e₁=Q++invRev B →
    let g := (P++V++Q).length
    (H.length ≤ g ∧ (10*a.length < U.length ∨ d₂.length+a.length < P.length)) →
    ((Opposed T a ∧ OneCap T' a ∧ P.length < d₂.length+a.length ∧
       10*a.length < U.length ∧ 92*a.length < H.length ∧ H.length < 94*a.length ∧
       8*a.length < B.length ∧ 9*a.length < b.length ∧ b.length < 10*a.length ∧
       U.length < a.length+b.length ∧ H.length < 83*a.length+U.length ∧
       30*a.length < B.length+2*U.length) ∨
     (¬Opposed T a ∧ ¬OneCap T' a ∧ ResidualLine T a ∧
       93*a.length < H.length ∧ H.length < 94*a.length ∧ 9*a.length < B.length ∧
       9*a.length < U.length ∧ U.length ≤ 10*a.length ∧ U.length < b.length ∧
       d₂.length+a.length < P.length ∧ P.length < d₂.length+2*a.length ∧
       g < 94*a.length)) → False

set_option maxHeartbeats 1000000 in
theorem NearPay.step [Stable T] [Splice6 T] (mix : Mix T') (hn : n=195)
    (sel : Selection.UpTo T k) (pos : 0<k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (res : Remainder T T') : NearPay T' := by
  intro F H R a S X Y U b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q
    r cut hp hq hm sub large hb lt fr recov sh wide cap ss be g bad
  apply res r cut hp hq hm sub large hb lt fr recov sh wide cap ss be bad
  change H.length ≤ (P++V++Q).length ∧ _ at bad
  obtain ⟨hg,alt⟩ := bad
  have six : Splice6 T := inferInstance
  have lb : 195 ≤ n := by omega
  have odd : n%2=1 := by omega
  by_cases qU : b.length ≤ U.length
  · left
    have nf : NarrowFork T' := NarrowFork.promote six lb odd sel pos can rels
    have small := nf.tight mix hn r cut hp hq hm sub large hb lt fr recov sh wide cap ss be hg alt qU
    have wq := small.2.2.2.2.2.1
    have one : OneCap T' a := nf r sub (by rw [List.length_append];omega) hb lt fr recov sh wide qU
    exact ⟨recov.force_opposed six lb odd sel pos can rels r sub
      (by rw [List.length_append];omega) hb lt fr wide qU (by omega) sh,one,small⟩
  right
  have fw : FracPower a U := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  have small : U.length ≤ 10*a.length :=
    le_of_not_gt fun big => qU (near_size r.pos r.root hb lt fw fr big).1
  have more := alt.resolve_left small.not_gt
  have gap : ¬OneCap T' a := fun o => more.not_ge (o.margins mix lb r cut hp hq hm).le
  have non : ¬Opposed T a := fun opp => gap (opp.single lb sel can rels r.root)
  have line : ResidualLine T a := by
    by_contra none
    exact gap (cap_of_no_line hn sel can rels r.root none)
  refine ⟨non,gap,line,?_⟩
  have up := (r.margins8 mix (by omega) rfl cut hp hq hm).1
  have total := congrArg List.length r.eq
  have parts := congrArg List.length cut.hv
  rw [be] at parts
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,hn] at total parts hg ⊢
  omega

#print axioms NearPay.step
end Burnside253.Paths.WindowTurn
