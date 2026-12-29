-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearDense
import Burnside253.NearBand

/-! Split according to whether the root itself contains an old separator.
If not, all old readings in its powers, and hence also the opposite
periodic arm, are short enough for the initial chart. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
open First BurnsideOdd.S71d Burnside253.Stage
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c L R P Q : Wd m}

theorem near_size (one : 1 ≤ n) (ha : Selection.Root T k a)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (fa : FracPower a W) (fb : FracPower b W) (long : 10*a.length < W.length) :
    b.length ≤ W.length ∧ 2*a.length ≤ b.length := by
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fa
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fb
  have cx : (nextRoots T one).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T one).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have diff : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    lt.ne (congrArg Line.p e)
  have mt := x.common y le_rfl le_rfl le_rfl le_rfl
  rw [Nat.add_sub_cancel_left,List.length_nil] at mt
  have z : W.length < a.length + b.length := (overlap cx cy diff mt).2.1
  have cap : b.length < 10*a.length := by
    by_contra! bad
    exact (nextRoots T one).family.exclude cx cy bad 0 0
      (fun i hi => mt _ (by omega) (by change i < 10*a.length at hi;omega))
  omega

theorem near_rule [Stable T] (lb : 195 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (X : Wd m) :
    T'.can (k+1) X = Decided.rule227 lb T X := by
  apply T'.toTower.can_eq_of_cls_mem le_rfl
  · rw [can,Decided.fixed_eq227 lb odd sel pos]
    exact ⟨X,rfl⟩
  have cls := ((Decided.spec227 lb T X).result227 lb).2.symm
  have eq := QuotientGroup.eq.mp cls
  apply QuotientGroup.eq.mpr
  change _ ∈ relN T'.Rel (k+1)
  rw [same_kernel rels]
  exact eq

set_option maxHeartbeats 1200000 in
theorem ForkPay.promote [Stable T] (six : Splice6 T) (lb : 195 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) :
    ForkPay T' := by
  intro a b C W I ha hb lt sub late fr ip short early
  have one : 1 ≤ n := by omega
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  have nb : NewFree T b := ⟨hb.prim,hb.red,fun j hj => by rw [←rels j hj];exact hb.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  obtain ⟨Y,yb,occ⟩ := hb.short one
  rw [can] at za yb
  have old := (TailChart.fixed_strip (by omega) za).1
  by_cases free : Sec72.Free (nextRoots T one).set 10 a
  swap
  · unfold Sec72.Free at free
    push Not at free
    obtain ⟨c,hc,inside⟩ := free
    exact .inl (dense_mix lb sel can rels ha hb lt sub late fr ip short early na old hit hc inside)
  right
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨long,over⟩ := near_size one ha hb lt fw fr (by omega)
  have q1 : QuietPowers T a 37 := fun _ hc _ fr run => by
    have := count_first one na old hit free hc fr run
    omega
  have q2 : QuietPowers T b 74 :=
    fun _ hc _ => count_next one na old hit q1 hb.prim fw fr long over hc
  intro F V J K U fv size fj deep x y no
  rw [can] at x y
  have band := quiet_band lb na za hit nb yb occ q1 q2 fv size fj deep x y no
  rw [near_rule lb odd sel pos can rels]
  have result := held_normal (G:=[]) lb odd six sel pos na za hit fv size
    (by rw [List.append_nil];exact x) y (by rw [List.append_nil];exact no) q1
    (by rw [List.append_nil];exact band)
  rw [List.append_nil] at result
  obtain ⟨z,pz⟩ := List.prefix_of_prefix_length_le (List.take_prefix 1 V) (List.take_prefix (3*a.length+1) V) (by simp only [List.length_take];omega)
  exact (show F++V.take 1 <+: F++V.take (3*a.length+1) from ⟨z,by rw [List.append_assoc,pz]⟩).trans result

theorem ForkPay.seed {U : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)}
    (one : 1 ≤ n) (hs : U.toTower.RelSpecUpTo 1)
    (nf : ∀ W, W ∈ U.Can 1 ↔ NF n W) : ForkPay U := by
  intro a b C W I ha hb lt sub late fr ip short early
  left
  intro L R P Q x y
  have cap := near_limit one ha hb lt (show FracPower a W from
    ⟨n,List.infix_append_right.trans sub.isInfix⟩) fr
  have root : a <+: I := List.prefix_of_prefix_length_le (by
    have := S41.pow_prefix_pow a one
    rwa [S41.pow_one] at this) ip (by omega)
  rcases run_or_break (FreeGroup.IsReduced.infix ha.red List.infix_append_left)
    (List.length_pos_iff.mp ha.prim.length_pos) with ⟨e,c,ec⟩|⟨c,d,hit,ne⟩
  · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
    have hi := ha.prim _ _ h
    rw [hi,S41.pow_one] at h
    exfalso
    apply ha.fresh 1 le_rfl
    rw [(hs 1 le_rfl).1 rfl,h]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,← List.replicate_add]
    exact isReduced_rep _ _
  have u := (nf _).mp x
  have v := (nf _).mp y
  refine U.ih9 _ le_rfl _ _ ?_ (List.infix_refl _) ?_
  swap
  · intro e
    have sz := congrArg List.length e
    simp only [List.length_append,List.length_nil] at sz
    have := ha.prim.length_pos;omega
  apply (nf _).mpr
  exact NF.glue (u.infix List.infix_append_left)
    (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
    (hit.trans root.isInfix) ne

#print axioms ForkPay.seed
#print axioms ForkPay.promote
#print axioms ForkPay.near
end Burnside253.Paths.WindowTurn
