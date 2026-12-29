-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongTrace
import Burnside253.StrongFirst
import Burnside253.Products227
import Burnside253.Lower227Join
import Burnside253.FastMix
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c L R P Q : Wd m}

open First BurnsideOdd.S71d Burnside253.Stage

def OneCap (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∀ {I L R P Q : Wd m}, a <+: I → L++I++R ∈ T.Can k → P++I++Q ∈ T.Can k →
      FreeGroup.mk (L++I++Q) ∉ relN T.Rel k

theorem Opposed.single [Stable T] [Splice6 T] (lb : 195 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (ha : Selection.Root T' (k+1) a) (opp : Opposed T a) : OneCap T' a := by
  intro I L R P Q root x y
  have one : 1 ≤ n := by omega
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  rw [can] at za
  have old := (TailChart.fixed_strip (by omega) za).1
  have thick : ¬QuietPowers T a 37 := by
    intro quiet
    obtain ⟨c,X,Y,hc,gx,gy,fx,fy,l,r,total⟩ := opp
    have u := quiet ((Selection.root_iff one).mpr hc) fx gx
    have v := quiet ((Selection.root_iff one).mpr (hc.inverse le_rfl)) fy (fracPower_invRev gy)
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length] at v
    omega
  obtain ⟨c,hc,inside⟩ := dense_visible lb na za hit thick 0
  rw [List.rotate_zero] at inside
  have lit := inside.trans root.isInfix
  rw [can] at x y
  have x0 := TailChart.fixed_strip (by omega) x
  have y0 := TailChart.fixed_strip (by omega) y
  have oldcan : L++I++Q ∈ T.Can k := by
    obtain ⟨A,B,w⟩ := lit
    have x1 : L++A++ten c++(B++R) ∈ T.Can k := by
      have src := x0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    have y1 : P++A++ten c++(B++Q) ∈ T.Can k := by
      have src := y0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    rw [←w]
    simpa only [ten,List.append_assoc] using T.ih11 k le_rfl c _ _ _ _ hc.prim hc.red hc.fresh x1 y1 10 le_rfl
  have fit : Fits (roots (withRoots T) n) (n+44) (L++I++Q) := by
    intro z hz V occ fv
    rcases List.infix_append_iff.mp occ with fst | snd | ⟨Y,U,rfl,hy,hu⟩
    · exact x0.2 _ hz _ (fst.trans List.infix_append_left) fv
    · exact y0.2 _ hz _ (snd.trans List.infix_append_right) fv
    have tail := List.suffix_append L I
    have le : Y.length ≤ I.length := by
      by_contra! large
      have cross := List.suffix_of_suffix_length_le tail hy large.le
      have fi := Sec72.fracPower_infix fv (cross.isInfix.trans List.infix_append_left)
      exact opp.impossible_line one na old hit ((Selection.root_iff one).mp hz)
        (Sec72.fracPower_infix fi root.isInfix)
    have part := List.suffix_of_suffix_length_le hy tail le
    have vu : Y++U <:+: I++Q :=
      List.infix_append_iff.mpr (.inr (.inr ⟨Y,U,rfl,part,hu⟩))
    apply y0.2 _ hz _ _ fv
    rw [List.append_assoc]
    exact vu.trans List.infix_append_right
  rw [same_kernel rels]
  apply Bridge.subword (by omega) rfl sel (widen (p:=44) ⟨oldcan,fit⟩ (by decide)) (List.infix_refl _)
  intro e
  have sz := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_nil] at sz
  have width := root.length_le
  have := ha.prim.length_pos;omega

def NarrowFork (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {F H R a S C W b : Wd m},
    Ready T (withRoots T) F H R a S →
    C++W <+: (List.replicate n a).flatten → 113*a.length < C.length+W.length →
    Selection.Root T k b → a.length < b.length → FracPower b W →
    RecoverArm T (F++H++R) (F++C) W b → H.length ≤ 95*a.length →
    8*a.length < W.length → b.length ≤ W.length → OneCap T a

theorem NarrowFork.seed {U : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)}
    (_one : 1 ≤ n) (hs : U.toTower.RelSpecUpTo 1)
    (nf : ∀ W, W ∈ U.Can 1 ↔ NF n W) : NarrowFork U := by
  intro F H R₀ a S C W b ready _ _ _ _ _ _ _ _ _ I L R P Q root x y
  have ha := ready.root
  have width := root.length_le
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

theorem NarrowFork.promote [Stable T] (six : Splice6 T) (lb : 195 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) :
    NarrowFork T' := by
  intro F H R a S C W b ready sub large hb lt fr h sh wide wideQ
  have ha := ready.root
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fw
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fr
  have cx : (nextRoots T' ready.pos).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T' ready.pos).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have diff : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    lt.ne (congrArg Line.p e)
  have mt := x.common y le_rfl le_rfl le_rfl le_rfl
  rw [Nat.add_sub_cancel_left,List.length_nil] at mt
  have z : W.length < a.length + b.length := (overlap cx cy diff mt).2.1
  have opp := h.force_opposed six lb odd sel pos can rels ready sub large hb lt fr wide wideQ (by omega) sh
  intro I L R₀ P Q root x y
  exact opp.single lb sel can rels ha root x y

#print axioms NarrowFork.seed
#print axioms NarrowFork.promote
end Burnside253.Paths.WindowTurn
