-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongPrice
import Burnside253.ShiftPrice
import Burnside253.FastRank
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open First BurnsideOdd.S71d Burnside253.Stage
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
/-- At the first level the very same normal forms can be built with
parameter five.  This proves the required prefix statement directly. -/
theorem NearPay.seed {U : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)} (hn : 195 ≤ n) (ho : n%2=1)
    (hs : U.toTower.RelSpecUpTo 1) (mix : Mix U)
    (fix : ∀ W, U.can 1 W = can1 n W) (nf : ∀ W, W ∈ U.Can 1 ↔ NF n W) : NearPay U := by
  intro F H R a S X Y W b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q
    r cut hp hq hm sub large hb lt fr recov sh wide cap ss be g bad
  obtain ⟨hg,alt⟩ := bad
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  have ha := r.root
  have one : OneCap U a := by
    intro I L R' P' Q' root x y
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
      have width := root.length_le;have := ha.prim.length_pos;omega
    apply (nf _).mpr
    exact NF.glue (u.infix List.infix_append_left)
      (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
      (hit.trans root.isInfix) ne
  have small := one.margins mix hn r cut hp hq hm
  have long : 10*a.length < W.length := by omega
  obtain ⟨wq,a2⟩ := near_size r.pos ha hb lt fw fr long
  have a4 : 4*a.length ≤ b.length := by
    obtain ⟨i,x⟩ := (frac_iff ha.prim [] W []).mp fw
    obtain ⟨j,y⟩ := (frac_iff hb.prim [] W []).mp fr
    have cx : (nextRoots U r.pos).family.current (lineOf a ha.prim i) := ⟨_,ha,i,rfl⟩
    have cy : (nextRoots U r.pos).family.current (lineOf b hb.prim j) := ⟨_,hb,j,rfl⟩
    have diff : lineOf a ha.prim i ≠ lineOf b hb.prim j := fun e => lt.ne (congrArg Line.p e)
    have mt := x.common y le_rfl le_rfl le_rfl le_rfl
    rw [Nat.add_sub_cancel_left,List.length_nil] at mt
    have z : W.length < a.length + b.length := (overlap cx cy diff mt).2.1
    omega
  apply recov.no_seven r sub (by rw [List.length_append];omega) hb lt wide wq a4 sh
  intro G X J K Z fx gx _ _ xx yy no
  obtain ⟨A,aspec,_,_,aeq,anf⟩ := First.initial (m:=m) (by omega : 3 ≤ n) ho
    (by decide : 5 ≤ 5) _ (towerZeroTriv_decTriv n 5 (by decide))
  obtain ⟨L,D₁,D₂,D₃,E,tri,front,_,word⟩ := A.toTower.ih10_step le_rfl
    ((anf _).mpr ((nf _).mp xx)) ((anf _).mpr ((nf _).mp yy)) no
  rw [fix,←aeq,word]
  have kept : G++X.take 1 <+: G++X := ⟨X.drop 1,by rw [List.append_assoc,List.take_append_drop]⟩
  have l : L <+: G++X := ⟨D₁,front.symm⟩
  suffices h : (G++X.take 1).length ≤ L.length from
    (List.prefix_of_prefix_length_le kept l h).trans
      ((List.prefix_append _ _).trans (List.prefix_append _ _))
  by_contra! fail
  rw [List.length_append,List.length_take] at fail
  have sz := congrArg List.length front
  rw [List.length_append,List.length_append] at sz
  have inc := List.suffix_of_suffix_length_le (List.suffix_append G X)
    (show D₁ <:+ G++X from ⟨L,front.symm⟩) (by omega)
  obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=5) ha.prim.length_pos fx (by omega)
  have ra := ha.rotate r.pos le_rfl j
  apply tri.1.2 _ ra.prim _ (pre.isInfix.trans inc.isInfix)
  intro i lo hi
  have eq : i=1 := by omega
  subst i
  rw [(aspec 1 le_rfl).1 rfl]
  have v := ra.fresh 1 le_rfl
  rwa [(hs 1 le_rfl).1 rfl] at v

#print axioms NearPay.seed
end Burnside253.Paths.WindowTurn
