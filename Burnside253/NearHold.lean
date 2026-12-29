-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearSix
import Burnside253.TailRotation
import Burnside253.Lower227Join
import Burnside253.ViewFinish
import Burnside253.Products227
import Burnside253.Lower227Join
import Burnside253.FastMix

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {X Y Z a b P Q U V F G H K : Wd m}
    {A : Chain} {g : Cube T (withRoots T) hn N p O}

variable [Stable T] [Splice6 T]

theorem NewFree.fixed_rotation (ha : NewFree T a) (lb : 195 ≤ n)
    (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z) (j : ℕ) :
    NewFree T (a.rotate j) ∧ ∃ W ∈ fixedWords T, ten (a.rotate j) <:+: W := by
  obtain ⟨L,R,rfl⟩ := sub
  have longer := fixed_join227 (d:=11) lb ha fixed fixed (by decide)
  exact ⟨ha.rotate (by omega) j,_,longer,(rotation_infix a j 10).trans (List.infix_append L _ R)⟩

omit [Splice6 T] in
theorem held_mark (ha : NewFree T a) (lb : 195 ≤ n) (mix : Splice6 T)
    (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : X ∈ fixedWords T) (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (front : ∀ d, Forward ix d)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (xo : F++(List.replicate 6 a).flatten <+: O.w)
    (xx : F++(List.replicate 6 a).flatten <+: X)
    (hb : Selection.Root T k b) (phase : a = ten b++H) (quiet : QuietPowers T a 37) :
    ReachesLeft (g.v (Incoming.solve A n)).w X (F++(List.replicate 3 a).flatten) := by
  obtain ⟨Q,q⟩ := xo
  obtain ⟨R,r⟩ := xx
  have alt : joinAt a 6 F R ∈ fixedWords T := by rw [joinAt,r];exact mem
  have pos := ha.1.length_pos
  let x := Incoming.solve A n
  by_cases turned : ∃ i, On N i ∧ x i = true
  swap
  · have same : g.v x = g.v zero := by
      apply g.agree
      intro j hj
      cases bit : x j
      · rfl
      exact (turned ⟨j,hj,bit⟩).elim
    exact ⟨_,by rw [show Incoming.solve A n=x from rfl,same,g.start];exact ⟨_,q⟩,⟨_,r⟩,
      by simp only [List.length_append,length_flatten_replicate];omega⟩
  obtain ⟨i,hi,bit,before⟩ := first_turn turned
  have st : F.length+4*a.length < (O.s i).start := by
    by_contra! early
    exact Bool.noConfusion ((h.quiet_six mix lb ix front ha fixed sub q.symm alt hi early tg quiet hb phase).symm.trans bit)
  have place : O.w = F++(List.replicate 3 a).flatten++ten b++(H++(List.replicate 2 a).flatten++Q) := by
    simp only [← q,phase,List.replicate_succ,List.flatten_cons,List.replicate_zero,List.flatten_nil,List.nil_append,List.append_assoc]
  have head : (F++(List.replicate 3 a).flatten++ten b).length ≤ (O.s i).start := by
    simp only [phase,List.length_append,length_flatten_replicate] at st ⊢;omega
  obtain ⟨W,u,v,wide⟩ := g.near_protect hi bit before place hb head
  have seen : F++(List.replicate 6 a).flatten <+: O.w := ⟨_,q⟩
  rcases le_total W.length (F++(List.replicate 6 a).flatten).length with short|long
  · exact ⟨W,v,(List.prefix_of_prefix_length_le u seen short).trans ⟨_,r⟩,by omega⟩
  exact ⟨_,(List.prefix_of_prefix_length_le seen u long).trans v,⟨_,r⟩,
    by simp only [List.length_append,length_flatten_replicate];omega⟩

theorem cyclic_place8 (hit : CycContains a (ten b)) :
    ∃ j, ∃ D H K : Wd m, a.rotate j = ten b++H ∧ (List.replicate 8 a).flatten = D++(List.replicate 6 (a.rotate j)).flatten++ten b++K := by
  obtain ⟨z,L,R,e⟩ := hit
  let t := z+L.length
  let C := a.take (t%a.length)
  let E := a.drop (t%a.length)
  have cut : C++E = a := List.take_append_drop ..
  have r : E++C = a.rotate t := (List.rotate_eq_drop_append_take_mod ..).symm
  have part : a.rotate t = ten b++(R++L) := by
    unfold t
    rw [← List.rotate_rotate,← e,List.append_assoc L (ten b) R,
      List.rotate_append_length_eq,List.append_assoc]
  refine ⟨t,C,R++L,(R++L)++E,part,?_⟩
  have rep : (List.replicate 8 a).flatten = C++(List.replicate 6 (E++C)).flatten++(E++C)++E := by
    rw [← cut]
    simp only [List.replicate_succ,List.flatten_cons,List.replicate_zero,List.flatten_nil,
      List.append_nil,List.append_assoc]
  rw [rep,r,part]
  simp only [List.append_assoc]

omit [Stable T] [Splice6 T] in
theorem place_eight {L : Wd m} (cut : P=L++U) (free : FreeMod n T.Rel 10 k U) (hn : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (occ : ten a <:+: Z) (eq : P = F++(List.replicate 8 a).flatten++G) :
    ∃ b j D H, Selection.Root T k b ∧ a.rotate j = ten b++H ∧
      F++D++(List.replicate 6 (a.rotate j)).flatten <+: L := by
  have pos : 1 ≤ n := by
    exact hn
  obtain ⟨b,hb,cy,_⟩ := ha.hidden_root pos old occ
  obtain ⟨j,D,H,K,start,place⟩ := cyclic_place8 cy
  let W := F++D++(List.replicate 6 (a.rotate j)).flatten
  have full : P = W++(ten b++(K++G)) := by
    simp only [eq,place,W,List.append_assoc]
  have len : W.length ≤ L.length := by
    by_contra! bad
    have s : ten b++(K++G) <:+ P := ⟨W,full.symm⟩
    have o : U <:+ P := ⟨L,cut.symm⟩
    have cmp := congrArg List.length (cut.symm.trans full)
    rw [List.length_append,List.length_append] at cmp
    have sub := List.suffix_of_suffix_length_le s o (by omega)
    exact free.2 b hb.prim (fun i _ hi => hb.fresh i hi)
      ((List.prefix_append _ _).isInfix.trans sub.isInfix)
  exact ⟨b,j,D,H,hb,start,List.prefix_of_prefix_length_le
    (show W <+: P from ⟨_,full.symm⟩) (show L <+: P from ⟨_,cut.symm⟩) len⟩



omit [Splice6 T] in
theorem held_flexible {L R I : Wd m}
    (lb : 195 ≤ n) (mix : Splice6 T) (ha : NewFree T a)
    (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : P++I ∈ fixedWords T) (eq : P=F++(List.replicate 8 a).flatten++G)
    (cut : P=L++U) (free : FreeMod n T.Rel 10 k U)
    (quiet : QuietPowers T a 37) (odd : n%2=1) (sel : Selection.UpTo T k) (pos : 0 < k)
    (band : Flexible T (by omega) (L++R)) :
    ReachesLeft (Decided.rule227 lb T (L++R)) (P++I) (F++(List.replicate 3 a).flatten) := by
  have old := (TailChart.fixed_strip (by omega) fixed).1
  obtain ⟨b,j,D,H,hb,start,tail⟩ := place_eight cut free (by omega) ha old sub eq
  obtain ⟨fresh,W,hw,occ⟩ := ha.fixed_rotation lb fixed sub j
  obtain ⟨N,p,O,A,g,ix,e,h,tg,front⟩ := flex_front (by omega) band
  have comp := Computed.make g ix h tg
  have code := ((Decided.band227 lb odd sel pos).mp comp).2
  rw [e] at code
  rw [code]
  have xo := tail.trans (show L <+: O.w from ⟨_,e.symm⟩)
  have xx := tail.trans (show L <+: P++I from
    (show L <+: P from ⟨_,cut.symm⟩).trans (List.prefix_append _ _))
  obtain ⟨J,hJ,u,le⟩ := held_mark fresh lb mix hw occ mem ix h front tg xo xx hb start (quiet.rotate j)
  exact ⟨_,hJ,u,by simp only [List.length_append,length_flatten_replicate,List.length_rotate] at le ⊢;omega⟩

open FreeGroup (invRev)
variable {I J : Wd m}

omit [Splice6 T] in
theorem held_normal (lb : 195 ≤ n) (odd : n%2=1) (mix : Splice6 T)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (fr : FracPower a K) (long : 8*a.length < K.length)
    (mem : F++K++G++I ∈ fixedWords T) (right : invRev I++J ∈ fixedWords T)
    (bound : ∀ c P Z, F++K++G=P++[c] → J=invRev [c]++Z → False)
    (quiet : QuietPowers T a 37)
    (band : Flexible T (by omega) (T.can k ((F++K++G++I)++(invRev I++J)))) :
    F++K.take (3*a.length+1) <+: Decided.rule227 lb T ((F++K++G++I)++(invRev I++J)) := by
  obtain ⟨j,hit⟩ := S44.rot_pow_prefix (k:=8) ha.1.length_pos fr long.le
  obtain ⟨C,hC⟩ := hit
  obtain ⟨fresh,W,hw,occ⟩ := ha.fixed_rotation lb fixed sub j
  have old := (Decided.fixed_spec227 lb odd sel pos).1
  obtain ⟨L,D₁,D₂,D₃,R,tri,cut,_,word⟩ := T.toTower.ih10_step le_rfl
    (old.ih2 mem) (old.ih2 right) bound
  rw [word, List.append_assoc L] at band
  have src : F++K++G = F++(List.replicate 8 (a.rotate j)).flatten++(C++G) := by
    rw [←hC];simp only [List.append_assoc]
  obtain ⟨A,u,v,w⟩ := held_flexible lb mix fresh hw occ mem src cut tri.1 (quiet.rotate j) odd sel pos band
  have ee (W : Wd m) : Decided.rule227 lb T W = Decided.rule227 lb T (T.can k W) := old.can_ext _
  rw [ee,word,List.append_assoc L]
  have left : F++K.take (3*a.length+1) <+: F++K++G++I := by
    have x : F++K.take (3*a.length+1) <+: F++K := ⟨K.drop (3*a.length+1),by rw [List.append_assoc,List.take_append_drop]⟩
    exact (x.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  exact (List.prefix_of_prefix_length_le left v (by simp only [List.length_append,List.length_take,List.length_rotate,length_flatten_replicate] at w ⊢;omega)).trans u

#print axioms held_flexible
#print axioms held_normal
end Burnside253.Paths.Hub
