-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongSix
import Burnside253.TailRotation
import Burnside253.Lower227Join
import Burnside253.ViewFinish


namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {X Y Z a b P Q U V F G H K : Wd m}
    {A : Chain} {g : Cube T (withRoots T) hn N p O}

theorem full_mark [Stable T] (ha : NewFree T a) (lb : 195 ≤ n) (mix : Splice6 T)
    (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : X ∈ fixedWords T) (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (front : ∀ d, Forward ix d) (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (xo : F++(List.replicate 6 a).flatten <+: O.w)
    (xx : F++(List.replicate 6 a).flatten <+: X)
    (hb : Selection.Root T k b) (lit : ten b <:+: a) :
    ReachesLeft (g.v (Incoming.solve A n)).w X F := by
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
      by rw [List.length_append,length_flatten_replicate];omega⟩
  obtain ⟨i,hi,bit,before⟩ := first_turn turned
  have st : F.length+a.length < (O.s i).start := by
    by_contra! early
    exact Bool.noConfusion ((h.solve_old_six mix lb ix front ha fixed sub q.symm alt hi early tg).symm.trans bit)
  obtain ⟨L,C,lit⟩ := lit
  have place : O.w = F++L++ten b++(C++(List.replicate 5 a).flatten++Q) := by
    conv => lhs;rw [←q,show 6=5+1 by decide,List.replicate_succ,List.flatten_cons]
    conv => lhs;arg 1;arg 2;arg 1;rw [←lit]
    simp only [List.append_assoc]
  have first : F++L++ten b <+: F++(List.replicate 6 a).flatten := by
    refine ⟨C++(List.replicate 5 a).flatten,?_⟩
    rw [←List.append_assoc, List.append_assoc F, List.append_assoc F,lit]
    simp only [List.replicate_succ,List.flatten_cons,List.append_assoc]
  have head : (F++L++ten b).length ≤ (O.s i).start := by
    rw [←lit,List.length_append,List.length_append] at st
    rw [List.length_append,List.length_append];omega
  obtain ⟨W,u,v,wide⟩ := g.near_protect hi bit before place hb head
  rw [List.length_append] at wide
  have seen : F++(List.replicate 6 a).flatten <+: O.w := ⟨_,q⟩
  rcases le_total W.length (F++(List.replicate 6 a).flatten).length with short|long
  · exact ⟨W,v,(List.prefix_of_prefix_length_le u seen short).trans ⟨_,r⟩,by omega⟩
  exact ⟨_,(List.prefix_of_prefix_length_le seen u long).trans v,⟨_,r⟩,
    by rw [List.length_append,length_flatten_replicate];omega⟩


open WindowTurn
open FreeGroup (invRev)

theorem dense_visible [Stable T] [Splice6 T] (lb : 195 ≤ n)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 37) :
    ∀ j, ∃ c, Selection.Root T k c ∧ ten c <:+: a.rotate j := by
  intro j
  by_contra! miss
  have one : 1 ≤ n := by omega
  obtain ⟨fresh,W,fix,hit⟩ := ha.fixed_rotation lb fixed sub j
  have free : Sec72.Free (nextRoots T one).set 10 (a.rotate j) :=
    fun c hc => miss c hc
  have quiet : QuietPowers T (a.rotate j) 37 := by
    intro c hc Y fr run
    have := count_first one fresh (TailChart.fixed_strip (by omega) fix).1 hit free hc fr run
    omega
  obtain ⟨j',eq⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
  exact thick (eq ▸ quiet.rotate j')

variable {I J : Wd m}
theorem dense_front [Stable T] (lb : 195 ≤ n) (mix : Splice6 T)
    (odd : n%2=1) (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 37)
    (mem : X ∈ fixedWords T)
    (fx : F++K <+: X) (fo : F++K <+: Y) (fr : FracPower a K)
    (deep : 6*a.length ≤ K.length) (band : Flexible T (by omega) Y) :
    ReachesLeft (Decided.rule227 lb T Y) X F := by
  obtain ⟨j,hit⟩ := S44.rot_pow_prefix (k:=6) ha.1.length_pos fr deep
  obtain ⟨fresh,W,hw,occ⟩ := ha.fixed_rotation lb fixed sub j
  obtain ⟨c,hc,lit⟩ := dense_visible lb ha fixed sub thick j
  obtain ⟨N,p,O,A,g,ix,e,h,tg,front⟩ := flex_front (by omega) band
  have comp := Computed.make g ix h tg
  have code := ((Decided.band227 lb odd sel pos).mp comp).2
  rw [e] at code
  rw [code]
  have pre : F++(List.replicate 6 (a.rotate j)).flatten <+: F++K := by
    obtain ⟨U,t⟩ := hit
    exact ⟨U,by rw [List.append_assoc,t]⟩
  exact full_mark fresh lb mix hw occ mem ix h front tg
    (pre.trans (by rwa [e])) (pre.trans fx) hc lit

theorem dense_band [Stable T] (lb : 195 ≤ n) (odd : n%2=1) (mix : Splice6 T)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 37)
    (fr : FracPower a K) (long : 7*a.length < K.length)
    (mem : F++K++I ∈ fixedWords T) (right : invRev I++J ∈ fixedWords T)
    (bound : ∀ c P Z, F++K=P++[c] → J=invRev [c]++Z → False)
    (band : Flexible T (by omega) (T.can k ((F++K++I)++(invRev I++J)))) :
    F++K.take 1 <+: Decided.rule227 lb T ((F++K++I)++(invRev I++J)) := by
  have old := (Decided.fixed_spec227 lb odd sel pos).1
  obtain ⟨L,D₁,D₂,D₃,R,tri,cut,_,word⟩ := T.toTower.ih10_step le_rfl
    (old.ih2 mem) (old.ih2 right) bound
  obtain ⟨j,hit⟩ := S44.rot_pow_prefix (k:=7) ha.1.length_pos fr long.le
  let V := (List.replicate 6 (a.rotate j)).flatten
  have pre7 : V++a.rotate j <+: K := by
    unfold V
    rw [show 7=6+1 by decide,flatten_replicate_add,S41.pow_one] at hit
    exact hit
  obtain ⟨c,hc,lit⟩ := dense_visible lb ha fixed sub thick j
  obtain ⟨G,g⟩ := pre7
  have alt : (F++V)++(a.rotate j++G) = F++K := by rw [←g];simp only [List.append_assoc]
  have keep : (F++V).length ≤ L.length := by
    by_contra! bad
    have s : a.rotate j++G <:+ F++K := ⟨_,alt⟩
    have o : D₁ <:+ F++K := ⟨L,cut.symm⟩
    have cmp := congrArg List.length (alt.trans cut)
    simp only [List.length_append] at cmp bad ⊢
    have sub := List.suffix_of_suffix_length_le s o (by rw [List.length_append];omega)
    exact tri.1.2 c hc.prim (fun i _ hi => hc.fresh i hi)
      (lit.trans (List.infix_append_left.trans sub.isInfix))
  have px : F++V <+: F++K := ⟨_,alt⟩
  have r := dense_front lb mix odd sel pos ha fixed sub thick mem
    (px.trans (List.prefix_append _ _)) (Y:=T.can k ((F++K++I)++(invRev I++J))) (by
      rw [word]
      exact (List.prefix_of_prefix_length_le px (show L <+: F++K from ⟨_,cut.symm⟩) keep).trans
        ((List.prefix_append _ _).trans (List.prefix_append _ _)))
    (Sec72.fracPower_infix fr (show V <:+: K by rw [←g];exact List.infix_append_left.trans List.infix_append_left))
    (by unfold V;rw [length_flatten_replicate,List.length_rotate]) band
  have ee (W : Wd m) : Decided.rule227 lb T W = Decided.rule227 lb T (T.can k W) := old.can_ext _
  rw [ee]
  obtain ⟨A,u,v,w⟩ := r
  have left : F++K.take 1 <+: F++K++I := by
    have x : F++K.take 1 <+: F++K := ⟨K.drop 1,by rw [List.append_assoc,List.take_append_drop]⟩
    exact x.trans (List.prefix_append _ _)
  exact (List.prefix_of_prefix_length_le left v (by rw [List.length_append,List.length_take];omega)).trans u

#print axioms dense_front
#print axioms dense_band
end Burnside253.Paths.Hub
