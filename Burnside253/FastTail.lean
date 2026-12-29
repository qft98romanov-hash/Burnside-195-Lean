-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastHalf
import Burnside253.FastArm

import Burnside253.FastFront
import Burnside253.FastTailCuts
import Burnside253.Thin251Split
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

class ForkActive (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  get : NearPay T

theorem retain27 {F : Roots (Fin m × Bool)} (bar : Bar F X q I) (st : I.start = P.length)
    (pre : P++Z <+: X) (keep : P++Z <+: A) (wide : 24*q ≤ Z.length)
    (last : P.length+Z.length ≤ I.stop) :
    ∃ J, Bar F A q J ∧ 24*q ≤ J.width ∧ J.start = P.length := by
  have same : SamePrefix X A (P++Z).length := by
    obtain ⟨D,e⟩ := pre
    obtain ⟨E,h⟩ := keep
    intro i hi
    rw [← e,← h,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have can := keep.length_le
  obtain ⟨_,x,cx,px,r⟩ := bar
  rw [st] at r
  have rd := (r.restrict (a:=P.length) (b:=P.length+Z.length) le_rfl (by omega)
    last).copy same (by simp) can
  obtain ⟨e,le,z⟩ := extend_right rd (by
    intro t a
    rw [←same t (by rw [List.length_append];omega)]
    exact r.left t a)
  refine ⟨⟨P.length,e-P.length⟩,Bar.of_long ?_ cx px ?_,?_,rfl⟩
  · change 11*q ≤ e-P.length;omega
  · change Run A x P.length (P.length + (e-P.length))
    rw [Nat.add_sub_of_le (by omega)]
    exact z
  · change 24*q ≤ e-P.length;omega

def Ahead209 (T : TowerFull m n 10 0 (k : ℕ∞)) (A P U a : Wd m) : Prop :=
  ∃ X x, X ∈ Decided.fixedWords T ∧ A <+: X ∧ P++x <+: X ∧ x <+: U ∧ 24*a.length ≤ x.length

theorem front_short209 (fe : Fits (roots (withRoots T) n) 20 E) : Front209 T A L E := by
  intro P D _ eq le
  have size := congrArg List.length eq
  rw [List.length_append,List.length_append] at size
  have sub : D <:+ E := List.suffix_of_suffix_length_le
    (show D <:+ L++E from ⟨P,eq⟩) (List.suffix_append _ _) (by omega)
  exact .inl (fe.infix sub.isInfix)

theorem tail_prefix209 [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] {L₀ d₁ d₂ d₃ v₀ Y₀ : Wd m} (mix : Mix T) (lb : 195 ≤ n)
    (ahead : Ahead209 T L₀ P U a) (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (base : (setData T (withRoots T)).TurnP1 k a P L d₁ d₂ d₃ v₀ Y₀)
    (left : Fits (roots (withRoots T) n) (n+27) P)
    (sub : H <+: d₃) (fh : Fits (roots (withRoots T) n) 20 H)
    (fe : Fits (roots (withRoots T) n) 20 E) :
    Front209 T L₀ L (H++E) ∧ CreditFit T (L++(H++E)) := by
  have fit : Fits (roots (withRoots T) n) 40 (H++E) := fh.append fe
  have hn : 1 ≤ n := by omega
  obtain ⟨A,x,ha,same,xa,xu,bx⟩ := ahead
  obtain ⟨z,cz,pz,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) hn rfl) occ
    ((at_root (D:=withRoots T) rfl hn).mpr rt) (show FracPower a U from ⟨i,pre.isInfix⟩)
  have bar : Bar (nextRoots T hn) (P++U++Q) a.length ⟨P.length,U.length⟩ :=
    Bar.of_long (by change 11*a.length ≤ U.length;have := xu.length_le;omega) cz pz run
  have front : P++x <+: P++U++Q := by
    obtain ⟨R,rfl⟩ := xu
    exact ⟨R++Q,by simp [List.append_assoc]⟩
  obtain ⟨I,held,wide,st⟩ := retain27 bar rfl front xa bx
    (by exact Nat.add_le_add_left xu.length_le _)
  obtain ⟨Y,hY⟩ := xa
  have ax := S44b.prefix_pow_comparable (S41.pow_prefix_pow a hn)
    (xu.trans pre) (by rw [S41.pow_one];omega)
  rw [S41.pow_one] at ax
  have old := base.hZ
  rw [setData_Can_of_le T (withRoots T) le_rfl] at old
  have echo' : Echo T A (L++H) I.start := by
    intro q F J J' side start
    obtain ⟨t,ht⟩ := sub
    have pref : L++H <+: L++d₃++[] := by
      rw [List.append_nil,←ht,←List.append_assoc];exact List.prefix_append _ _
    exact pref.trans (echo_full_power lb ha hY.symm base.hL rt ax
      ((setData T (withRoots T)).toTower.triAt_cls (i:=k) base.tri)
      (by rw [S41.invRev_pow,←base.hv₀]) old base.hD₂.le held st List.nil_prefix (by simp) side (start.trans st))
  have f := side_fit hn rfl (D:=withRoots T) ⟨_,_,_,base.tri,.inl rfl⟩
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit left f
  rw [base.hL,List.length_append] at st
  rw [base.hL,List.append_assoc] at hY
  refine ⟨front209 mix lb ha hY.symm f held wide st same (fh.mono (by omega)) fe
    (fun d s => echo' d s),?_⟩
  have echo : Echo T A L (L.length+d₁.length) := by
    intro q F J J' side start
    exact (List.prefix_append _ _).trans (echo' side (start.trans st.symm))
  have oldL := left.infix (show L <+: P from ⟨_,base.hL.symm⟩).isInfix
  intro one X p J pre current
  let V := L++(H++E)
  let v := min J.stop V.length - J.start
  change v+72*p ≤ n*p ∨ _
  by_cases ordinary : v+72*p≤n*p
  · exact .inl ordinary
  right
  have pos := current.pos
  have num := Nat.mul_le_mul_right p lb
  have a : L <+: A := ⟨d₁++(x++Y),by rw [←hY,List.append_assoc]⟩
  have b : L <+: X := (show L <+: V from (List.prefix_append _ _)).trans pre
  have same : SamePrefix X A L.length := by
    obtain ⟨Y,rfl⟩ := b
    obtain ⟨M,rfl⟩ := a
    intro t ht
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
  have sameV : SamePrefix X V V.length := by
    obtain ⟨Y,h⟩ := pre
    change V++Y=X at h
    intro t ht
    rw [←h,List.getElem?_append_left ht]
  obtain ⟨len,x,cx,rfl,rx⟩ := current
  have read : Reads V x J.start (J.start+v) :=
    (rx.toReads.restrict le_rfl (by omega) (by unfold v;omega)).copy sameV
      (by unfold v;omega) le_rfl
  have bound := read.bound
  have last := inside fit cx (P:=L) (Q:=[]) (by rw [List.append_nil];exact read)
  have first := inside oldL cx (P:=[]) (Q:=H++E) (by rw [List.nil_append];exact read)
  simp only [V,List.length_append,List.length_nil,Nat.zero_add,Nat.add_mul] at first last bound
  have past : J.start+52*x.p ≤ L.length := by omega
  have reach : L.length ≤ J.start+v := by omega
  have cap : v ≤ L.length-J.start+20*x.p := by omega
  have rd := (rx.toReads.restrict (a:=J.start) (b:=L.length) le_rfl (by omega)
    (by unfold v at reach;omega)).copy same le_rfl a.length_le
  obtain ⟨stop,le,old⟩ := extend_right rd (by
    intro t ht
    rw [← same t (by omega)]
    exact rx.left t ht)
  let K : Span := ⟨J.start,stop-J.start⟩
  have oldBar : Bar (nextRoots T hn) A x.p K := by
    refine Bar.of_long (by change 11*x.p ≤ stop-J.start;omega) cx rfl ?_
    change Run A x J.start (J.start+(stop-J.start))
    rwa [Nat.add_sub_of_le (by omega)]
  obtain ⟨upper,small,cost⟩ := old_charge (J:=K) (w:=v) mix lb ha hY.symm f held wide st echo
    ForkActive.get (by intro h; change L.length-J.start+28*x.p<v at h;omega) oldBar
    past (by change L.length ≤ J.start+(stop-J.start);omega) (by change v ≤ L.length-J.start+31*x.p;omega) (by omega) (by change L.length-J.start+22*x.p<v → _;intro;omega)
  have newBar : Bar (nextRoots T hn) X x.p J := ⟨len,x,cx,rfl,rx⟩
  refine ⟨upper,small.transfer oldBar newBar rfl (by omega) a b,?_⟩
  apply FirstCredit.change cost
  obtain ⟨Y,hY⟩ := b
  obtain ⟨M,hM⟩ := a
  change X.take (J.start+11*x.p) = A.take (J.start+11*x.p)
  rw [←hY,←hM,List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]

theorem renew_tail209 {L₀ R₀ y : Wd m} (lb : 195 ≤ n)
    (pl0 : P <+: L₀) (lt0 : P.length < L₀.length)
    (ys : y++Q <:+ R₀) (yu : y <:+ U) (big : 24*a.length ≤ y.length)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (small : U.length ≤ n*a.length + 11*a.length)
    (res : T.can k (P++V++Q) = L++G++Y) (tail : TurnTail n 10 a U Q Y)
    (pl : L <+: P) 
    (fit : ∃ D E, G=D++E ∧ Fits (roots (withRoots T) n) 20 D ∧ Fits (roots (withRoots T) n) 20 E)
    (left : Fits (roots (withRoots T) n) (n+27) P)
    (protect : Front209 T L₀ L G)
    (full : CreditFit T (L++G)) :
    Half211 T L₀ R₀ (T.can k (P++V++Q)) := by
  have hn : 1 ≤ n := by omega
  have qr := (List.suffix_append y Q).trans ys
  obtain ⟨D,E,rfl,fd,fe⟩ := fit
  have fg := fd.append fe
  have simple (Z : Wd m) (out : T.can k (P++V++Q)=L++(D++E)++Z)
      (suf : Z <:+ R₀) (lt : Z.length < R₀.length) :
      Half211 T L₀ R₀ (T.can k (P++V++Q)) := by
    refine ⟨L,D++E,Z,out,pl.trans pl0,pl.length_le.trans_lt lt0,suf,lt,?_,protect,
      fg.mono (by decide),full⟩
    intro a' P' U' Q' rt' dense eq fu occ' long
    rw [← List.append_assoc L D] at eq
    rw [←nextRoots_eq T (withRoots T) hn rfl] at fd fe
    exact sparse_pair hn rt' dense eq fu occ' long fd fe
  have pos := rt.prim.length_pos
  have cap := ys.length_le
  rw [List.length_append] at cap
  have tail_short (W : Wd m) (sw : W <:+ U) (sm : W.length ≤ 11*a.length) :
      W++Q <:+ R₀ ∧ (W++Q).length < R₀.length := by
    obtain ⟨Z,hZ⟩ := List.suffix_of_suffix_length_le sw yu (by omega)
    have sc : W++Q <:+ y++Q := ⟨Z,by rw [← List.append_assoc,hZ]⟩
    exact ⟨sc.trans ys,by rw [List.length_append];omega⟩
  rcases tail_split249 hn rfl rt can occ pre large hv res tail with (s|⟨W,e,sw,f⟩)|⟨W,e,h⟩
  · exact simple Y res (s.trans qr) (by have := s.length_le;omega)
  · rw [← nextRoots_eq T (withRoots T) hn rfl] at f
    have fw : FracPower a W := ⟨i,sw.isInfix.trans pre.isInfix⟩
    have sm : W.length ≤ 11*a.length := by
      have := f a rt W (List.infix_refl _) fw
      omega
    obtain ⟨sc,lt⟩ := tail_short W sw sm
    rw [e] at res
    exact simple _ res sc lt
  · have sw : W <:+ U := ⟨_,e.symm⟩
    have sm : W.length ≤ 11*a.length := by
      rw [e,List.length_append,length_flatten_replicate] at small
      omega
    obtain ⟨sc,lt⟩ := tail_short W sw sm
    refine ⟨P,[],W++Q,?_,pl0,lt0,sc,lt,?_,front_short209 (fd.infix List.nil_prefix.isInfix),(fg.infix List.nil_prefix.isInfix).mono (by decide),?_⟩
    · simpa only [List.append_nil,List.append_assoc] using res.trans h
    · intro a' P' U' Q' rt' dense eq fu occ' long
      rw [List.length_nil]
      omega
    · rw [List.append_nil]
      exact credit_of_fits (by omega) (left.mono (by omega))

end Burnside253.Paths.WindowTurn
