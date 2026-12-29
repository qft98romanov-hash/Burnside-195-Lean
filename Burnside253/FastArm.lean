-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastArmCore
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E U V : Wd m} {I J : Span}

set_option maxHeartbeats 800000 in
theorem left_credit [Splice6 T] (nearPay : NearPay T) [Burnside253.Paths.Hub.Stable T] (mix : Mix T) {d₁ d₂ : ℕ} (lb : 195 ≤ n) (hx : A ∈ Decided.fixedWords T)
    (e : A = L++Z++R) (fit : Fits (nextRoots T hn).set 20 Z)
    (bar : Bar (nextRoots T hn) A q I) (wide : 24*q ≤ I.width)
    (st : I.start = L.length + Z.length)
    (d : Fits (nextRoots T hn).set d₁ D) (w : Fits (nextRoots T hn).set 22 W)
    (f : Fits (nextRoots T hn).set d₂ E)
    (sum : d₁+d₂ = 40)
    (special : d₁=20 ∧ BridgeWithPrefix T q L Z R D W)
    (echo : Echo T A L (L.length+Z.length))
    (guard : OneGuard (nextRoots T hn) (L++D) W q)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length = q ∧ FracPower a W) :
    CreditFit T (L++D++W++E) := by
  obtain ⟨rfl,tr⟩ := special
  have : d₂=20 := by omega
  subst d₂
  intro one X p J pre current
  let V := L++D++W++E
  let v := min J.stop V.length - J.start
  change v+72*p ≤ n*p ∨ _
  by_cases ordinary : v+72*p≤n*p
  · exact .inl ordinary
  right
  have pos := current.pos
  have num := Nat.mul_le_mul_right p lb
  have a : L <+: A := ⟨Z++R,by rw [e,List.append_assoc]⟩
  have b : L <+: X := (show L <+: V from ⟨D++W++E,by simp [V,List.append_assoc]⟩).trans pre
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
  obtain ⟨past,reach,cap,deep⟩ := guard_fit mix lb hx e d w f tr.simple guard word cx read (by omega)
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
  have cover : L.length-J.start+28*x.p<v → ReadAt T A x.p J.start (L.length-J.start) v := by
    intro gt F H R' a₀ S t whole atF pa covered
    have lim := read.bound
    have mid := inside d cx (P:=L) (Q:=W++E) (by rw [← List.append_assoc (L++D)];exact read)
    have endp := inside f cx (P:=L++D++W) (Q:=[]) (by rw [List.append_nil];exact read)
    have core := inside w cx read
    unfold V at lim
    simp only [List.length_append] at mid endp core lim
    have posX := x.pos
    have pass : L.length+D.length+W.length < J.start+v := by omega
    have ld : D.length ≤ 10*x.p := by omega
    have vw : 113*x.p < L.length-J.start+D.length+W.length := by omega
    let U := L.drop J.start
    let P := L.take J.start
    have split : P++U = L := List.take_append_drop .. 
    have ul : U.length = L.length-J.start := List.length_drop
    have pl : P.length = J.start := by unfold P;rw [List.length_take];omega
    have eqP : F=P := by
      have v₁ : F <+: A := ⟨H++R',by rw [←List.append_assoc,whole]⟩
      have v₂ : P <+: A := (show P <+: L from ⟨U,split⟩).trans a
      rw [List.prefix_iff_eq_take.mp v₁,List.prefix_iff_eq_take.mp v₂,atF,pl]
    have hH : L.length ≤ (F++H).length := by
      rw [List.length_append,atF]
      exact (by omega)
    obtain ⟨tail,hh⟩ := List.prefix_of_prefix_length_le a (show F++H <+: A from ⟨_,whole⟩) hH
    have hsplit : H=U++tail := by
      rw [eqP,←split,List.append_assoc] at hh
      exact (List.append_cancel_left hh).symm
    obtain ⟨b,hb,z,rfl⟩ := cx
    have frx : FracPower b (U++D++W) := by
      refine (frac_iff hb.prim P _ E).mpr ⟨z,?_⟩
      rw [←List.append_assoc P,←List.append_assoc P,split,←List.length_append,
        ←List.append_assoc P,←List.append_assoc P,split,pl]
      exact read.restrict le_rfl (by simp only [List.length_append]; omega)
        (by simp only [List.length_append];omega)
    have base : []++U++(tail++S)=(List.replicate n a₀).flatten := by
      rw [List.nil_append,←List.append_assoc,←hsplit,t.eq]
    obtain ⟨N,_,sub,_⟩ := align_for_deep one t.root hb base (by omega) pa
      (show FracPower b ([]++U++(D++W)) by rwa [List.nil_append,←List.append_assoc])
    have pre := List.prefix_of_prefix_length_le sub (List.prefix_append (tail++S) _)
      (by have sz := congrArg List.length base
          simp only [List.nil_append,List.length_append,length_flatten_replicate] at sz ⊢
          rw [pa] at sz
          have room := t.room
          rw [pa] at room
          change D.length ≤ 10*b.length at ld
          change L.length-J.start+28*b.length<v at gt
          change 0<b.length at posX
          have ww : W.length ≤ 11*b.length := by omega
          omega)
    obtain ⟨bb,hbb,per,fr,recov⟩ := tr.recover (by rw [← e,←whole];exact t.can)
    have lt := (deep (by omega)).1
    refine ⟨U++D,W,bb,?_,?_,?_,hbb,by omega,fr,?_,?_⟩
    · rw [←base,List.nil_append,List.append_assoc]
      obtain ⟨Z,hz⟩ := pre
      exact ⟨Z,by rw [List.append_assoc,hz]⟩
    · rw [List.length_append];omega
    · rw [List.length_append];omega
    · rw [whole,e,←List.append_assoc F,eqP,split]
      exact recov
    · rw [List.length_append];omega
  obtain ⟨upper,small,cost⟩ := old_charge (J:=K) mix lb hx e fit bar wide st echo nearPay cover oldBar
    past (by change L.length ≤ J.start+(stop-J.start);omega) cap (by omega) (by
      intro more
      obtain ⟨lt,bad⟩ := deep more
      refine ⟨lt,bad,?_⟩
      have run : Run A x K.start K.stop := by
        change Run A x J.start (J.start+(stop-J.start))
        rwa [Nat.add_sub_of_le (by omega)]
      exact deep_joint (I:=K) d w f word cx read past oldBar run more lt)
  have newBar : Bar (nextRoots T hn) X x.p J := ⟨len,x,cx,rfl,rx⟩
  refine ⟨upper,small.transfer oldBar newBar rfl (by omega) a b,?_⟩
  apply FirstCredit.change cost
  obtain ⟨Y,hY⟩ := b
  obtain ⟨M,hM⟩ := a
  change X.take (J.start+11*x.p) = A.take (J.start+11*x.p)
  rw [←hY,←hM,List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
theorem credit_of_fits {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {U : Wd m}
    (lb : 144 ≤ n) (fit : Fits (roots (withRoots T) n) (n+(n-144)) U) : CreditFit T U := by
  rw [← nextRoots_eq T (withRoots T) (by omega) rfl] at fit
  exact CreditFit.of_fits lb fit
end Burnside253.Paths.WindowTurn
