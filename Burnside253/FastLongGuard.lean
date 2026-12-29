-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CreditRequest
import Burnside253.Locate51
import Burnside253.FastBridge
import Burnside253.FastSecure

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O}

theorem Records.full_prior (h : Records g A) (mix : PairMix T) (lb : 188 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (fixed : Incoming.ZeroTest A n) (hi : On N i) :
    (O.s i).width ≤ ((g.v (Function.update zero i true)).s i).width + 12*p i ∨
    PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [Incoming.zero_iff.mpr fixed] at use
  have lo := (v.pay_rectangle li (act false) (act true) best).2.1 true
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have width : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  rw [Incoming.zero_iff.mpr fixed] at lo
  simp only [zero] at lo
  have left := best.left
  have right := best.right
  cases a
  · have cheap := v.pay_cheap li (act true) (.inr right) false false
    have no := Incoming.pay_band A i true false false false
    have yes := Incoming.pay_band A i true false true false
    have per : (Incoming.paySite A i true).p = p i := h.period _ li
    simp only [per] at cheap
    simp only [site,↓reduceIte,Bool.not_false,Bool.not_true,h.period _ li] at no yes
    left;omega
  rw [Incoming.zero_iff.mpr fixed] at left
  obtain ⟨hj,le⟩ := h.allow_small li false left
  exact .inr (h.prior_of_allow ix h.force_valid mix lb hi hj le left)

end Burnside253.Paths.Track

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E K a b U V H M Y G C S : Wd m} {I J : Span}

def Support (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (P U : Wd m) : Prop :=
  (∃ A x, A ∈ Decided.fixedWords T ∧ P++x <+: A ∧ x <+: U ∧ 2*q ≤ x.length) ∨
  ∀ {hn : 1 ≤ n} {L Z b Y : Wd m}, P=L++Z → Fits (nextRoots T hn).set 20 Z →
    Selection.Root T k b → b.length < q → Y <:+ L → FracPower b Y →
    93*b.length ≤ Y.length → Locked T hn L b.length Y.length

def Anchor (T : TowerFull m n 10 0 (k : ℕ∞)) (a P U Q : Wd m) : Prop :=
  Support T a.length P U

def SupportsArc (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (P U Z D G : Wd m) : Prop :=
  ∀ {A x}, A ∈ Decided.fixedWords T → P++x <+: A → x <+: U → 2*q ≤ x.length →
    ∀ {H b}, H <+: G → Selection.Root T k b → FracPower b H → 7*b.length < H.length →
      b.length < q → ∃ R, A=P++R ∧ Bridge213 T q Z R D H

theorem supportsArc [Splice6 T] (lb : 195 ≤ n) (rt : Selection.Root T k a) (per : a.length = q)
    (word : P++U++Q ∈ T.Can k) (large : 10*a.length ≤ U.length)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (eq : U++invRev (C++G++E) = (List.replicate n a).flatten)
    (ex : L++D++G++S ∈ T.Can k) (len : 11*a.length ≤ G.length) :
    SupportsArc T q P U Z D G := by
  subst q
  intro A x fixed px xu big H b sub rb fb long small
  obtain ⟨R,eqA⟩ := px
  rw [List.append_assoc] at eqA
  have old := (TailChart.fixed_strip (by omega) fixed).1
  rw [←eqA] at old
  exact ⟨x++R,eqA.symm,arc209 lb rt old word large cl (List.prefix_append _ _)
    xu big eq ex len sub rb fb long small⟩

private theorem bar_small [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 195 ≤ n)
    (fixed : A ∈ Decided.fixedWords T) (old : Bar (nextRoots T hn) A p I) :
    2*I.width ≤ (n+28)*p := by
  have f := (TailChart.fixed_strip38 mix (by omega) fixed).2
  rw [← nextRoots_eq T (withRoots T) hn rfl] at f
  obtain ⟨_,x,cx,rfl,rx⟩ := old
  simpa only [Span.stop,Nat.add_sub_cancel_left] using Marks.reading_fit f cx rx.toReads

private theorem fixed_price [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 195 ≤ n)
    (fixed : A ∈ Decided.fixedWords T)
    (old : Bar (nextRoots T hn) A p I) (wide : I.start+52*p ≤ L.length)
    (last : L.length ≤ I.stop) {w : ℕ} (cap : w ≤ L.length-I.start+21*p)
    (high : n*p<w+72*p)
    (guard : L.length-I.start+17*p<w →
      ¬RecoveredZero T A L I.start p (2*(w-(L.length-I.start)-11*p))) :
    LongPay T hn A p I.start w := by
  have bound := bar_small mix lb fixed old
  obtain ⟨C,c⟩ := ChartOf.of_fixed fixed
  have fix := c.membership.mp fixed
  obtain @⟨N,r,O,one,_,g,ix,h,_⟩ := c
  obtain ⟨j,hj,eqJ,hp⟩ := Pin.locate ix g.pin_start old (by unfold Span.stop at last;omega)
  have loss := h.full_loss fix hj
  have prior := h.full_prior mix (by omega) ix fix hj
  have side := (g.next hj (x:=zero) rfl).side
  rw [g.start] at side
  rw [←hp,←eqJ] at side loss prior
  exact long_credit_side (e:=w+72*p-n*p) mix lb side last bound (by omega) cap (by omega)
    (by omega) (.inr ⟨loss,prior,guard⟩)

private theorem long_pay_change {w : ℕ} (a : L <+: A) (b : L <+: X)
    (old : Bar (nextRoots T hn) A p I) (current : Bar (nextRoots T hn) X p J)
    (eq : I.start=J.start) (wide : J.start+11*p ≤ L.length)
    (pay : LongPay T hn A p I.start w) : LongPay T hn X p J.start w := by
  obtain ⟨upper,small,cost⟩ := pay
  refine ⟨upper,small.transfer old current eq wide a b,?_⟩
  rw [eq] at cost
  apply FirstCredit.change cost
  obtain ⟨Y,hY⟩ := b
  obtain ⟨M,hM⟩ := a
  rw [←hY,←hM,List.take_append_of_le_length wide,List.take_append_of_le_length wide]

private theorem locked_start {d : ℕ} (a : L <+: A) (b : L <+: X)
    (old : Bar (nextRoots T hn) A p I) (current : Bar (nextRoots T hn) X p J)
    (size : J.start+d=L.length) (short : I.start+d≤L.length)
    (last : L.length ≤ I.stop) (large : 52*p ≤ d) : I.start = J.start := by
  have pos := current.pos
  have same : SamePrefix A X L.length := by
    obtain ⟨Y,rfl⟩ := a
    obtain ⟨M,rfl⟩ := b
    intro t ht
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
  obtain ⟨_,x,_,px,rx⟩ := old
  obtain ⟨⟨len,_⟩,y,_,py,ry⟩ := current
  have reach := (rx.toReads.restrict le_rfl (by omega) last).copy same le_rfl b.length_le
  have eq := eq_of_one (reach.common ry.toReads (l:=J.start) (r:=J.start+p)
    (by omega) le_rfl (by omega) (by unfold Span.stop;omega)) (px.trans py.symm) (by omega)
  subst x
  have := (ry.contains reach (by unfold Span.stop;omega) (by omega)).1
  omega

theorem flank_paid [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 195 ≤ n)
    (anchor : Anchor T a P U Q) (eqP : P=L++Z) (fit : Fits (nextRoots T hn).set 20 Z)
    (arc : SupportsArc T a.length P U Z D G)
    (sub : L <+: X) (current : Bar (nextRoots T hn) X b.length J)
    (rt : Selection.Root T k b) (lt : b.length < a.length)
    (fy : FracPower b (Y++D++H)) (sy : Y <:+ L) (pg : H <+: G)
    (low : J.start+Y.length=L.length) (length : J.width=Y.length+D.length+H.length)
    (size : D.length ≤ 10*b.length) (tail : H.length ≤ 11*b.length)
    (big : n*b.length < J.width+72*b.length) :
    LongPay T hn X b.length J.start J.width := by
  have num := Nat.mul_le_mul_right b.length lb
  have pos := rt.prim.length_pos
  have first := Sec72.fracPower_infix fy (List.infix_append_left.trans List.infix_append_left)
  rcases anchor with ⟨A,x,ha,px,xu,bx⟩|pr
  · have pre : L <+: A := (show L <+: P from ⟨Z,eqP.symm⟩).trans ((List.prefix_append _ _).trans px)
    have same : SamePrefix X A L.length := by
      obtain ⟨Y,rfl⟩ := sub
      obtain ⟨M,rfl⟩ := pre
      intro t ht
      rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
    have newBar := current
    obtain ⟨_,t,ct,pt,rx⟩ := current
    have rd := (rx.toReads.restrict (a:=J.start) (b:=L.length) le_rfl (by omega)
      (by unfold Span.stop;omega)).copy same le_rfl pre.length_le
    obtain ⟨stop,le,old⟩ := extend_right rd (by
      intro t ht
      rw [← same t (by omega)]
      exact rx.left t ht)
    let I : Span := ⟨J.start,stop-J.start⟩
    have oldBar : Bar (nextRoots T hn) A b.length I := by
      refine Bar.of_long (by change 11*b.length ≤ stop-J.start;omega) ct pt ?_
      change Run A t J.start (J.start+(stop-J.start))
      rwa [Nat.add_sub_of_le (by omega)]
    apply long_pay_change pre sub oldBar newBar rfl (by omega)
    apply fixed_price (L:=L) mix lb ha oldBar (by change J.start+52*b.length ≤ _;omega)
      (by change _ ≤ J.start+(stop-J.start);omega)
      (by change J.width ≤ L.length-J.start+21*b.length;omega) big
    intro deep recovered
    change L.length-J.start+17*b.length<J.width at deep
    obtain ⟨R,e,tr⟩ := arc ha px xu bx pg rt
      (Sec72.fracPower_infix fy List.infix_append_right) (by omega) lt
    rw [eqP] at e
    obtain ⟨F,hF⟩ := sy
    have len := congrArg List.length hF
    rw [List.length_append] at len
    exact recovered.reject_zero tr e hn rt rfl lt hF.symm (by change F.length=J.start;omega)
      fy (by omega) (.inl (by change 22*b.length+2*(J.width-(L.length-J.start)-11*b.length) ≤ _;omega))
      (by omega)
  obtain ⟨A,I,K,V,pre,hA,old,side,short,last,price,prior⟩ :=
    pr eqP fit rt lt sy first (by omega)
  have start := locked_start pre sub old current low short last (by omega)
  apply long_pay_change pre sub old current start (by omega)
  have bound := bar_small mix lb hA old
  exact long_credit_side (e:=J.width+72*b.length-n*b.length) (s:=L.length-I.start)
    mix lb side last bound (by omega) (by omega) (by omega) (by omega) (.inl ⟨price,prior⟩)

end Burnside253.Paths.WindowTurn
