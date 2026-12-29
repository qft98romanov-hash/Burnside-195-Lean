-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ShiftFork
import Burnside253.ShiftPrice


/-! If the new reading exceeds its old prefix by more than 22 periods, it
passes right through D and W. In this case the inverse reading would force
two distinct periods on a common very long factor. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}


private theorem guard_reject (tr : Bridge213 T q Z R D W)
    (e : A = L++Z++R)
    (guard : OneGuard (nextRoots T hn) (L++D) W q)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length=q ∧ FracPower a W)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T hn).family.current x)
    {w : ℕ} (read : Reads (L++D++W++E) x i (i+w))
    (more : L.length-i+22*x.p<w) (low : i + 52*x.p ≤ L.length) (d : D.length ≤ 10*x.p)
    (v : W.length ≤ 11*x.p) (v' : 2*x.p < W.length)
    (a : i+w ≤ L.length+D.length+W.length+10*x.p)
    (reach : (L++D++W).length ≤ i+w) :
    x.p<q ∧ ¬RecoveredZero T A L i x.p (2*(w-(L.length-i)-21*x.p)) := by
  have pos := x.pos
  have high := reach
  simp only [List.length_append] at high
  have pe : x.p ≠ q := by
    intro bad
    let J := L.take i
    let U := (L++D++W++E).take w
    have jl : J.length=i := by unfold J;rw [List.length_take];omega
    have ul : U.length=w := by
      have := read.bound
      unfold U
      rw [List.length_take]
      omega
    have full : J <+: L++D++W++E :=
      (List.take_prefix i L).trans ⟨D++W++E,by simp only [List.append_assoc]⟩
    obtain ⟨b,hb,z,rfl⟩ := cx
    apply OneGuard.reject229 guard hb (show b.length=q from bad) (J:=J) (U:=U) (E:=E) _ full
      (by omega) _ _ word
    all_goals try rw [jl,ul]; exact read
    all_goals rw [List.length_append];omega
  have lt : x.p < q := by
    by_contra! bad
    obtain ⟨b',hb',per',frac⟩ := word
    obtain ⟨r,rd⟩ := (frac_iff hb'.prim (L++D) W E).mp frac
    let y := lineOf b' hb'.prim r
    have cy : (nextRoots T hn).family.current y := ⟨_,hb',r,rfl⟩
    have py : y.p = q := per'
    have ne : x ≠ y := by intro eq;rw [eq] at pe;omega
    have common : Match x y (L++D).length W.length := by
      rw [← Nat.add_sub_cancel_left (L++D).length W.length]
      exact read.common rd (by rw [List.length_append];omega) le_rfl
        (by rw [List.length_append] at reach;exact reach) le_rfl
    have sh := (Geometry.overlap cx cy ne common).2.1
    omega
  refine ⟨lt,?_⟩
  intro res
  let P := L.take i
  let X := L.drop i
  have pl : P.length = i := by unfold P;rw [List.length_take]; omega
  have l : L = P++X := (List.take_append_drop i L).symm
  have xl : X.length = L.length-i := List.length_drop
  obtain ⟨b,hb,z,rfl⟩ := cx
  have pow : FracPower b (X++D++W) := by
    refine (frac_iff hb.prim P _ E).mpr ⟨z,?_⟩
    rw [← List.append_assoc P,← List.append_assoc P,← l,← List.length_append,
      ← List.append_assoc P,← List.append_assoc P,← l,pl]
    exact read.restrict le_rfl (by simp only [List.length_append];omega) reach
  exact res.reject_zero tr e hn hb rfl lt l pl pow (by omega) (.inl (by omega)) (by omega)

private theorem telescope_credit {i j a b c d D E : ℕ} (bound : i+j ≤ a+b+c+d)
    (mid : 2*(min (i+j) (a+b)-max i a) ≤ D)
    (last : 2*(min (i+j) (a+b+c+d)-max i (a+b+c)) ≤ E) :
    2*j ≤ 2*(min (i+j) a-i) + D + 2*(min (i+j) (a+b+c)-max i (a+b)) + E := by
  have step (x y : ℕ) (h : x ≤ y) :
      2*(min (i+j) y-i) ≤ 2*(min (i+j) x-i)+2*(min (i+j) y-max i x) := by omega
  have a₁ := (step a (a+b) (by omega)).trans (Nat.add_le_add_left mid _)
  have a₂ := step (a+b) (a+b+c) (by omega)
  have a₃ := (step (a+b+c) (a+b+c+d) (by omega)).trans (Nat.add_le_add_left last _)
  rw [min_eq_left bound,Nat.add_sub_cancel_left] at a₃
  exact a₃.trans (Nat.add_le_add_right (a₂.trans (Nat.add_le_add_right a₁ _)) _)


set_option maxHeartbeats 800000 in
theorem guard_fit [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 195 ≤ n) (hx : A ∈ Decided.fixedWords T)
    (e : A = L++Z++R)
    (d : Fits (nextRoots T hn).set 20 D) (v : Fits (nextRoots T hn).set 22 W)
    (f : Fits (nextRoots T hn).set 20 E)
    (tr : Bridge213 T q Z R D W)
    (guard : OneGuard (nextRoots T hn) (L++D) W q)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length=q ∧ FracPower a W)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T hn).family.current x)
    {w : ℕ} (read : Reads (L++D++W++E) x i (i+w))
    (big : n*x.p<w+72*x.p) :
    i+52*x.p ≤ L.length ∧ L.length ≤ i+w ∧ w ≤ L.length-i+31*x.p ∧
    (L.length-i+22*x.p<w → x.p<q ∧ ¬RecoveredZero T A L i x.p (2*(w-(L.length-i)-21*x.p))) := by
  have l := (TailChart.fixed_strip38 mix (by omega) hx).2.infix
    (show L <:+: A by rw [e];exact ⟨[],Z++R,by simp [List.append_assoc]⟩)
  rw [← nextRoots_eq T (withRoots T) hn rfl] at l
  have bound := read.bound
  have mid := inside d cx (P:=L) (Q:=W++E)
    (by rw [← List.append_assoc (L++D)];exact read)
  have last := inside f cx (P:=L++D++W) (Q:=[]) (by rw [List.append_nil];exact read)
  have core := inside v cx read
  have early := inside l cx (P:=[]) (Q:=D++W++E)
    (by simp only [List.nil_append,List.append_assoc] at read ⊢;exact read)
  simp only [List.length_append,List.length_nil,Nat.zero_add,Nat.add_mul] at mid last core early bound
  have total := telescope_credit bound mid last

  rw [Nat.max_zero] at early
  have pos := x.pos
  have num := Nat.mul_le_mul_right x.p lb
  have past : i+52*x.p ≤ L.length := by omega
  have reach : L.length ≤ i+w := by omega
  have cap : w ≤ L.length-i+31*x.p := by omega
  refine ⟨past,reach,cap,?_⟩
  intro more
  have next' : L.length+D.length+W.length < i+w := by
    by_contra! no
    have z := telescope_credit (d:=0) (D:=20*x.p) (E:=0) no mid (by omega)
    omega
  rw [min_eq_right next'.le,max_eq_right (by omega),Nat.add_sub_cancel_left] at total core
  rw [min_eq_right (by omega),max_eq_right (by omega),Nat.add_sub_cancel_left] at mid
  rw [min_eq_left bound,max_eq_right (by omega)] at last
  exact guard_reject tr e guard word cx read more past (by omega) (by omega) (by omega) (by omega)
    (by simp only [List.length_append]; omega)
end Burnside253.Paths.WindowTurn

/-! Quantitative left arm estimate. Every extension of the arm enjoys the
bound, including an arbitrary continuation on the right. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E U V : Wd m} {I J : Span}

/-- A long reading is allowed if its eventual inverse reading is
correspondingly longer, independently of the right extension. -/
def CreditFit (T : TowerFull m n 10 0 (k : ℕ∞)) (U : Wd m) : Prop :=
  ∀ {hn : 1 ≤ n} {X : Wd m} {p : ℕ} {J : Span}, U <+: X → Bar (nextRoots T hn) X p J →
    let w := min J.stop U.length - J.start
    w+72*p ≤ n*p ∨ (Margin n p w ∧
      PriorSmall (nextRoots T hn) X p J.start ∧
      FirstCredit T (withRoots T) X p J.start (w+72*p-n*p+2))

theorem CreditFit.trim (h : CreditFit T U) (lb : 83 ≤ n) (sub : V <+: U) : CreditFit T V := by
  intro hn X p J pre bar
  let v := min J.stop V.length - J.start
  by_cases ordinary : v+72*p ≤ n*p
  · exact .inl ordinary
  right
  have same : SamePrefix X U V.length := by
    obtain ⟨Y,rfl⟩ := pre
    obtain ⟨M,rfl⟩ := sub
    intro t ht
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
  obtain ⟨len,x,cx,rfl,rx⟩ := bar
  have num := Nat.mul_le_mul_right x.p lb
  have long : J.start+11*x.p ≤ V.length := by unfold v at ordinary;omega
  have read : Reads U x J.start (J.start+v) :=
    (rx.toReads.restrict le_rfl (by omega) (by unfold v;omega)).copy same
      (by unfold v;omega) sub.length_le
  obtain ⟨stop,le,old⟩ := extend_right read (by
    intro t ht
    rw [←same t (by have := x.pos;omega)]
    exact rx.left t ht)
  let K : Span := ⟨J.start,stop-J.start⟩
  have oldBar : Bar (nextRoots T hn) U x.p K := by
    refine Bar.of_long (by change 11*x.p ≤ stop-J.start;omega) cx rfl ?_
    change Run U x J.start (J.start+(stop-J.start))
    rwa [Nat.add_sub_of_le (by omega)]
  have bound : v ≤ min K.stop U.length - K.start := by
    have := old.bound
    change _ ≤ min (J.start+(stop-J.start)) U.length-J.start
    omega
  rcases h (List.prefix_refl _) oldBar with fit|⟨fit,small,cost⟩
  · omega
  have newBar : Bar (nextRoots T hn) X x.p J := ⟨len,x,cx,rfl,rx⟩
  refine ⟨?_,small.transfer oldBar newBar rfl long sub pre,?_⟩
  · intro k hk
    have := fit k hk
    exact le_trans (Nat.add_le_add_right bound _) this
  apply FirstCredit.change (cost.mono (by omega))
  obtain ⟨Y,hY⟩ := pre
  obtain ⟨M,hM⟩ := sub
  change X.take (J.start+11*x.p) = U.take (J.start+11*x.p)
  rw [←hY,←hM,List.take_append_of_le_length long,List.take_append_of_le_length long]

theorem CreditFit.of_fits (lb : 144 ≤ n)
    (fit : Fits (nextRoots T hn).set (n+(n-144)) U) : CreditFit T U := by
  intro h X p J pre bar
  left
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  by_cases short : U.length < J.start
  · have := Nat.mul_le_mul_right x.p lb;omega
  obtain ⟨R,rfl⟩ := pre
  have bound := inside fit cx (P:=[]) (Q:=R) (by rw [List.nil_append];exact run.toReads)
  simp only [List.length_nil,Nat.zero_add,Nat.max_zero,Nat.add_mul,Nat.sub_mul] at bound
  have := Nat.mul_le_mul_right x.p lb
  omega

theorem deep_joint
    (d : Fits (nextRoots T hn).set 20 D) (v : Fits (nextRoots T hn).set 22 W)
    (f : Fits (nextRoots T hn).set 20 E)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length=q ∧ FracPower a W)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T hn).family.current x)
    {w : ℕ} (read : Reads (L++D++W++E) x I.start (I.start+w))
    (past : I.start+52*x.p ≤ L.length)
    (old : Bar (nextRoots T hn) A x.p I) (run : Run A x I.start I.stop)
    (more : L.length-I.start+22*x.p<w) (lt : x.p<q)
    (j : ℕ) (gj : j*x.p+11*x.p ≤ w)
    {u : ℕ} {J : Span} (bar : Bar (nextRoots T hn) A u J)
    (early : J.start<I.start) (sm : u≤x.p) :
    J.contact I ≤ L.length-I.start+21*x.p-j*x.p := by
  by_cases pos : I.start ≤ J.stop
  swap
  · rw [Span.contact,Nat.sub_eq_zero_of_le (by omega)];omega
  have bound := read.bound
  have mid := inside d cx (P:=L) (Q:=W++E)
    (by rw [← List.append_assoc (L++D)];exact read)
  have last := inside f cx (P:=L++D++W) (Q:=[]) (by rw [List.append_nil];exact read)
  have core := inside v cx read
  simp only [List.length_append] at mid last core bound
  have next' : L.length+D.length+W.length < I.start+w := by
    by_contra! no
    have z := telescope_credit (d:=0) (D:=20*x.p) (E:=0) no mid (by omega)
    omega
  rw [min_eq_right (by omega),max_eq_right (by omega),Nat.add_sub_cancel_left] at mid
  rw [min_eq_left bound,max_eq_right (by omega)] at last
  obtain ⟨b,hb,per,frac⟩ := word
  obtain ⟨r,rd⟩ := (frac_iff hb.prim (L++D) W E).mp frac
  let z := lineOf b hb.prim r
  have cz : (nextRoots T hn).family.current z := ⟨_,hb,r,rfl⟩
  have pz : z.p = q := per
  have ne : x ≠ z := by intro eq;rw [eq] at lt;omega
  have common : Match x z (L++D).length W.length := by
    rw [← Nat.add_sub_cancel_left (L++D).length W.length]
    exact read.common rd (by rw [List.length_append];omega) le_rfl
      (by rw [List.length_append];exact next'.le) le_rfl
  have fin := bar.order old early
  obtain ⟨_,y,cy,rfl,ry⟩ := bar
  have pre : Match x y I.start (J.contact I) :=
    run.common ry.toReads le_rfl early.le fin.le le_rfl
  have joint := mixed_contacts cx cy cz (ry.distinct run early fin pos).symm ne pre common
    sm (j:=j) (by rw [List.length_append];omega)
  rw [List.length_append] at joint
  omega

theorem old_charge [Splice6 T] [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 195 ≤ n) (hx : A ∈ Decided.fixedWords T)
    (e : A = L++Z++R) (fit : Fits (nextRoots T hn).set 20 Z)
    (bar : Bar (nextRoots T hn) A q I) (wide : 24*q ≤ I.width)
    (st : I.start = L.length + Z.length)
    (echo : Echo T A L (L.length+Z.length))
    (nearPay : NearPay T) {w : ℕ} (cover : L.length-J.start+28*p<w → ReadAt T A p J.start (L.length-J.start) w) (old : Bar (nextRoots T hn) A p J)
    (lo : J.start+52*p ≤ L.length) (hi : L.length ≤ J.stop)
    (cap : w ≤ L.length-J.start+31*p) (big : n*p<w+72*p)
    (guard : L.length-J.start+22*p<w → p<q ∧
      ¬RecoveredZero T A L J.start p (2*(w-(L.length-J.start)-21*p)) ∧
      ∀ j, j*p+11*p ≤ w → ∀ {u : ℕ} {K : Span}, Bar (nextRoots T hn) A u K →
        K.start < J.start → u ≤ p → K.contact J ≤ L.length-J.start+21*p-j*p) :
    Margin n p w ∧ PriorSmall (nextRoots T hn) A p J.start ∧
      FirstCredit T (withRoots T) A p J.start (w+72*p-n*p+2) := by
  have pos := old.pos
  have bound : 2*J.width ≤ (n+28)*p := by
    have f := (TailChart.fixed_strip38 mix (by omega) hx).2
    rw [← nextRoots_eq T (withRoots T) hn rfl] at f
    obtain ⟨_,x,cx,rfl,rx⟩ := old
    simpa only [Span.stop,Nat.add_sub_cancel_left] using Marks.reading_fit f cx rx.toReads
  obtain ⟨C,c⟩ := ChartOf.of_fixed hx
  have fixed := c.membership.mp hx
  obtain @⟨N,r,O,one,_,g,ix,h,_⟩ := c
  obtain ⟨j,hj,eqJ,hp⟩ := Pin.locate ix g.pin_start old (by unfold Span.stop at hi;omega)
  have cost := h.cutPrice mix (by omega) ix fixed e fit bar (by omega) st hj (by rw [←eqJ];omega)
    (by rw [←eqJ];exact hi)
    (by rw [←eqJ,←hp];have := Nat.mul_le_mul_right p lb;omega)
    (fun h eq => echo (by have z := (g.next (x:=zero) h rfl).side;rw [g.start] at z;exact z)
      (eq.symm.trans st))
  have side := (g.next hj (x:=zero) rfl).side
  rw [g.start] at side
  rw [←hp,←eqJ] at side cost
  refine credit_side mix lb side hi bound (by omega) cap (by omega) (by omega) cost nearPay cover ?_ (fun more => ⟨(guard more).1,(guard more).2.1⟩)
  intro more y gy
  have le := (guard more).1

  have hl : (O.s j).start < L.length := by rw [←eqJ];omega
  have hh : L.length ≤ (O.s j).stop := by rw [←eqJ];exact hi
  have b := h.quick_contact ix fixed e fit bar (by omega) (.inl (by omega)) st hj hl hh
    (by rw [←hp];exact le) (r:=L.length-J.start+21*p-y*p) (by
      intro j' hj' e' small
      rw [←eqJ]
      exact (guard more).2.2 y gy (g.pin_start.bar _ hj') (by rw [eqJ];exact (ix.strict hj' hj (by omega)).1)
        (by rw [hp];exact small))
  rw [←hp,←eqJ] at b
  omega

end Burnside253.Paths.WindowTurn
