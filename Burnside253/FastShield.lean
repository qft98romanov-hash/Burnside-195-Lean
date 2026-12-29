-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CreditRequest
import Burnside253.Locate51
import Burnside253.FastBind

/-! A retained prefix protects shorter readings even when the next
periodic turn starts fewer than six periods before the seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k t N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

private theorem later_guard {X Y : Wd m} {r : ℕ} {J J' : Span}
    (ed : Square.Side T (withRoots T) r X Y J J')
    (bar : Bar (nextRoots T hn) X q I) (ord : I.start < J.start)
    (wide : 24*q ≤ I.width) :
    SamePrefix X Y (I.start+3*q) ∧ I.start+3*q ≤ Y.length := by
  have next := (ed.bars rfl hn).1
  have space : I.start+13*q ≤ J.start := by
    have large := (bar.contact next ord).1
    unfold Span.contact Span.stop at large
    omega
  obtain ⟨U,V,W,a,S,X',G,Y',ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change rfl corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  rw [st] at space
  have bound : I.start+3*x.p ≤ l := by
    by_contra! lt
    have short := change.oldSide.bound cx
      (read.restrict (a:=I.start+3*x.p) (b:=I.start+13*x.p)
        (by omega) (by omega) (by unfold Span.stop;omega)) lt.le space
    omega
  exact ⟨fun t h => change.same t (h.trans_le bound),
    bound.trans (change.newCut.trans (change.newRead.order.trans change.newRead.bound))⟩

private theorem later_column (h : Records g A) (hi : On N i) (hj : On N (i+1))
    (before : (O.s i).start < L.length) (after : L.length ≤ (O.s i).stop)
    (same : SamePrefix O.w (g.v (Function.update zero (i+1) true)).w L.length)
    (fit : L.length ≤ (g.v (Function.update zero (i+1) true)).w.length) :
    ((L.length-(O.s i).start : ℕ) : ℤ) ≤ (entry A i).F false false true := by
  have li := h.isOn.mpr hi
  have tab := h.length_at li (Function.update zero (i+1) true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self,Function.update_of_ne
    (show i-1 ≠ i+1 by omega),Function.update_of_ne (show i ≠ i+1 by omega)] at tab
  change (entry A i).F false false true = _ at tab
  rw [tab]
  have step := g.next (x:=zero) hj rfl
  rw [g.start] at step
  have start := (step.left i hi (by omega)).same
  obtain ⟨_,x,_,px,prev⟩ := g.pin_start.bar _ hi
  obtain ⟨⟨big,_⟩,y,_,py,now⟩ := (g.valid (Function.update zero (i+1) true)).bar _ hi
  have read := (prev.toReads.restrict le_rfl before.le after).copy same le_rfl fit
  by_cases enough : L.length ≤ (O.s i).start + 10*p i
  · omega
  have eq := eq_of_one (read.common now.toReads (l:=(O.s i).start)
    (r:=(O.s i).start+p i) le_rfl start.ge (by omega) (by unfold Span.stop;omega))
    (px.trans py.symm) (by omega)
  subst y
  have := x.pos
  have := now.contains read (by unfold Span.stop;omega) (by omega)
  unfold Span.stop at this
  omega

private theorem later_bound (mix : PairMix T) (lb : 188 ≤ n) (ix : Index (nextRoots T hn) N p O) (h : Records g A) (fixed : Incoming.ZeroTest A n)
    (hi : On N i)
    (before : (O.s i).start < L.length) (after : L.length ≤ (O.s i).stop)
    (floor : 92*p i ≤ L.length-(O.s i).start)
    (near : On N (i+1) → p (i+1) ≤ p i →
      SamePrefix O.w (g.v (Function.update zero (i+1) true)).w L.length ∧
      L.length ≤ (g.v (Function.update zero (i+1) true)).w.length) :
    let z := ((g.v (Function.update zero i true)).s i).width
    L.length-(O.s i).start ≤ z+12*p i ∧
    (L.length-(O.s i).start ≤ z ∨ PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start) := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  have pos : 0 < (entry A i).p := (v.table _ li true).pos
  obtain ⟨a,b,best⟩ := v.best li
  have old : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  have col : ((L.length-(O.s i).start : ℕ) : ℤ) ≤ (entry A i).F false false b := by
    cases b
    · unfold Span.stop at after;omega
    have right := best.right
    rw [Incoming.zero_iff.mpr fixed] at right
    obtain ⟨on,le⟩ := h.allow_small li true right
    obtain ⟨same,fit⟩ := near on le
    exact later_column h hi on before after same fit
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have price := h.column_price fixed hi best col (by unfold Span.stop at after;omega)
  refine ⟨by omega,?_⟩
  cases a
  · have := price.2 rfl
    left;omega
  have left := best.left
  rw [Incoming.zero_iff.mpr fixed] at left
  obtain ⟨hj,le⟩ := h.allow_small li false left
  exact .inr (h.prior_of_allow ix h.force_valid mix lb hi hj le left)

variable {P X U W a b H C D Y : Wd m}

private theorem outside_bar {r : ℕ} {J K : Span}
    (old : Bar (nextRoots T hn) X (p i) J)
    (next : Bar (nextRoots T hn) X r K)
    (bar : Bar (nextRoots T hn) X q I)
    (less : J.start < K.start) (early : K.start < I.start)
    (size : Square.Rich (nextRoots T hn) X r K)
    (strong : Marked (nextRoots T hn) X r K 50 ∨ J.contact K < 2*r)
    (eqL : X=P++Z++a++W) (eqR : X=U++D++C)
    (fz : Fits (nextRoots T hn).set 20 Z) (fd : Fits (nextRoots T hn).set 20 D)
    (rt : Selection.Root T k b) (fa : FracPower b a) (pr : r < b.length)
    (endp : P.length ≤ J.stop) (st : I.start=U.length+D.length)
    (bound : U.length ≤ (P++Z++a).length) : False := by
  obtain ⟨y,cy,py,rd,u,lo,hi,clean,extra⟩ : ∃ y,
      (nextRoots T hn).family.current y ∧ y.p=r ∧ Run X y K.start K.stop ∧
      ∃ u, K.start ≤ u ∧ u+47*y.p ≤ K.stop ∧ y.clean u ∧
      (u+50*y.p ≤ K.stop ∨ J.contact K < 2*r) := by
    rcases strong with tag|low
    · obtain ⟨y,cy,py,rd,u,lo,hi,clean⟩ := tag
      exact ⟨y,cy,py,rd,u,lo,by omega,clean,.inl (by omega)⟩
    obtain ⟨y,cy,py,rd,u,lo,hi,clean⟩ := size
    exact ⟨y,cy,py,rd,u,lo,by omega,clean,.inr low⟩
  have guard : Marks.Good (nextRoots T hn).family X ⟨y,K.start,K.stop⟩ :=
    ⟨cy,rd,u,lo,hi,clean⟩
  have ls := old.order next less
  have rs := next.order bar early
  obtain ⟨_,v,cv,_,rv⟩ := old
  obtain ⟨_,w,cw,_,rw⟩ := bar
  have le := guard.before cv rv less ls lo clean
  have ge := guard.after cw rw early rs hi clean
  dsimp only at le ge
  have left := inside fz cy (P:=P) (Q:=a++W) (by
    rw [←List.append_assoc _ a W,←eqL];exact rd.toReads)
  have right := inside fd cy (P:=U) (Q:=C) (by rw [←eqR];exact rd.toReads)
  obtain ⟨t,h⟩ := (frac_iff rt.prim (P++Z) a W).mp fa
  rw [←eqL] at h
  let z := lineOf b rt.prim t
  have cz : (nextRoots T hn).family.current z := ⟨_,rt,t,rfl⟩
  have mt : Match y z (max K.start (P++Z).length)
      (min K.stop ((P++Z).length+a.length) - max K.start (P++Z).length) :=
    rd.common h (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  have pz : z.p=b.length := rfl
  have ne : y ≠ z := by intro e;rw [e] at py;omega
  -- The central ten periods start at the same clean phase as the marker.
  -- The two fitted pieces consume at most ten periods on either side.
  have := y.pos
  simp only [List.length_append] at mt bound
  rcases extra with full|low
  · have high : u+40*y.p < I.start := by
      by_contra! bad
      have h := rd.common rw.toReads (l:=I.start) (r:=K.stop) early.le le_rfl le_rfl rs.le
      exact h.no_clean_right cy cw (rd.distinct rw early rs (by omega))
        (by omega) (by omega) ((y.clean_mul u 50).mpr clean)
    have cut := (y.clean_mul u 20).mpr clean
    unfold Span.stop at mt left right endp hi le full
    apply mt.no_clean_left cy cz ne (r:=u+20*y.p) _ _ cut <;> omega
  have cut := (y.clean_mul u 17).mpr clean
  unfold Span.contact at low
  unfold Span.stop at mt left right endp hi le low
  apply mt.no_clean_left cy cz ne (r:=u+17*y.p) _ _ cut <;> omega

theorem protected_of_bar [Burnside253.Paths.Hub.Stable T] (_mix : Mix T) (_lb : 195 ≤ n) (hx : X ∈ Decided.fixedWords T)
    (e : X=U++D++C) (fd : Fits (nextRoots T hn).set 20 D)
    (bar : Bar (nextRoots T hn) X q I) (wide : 24*q ≤ I.width)
    (st : I.start = U.length+D.length)
    (pre : L <+: X) (low : U.length ≤ L.length) (up : L.length ≤ I.start+21*q)
    (echo : Echo T X L I.start) : Protected T L := by
  intro hn' a x Z P b Y rt fx eq fz hb small sy fy
  have pos := hb.prim.length_pos
  intro enough
  obtain ⟨W,hW⟩ := pre
  obtain ⟨F,hF⟩ := sy
  obtain ⟨t,rd⟩ := (frac_iff hb.prim F Y (Z++x++W)).mp fy
  have whole : X=P++Z++x++W := by rw [←eq,hW]
  have val : F++Y++(Z++x++W) = X := by rw [hF,whole];simp only [List.append_assoc]
  rw [val] at rd
  have cy : (nextRoots T hn).family.current (lineOf b hb.prim t) := ⟨_,hb,t,rfl⟩
  obtain ⟨u,⟨hit,per,start,stop⟩,_⟩ := Marks.extend cy rd
    (by change F.length+52*b.length ≤ _;omega)
  obtain ⟨N,p,O,A,g,ix,rfl,h,_,front,fix⟩ := front_fixed hn' hx
  obtain ⟨i,hi,sp,tp,hp⟩ := ix.locate51 hit (by rw [per];change u.start+51*b.length ≤ _;omega)
  rw [per] at hp
  change p i=b.length at hp
  have gen := g.pin_start.bar _ hi
  have len := congrArg List.length hF
  rw [List.length_append] at len
  have last : P.length ≤ (O.s i).stop := by omega
  have first : (O.s i).start < I.start := by
    by_contra! wrong
    have high := (List.prefix_append _ x).trans (show P++Z++x <+: O.w from ⟨W,whole.symm⟩)
    have le : P.length ≤ L.length := by rw [eq];simp
    rcases wrong.eq_or_lt with eq|lt
    · have := (bar.inject gen eq).2
      omega
    have := (bar.contact gen lt).2
    unfold Span.contact Span.stop at this
    omega
  have advance := gen.smaller_contact bar first
  unfold Span.contact at advance
  let V := P.take (P.length-b.length)
  have vlen : V.length = P.length-b.length := by simp [V]
  have bound := later_bound (L:=V) _mix (by omega) ix h fix hi (by omega) (by omega) (by omega)
  have side := (g.next (x:=zero) hi rfl).side
  rw [g.start] at side
  have sub : P <+: O.w := ⟨Z++x++W,by simp only [whole,List.append_assoc]⟩
  rw [←hp]
  refine ⟨_,_,_,_,sub,hx,gen,side,by omega,last,?_⟩
  suffices gap : On N (i+1) → p (i+1) ≤ p i →
      SamePrefix O.w (g.v (Function.update zero (i+1) true)).w V.length ∧
      V.length ≤ (g.v (Function.update zero (i+1) true)).w.length by
    obtain ⟨u,gap'⟩ := bound gap
    exact ⟨by omega,gap'.imp_left (fun l => by omega)⟩
  intro hj cheap
  rcases lt_trichotomy I.start (O.s (i+1)).start with lt|same|gt
  · have step := (g.next (x:=zero) hj rfl).side
    rw [g.start] at step
    obtain ⟨a,b⟩ := later_guard step bar lt wide
    exact ⟨fun t h => a _ (by omega),by omega⟩
  · have step := (g.next (x:=zero) hj rfl).side
    rw [g.start] at step
    obtain ⟨W',v⟩ := echo step same.symm
    have le : V.length ≤ L.length := by rw [eq];simp;omega
    refine ⟨?_,by rw [←v,List.length_append];omega⟩
    intro t ht
    rw [←hW,←v,List.getElem?_append_left (by omega : t<L.length),
      List.getElem?_append_left (by omega : t<L.length)]
  exfalso
  exact outside_bar gen (g.pin_start.bar _ hj) bar (ix.strict hi hj (by omega)).1 gt
    (ix.rich hj) (((front ((O.s (i+1)).stop+1)).light _ hj (Nat.lt_succ_self _)).imp_right
      (fun a => a _ _ gen (ix.rich hi) (ix.strict hi hj (by omega)).1)) whole e fz fd rt fx (by omega) last st (by rwa [←eq])

end Burnside253.Paths.Track
