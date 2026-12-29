-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CreditRequest
import Burnside253.Locate51
import Burnside253.FirstCreditBase
import Burnside253.SoftRawReturnFirst
import Burnside253.TrackInitial
import Burnside253.AnchorPosition
import Burnside253.Pin
import Burnside253.CornerBars
import Burnside253.FastEcho
import Burnside253.FastMixed
import Burnside253.FastRecover
import Burnside253.FastAlign
import Burnside253.NearFork

/-! A quantitative form of independent correction at the left end. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)

variable {m n k : ℕ}

variable {p i e : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B L U R a S X G Y : Wd m} {I J : Span}

/-- With the natural normalization, the local adjustment of the left end
is the length of one canonicalized product minus three known terms. -/
theorem first_size (r : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    {L' d₁ d₂ d₃ V e₁ e₂ e₃ R' P Q : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃ = X++P) (hq : e₃++R' = Q++Y)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    (T.can k (L++(invRev (List.replicate n a).flatten)++invRev L)).length + d₂.length =
      X.length + L.length + n*a.length + P.length := by
  have big := (r.margins sel cut hp hq hm).2.2.2.2.1
  rw [r.first_cut cut (by omega),hp]
  have size := congrArg List.length r.eq
  have sub := congrArg List.length cut.hv
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at size sub ⊢
  omega

theorem credit_of_first (r : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (corr : Corresponds T D L R S X G Y)
    (saving : X.length + L.length + n*a.length + e ≤
      (T.can k (L++(invRev (List.replicate n a).flatten)++invRev L)).length + 11*a.length) :
    FirstCredit T D (L++U++R) a.length L.length e := by
  intro C E K M side st pre
  have old : Square.Side T D a.length (L++U++R) (X++G++Y) ⟨L.length,U.length⟩ ⟨X.length,G.length⟩ :=
    ⟨_,_,_,_,_,_,_,_,r,corr,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have fixed : X.length = M.start := old.fixed_start side sel st.symm (by
    rw [st,pre])
  replace pre : C.take (L.length+10*a.length) = (L++U++R).take (L.length+10*a.length) := by
    have cut := congrArg (fun W => List.take (L.length+10*a.length) W) pre
    simpa only [List.take_take,Nat.min_eq_left
      (by omega : L.length+10*a.length ≤ L.length+11*a.length)] using cut
  obtain ⟨L',U',R',a',S',X',G',Y',r',w',pa',rfl,rfl,l',x',u',y'⟩ := side
  have ub := r.large
  have ub' := r'.large
  rw [List.append_assoc,List.append_assoc,List.take_length_add_append,
    ← st,l',List.take_length_add_append,List.take_append_of_le_length (by omega),
    List.take_append_of_le_length (by omega)] at pre
  obtain ⟨rfl,same⟩ := List.append_inj pre.symm (by omega)
  have hphase := Square.same_period_prefix r.pos r.eq r'.eq rfl pa'.symm ub same
  subst a'
  obtain ⟨hm,_,_,d₂,_,V,e₁,_,_,_,P,Q,cut,hp,hq,rfl⟩ := w'
  have first := first_size r' sel cut hp hq hm
  have b := (r'.margins sel cut hp hq hm).2.1
  have sum := congrArg List.length r'.eq
  have sub := congrArg List.length cut.hv
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at sum sub y'
  omega
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k t N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

private theorem credit_guard {X Y : Wd m} {r : ℕ} {J J' : Span}
    (ed : Square.Side T (withRoots T) r X Y J J')
    (bar : Bar (nextRoots T hn) X q I) (ord : I.start < J.start)
    (wide : 21*q ≤ I.width) :
    SamePrefix X Y I.start ∧ I.start ≤ Y.length := by
  have next := (ed.bars rfl hn).1
  have space : I.start+10*q ≤ J.start := by
    have large := (bar.contact next ord).1
    unfold Span.contact Span.stop at large
    omega
  obtain ⟨U,V,W,a,S,X',G,Y',ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change rfl corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  rw [st] at space
  have bound : I.start ≤ l := by
    by_contra! lt
    have short := change.oldSide.bound cx
      (read.restrict (a:=I.start) (b:=I.start+10*x.p)
        le_rfl (by omega) (by unfold Span.stop;omega)) lt.le space
    omega
  exact ⟨fun t h => change.same t (h.trans_le bound),
    bound.trans (change.newCut.trans (change.newRead.order.trans change.newRead.bound))⟩

private theorem credit_column (h : Records g A) (hi : On N i) (hj : On N (i+1))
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

theorem Records.cutPrice (h : Records g A) (mix : PairMix T) (lb : 188 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (fixed : Incoming.ZeroTest A n) (e : O.w = L++Z++R)
    (fit : Fits (nextRoots T hn).set 20 Z)
    (bar : Bar (nextRoots T hn) O.w q I) (wide : 21*q ≤ I.width)
    (st : I.start = L.length + Z.length)
    (hi : On N i) (before : (O.s i).start < L.length)
    (after : L.length ≤ (O.s i).stop)
    (floor : 92*p i ≤ L.length-(O.s i).start)
    (keep : On N (i+1) → I.start = (O.s (i+1)).start →
      L <+: (g.v (Function.update zero (i+1) true)).w) :

    let g' := ((g.v (Function.update zero i true)).s i).width
    let s := if p i < q then (O.s i).width else L.length-(O.s i).start
    s ≤ g'+12*p i ∧ (s ≤ g' ∨ PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start) := by
  let s := if p i < q then (O.s i).width else L.length-(O.s i).start
  have v := h.force_valid
  have li := h.isOn.mpr hi
  obtain ⟨a,b,best⟩ := v.best li
  have old : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  have col : (s : ℤ) ≤ (entry A i).F false false b := by
    cases b
    · rw [old]; unfold Span.stop at after; unfold s; split <;> omega
    have right := best.right
    rw [Incoming.zero_iff.mpr fixed] at right
    obtain ⟨hj,le⟩ := h.allow_small li true right
    change On N (i+1) at hj
    change p (i+1) ≤ p i at le
    have less := (ix.strict hi hj (by omega)).1
    rcases lt_trichotomy I.start (O.s (i+1)).start with lt|eq|gt
    · have step := g.next (x:=zero) hj rfl
      rw [g.start] at step
      unfold s
      split
      · next small =>
        have other := quick_full step.side (g.pin_start.bar _ hi) (by have := ix.width_lower hi; omega) bar
          (by omega) lt small le (by omega) (.inl (by omega))
        have eq := (other.inject ((g.valid (Function.update zero (i+1) true)).bar _ hi)
          (step.left i hi (by omega)).same).1
        have tab := h.length_at li (Function.update zero (i+1) true)
        simp only [Sweep.len,site,↓reduceIte,Function.update_self,Function.update_of_ne
          (show i-1 ≠ i+1 by omega),Function.update_of_ne (show i ≠ i+1 by omega)] at tab
        change (entry A i).F false false true = _ at tab
        rw [tab,eq]
      obtain ⟨same,bound⟩ := credit_guard step.side bar lt wide
      exact credit_column h hi hj before after (fun t l => same _ (by omega)) (by omega)
    · have same := (bar.inject (g.pin_start.bar _ hj) eq).2
      unfold s
      rw [ite_eq_right (by omega : ¬ p i < q)]
      have kept := keep hj eq
      refine credit_column h hi hj before after ?_ kept.length_le
      obtain ⟨U,u⟩ := kept
      intro t lt
      rw [e,List.append_assoc,←u,List.getElem?_append_left lt,List.getElem?_append_left lt]
    exfalso
    have first := g.pin_start.bar _ hi
    have cur := g.pin_start.bar _ hj
    have v₁ := (first.contact cur less).2
    have v₂ := (cur.contact bar gt).1
    obtain ⟨_,x,cx,px,run⟩ := cur
    rw [e] at run
    have c := inside fit cx run.toReads
    rw [px] at c
    have w := ix.width_lower hj
    unfold Span.contact Span.stop at v₁ v₂
    unfold Span.stop at c after
    omega
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have small : s ≤ (O.s i).width := by
    unfold Span.stop at after
    unfold s
    split <;> omega
  have front : 92*p i ≤ s := by
    unfold Span.stop at after
    unfold s
    split <;> omega
  have price := h.column_price fixed hi best col (by omega)
  change s ≤ _ ∧ (s ≤ _ ∨ _)
  refine ⟨by omega,?_⟩
  cases a
  · have := price.2 rfl
    left
    omega
  have left := best.left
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
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}


end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q B U Z J L : Wd m}

private theorem join_six [Splice6 T] (hn : 1 ≤ n) (rb : Selection.Root T k b)
    (f : FracPower b H) (sub : H <:+: X) (size : 6*b.length ≤ H.length)
    (left : L++X++R ∈ T.Can k) (right : P++X++Q ∈ T.Can k) : L++X++Q ∈ T.Can k := by
  obtain ⟨t,pre⟩ := S44.rot_pow_prefix rb.prim.length_pos f size
  obtain ⟨M,N,eq⟩ := pre.isInfix.trans sub
  have rt := rb.rotate hn le_rfl t
  obtain ⟨Z,old,inc⟩ := rt.long
  have ten_sub : ten (b.rotate t) <:+: Z :=
    (TowerFull.pow_prefix_le (a:=b.rotate t) (show 10 ≤ 10*n by omega)).isInfix.trans inc
  rw [←eq] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [joinAt,List.append_assoc] using Splice6.get (T:=T)
    (L:=L++M) (R:=N++R) (P:=P++M) (Q:=N++Q) rt.prim rt.red rt.fresh old ten_sub
    (by simpa only [joinAt,List.append_assoc] using left)
    (by simpa only [joinAt,List.append_assoc] using right)

def LongArm (T : TowerFull m n 10 0 (k : ℕ∞)) (A D W b : Wd m) : Prop :=
  ∃ K J U, D++W++invRev K ∈ T.Can k ∧ K++invRev W++(J++U)∈T.Can k ∧
    FracPower b (invRev J++W) ∧ 24*b.length ≤ J.length ∧
    T.can k ((D++W++invRev K)++(K++invRev W++(J++U)))=A

theorem LongArm.weaken (h : LongArm T X Y W b) : RecoverArm T X Y W b := by
  obtain ⟨K,J,U,c,d,f,t,e⟩ := h
  exact ⟨K,J,U,c,d,f,by omega,e⟩

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}


def Bridge213 (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (Z R D W : Wd m) : Prop :=
  ∃ C K X b H, oldClass T Z * oldClass T C = oldClass T D ∧
    K++invRev W++(invRev C++R) ∈ T.Can k ∧
    K++invRev W++(invRev D++H) ∈ T.Can k ∧ X <+: R ∧ 2*q ≤ X.length ∧
    Selection.Root T k b ∧ b.length=q ∧ FracPower b (invRev X++C++W)

def BridgeWithPrefix (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (L Z R D W : Wd m) : Prop :=
  ∃ C K X b, oldClass T Z * oldClass T C = oldClass T D ∧
    K++invRev W++(invRev C++R) ∈ T.Can k ∧
    K++invRev W++(invRev D++invRev L) ∈ T.Can k ∧ X <+: R ∧ 24*q ≤ X.length ∧
    Selection.Root T k b ∧ b.length=q ∧ FracPower b (invRev X++C++W)

theorem BridgeWithPrefix.simple (h : BridgeWithPrefix T q L Z R D W) :
    Bridge213 T q Z R D W := by
  obtain ⟨C,K,X,b,t,r,s,pre,len,root,eq,f⟩ := h
  exact ⟨C,K,X,b,invRev L,t,r,s,pre,by omega,root,eq,f⟩

theorem BridgeWithPrefix.recover (h : BridgeWithPrefix T q L Z R D W)
    (can : L++Z++R ∈ T.Can k) :
    ∃ b, Selection.Root T k b ∧ b.length=q ∧ FracPower b W ∧ LongArm T (L++Z++R) (L++D) W b := by
  obtain ⟨C,K,X,b,t,r,s,⟨U,x⟩,len,root,eq,f⟩ := h
  refine ⟨b,root,eq,Sec72.fracPower_infix f List.infix_append_right,K,invRev C++X,U,?_,?_,?_,?_,?_⟩
  · have hs := T.invRev_mem_can le_rfl s
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using hs
  · simpa only [List.append_assoc,x] using r
  · simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using f
  · rw [List.length_append,eq];omega
  · trans T.can k (L++Z++R)
    swap
    · exact T.ih6 k le_rfl _ can
    rw [← setData_can_of_le T (withRoots T) le_rfl]
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
    unfold oldClass at t
    rw [←x]
    simp only [Tower.cls_append,Tower.cls_invRev,←t]
    group

theorem bridge_left213 (hn : 1 ≤ n) (rt : Selection.Root T k a)
    (can : P++R ∈ T.Can k)
    (cl : oldClass T Z * oldClass T B = oldClass T D)
    (pre : X <+: R) (xu : X <+: U) (big : 24*a.length ≤ X.length)
    (eq : U++invRev (B++W++E) = (List.replicate n a).flatten)
    (ex : L++D++W++E++invRev U++Y ∈ T.Can k) :
    BridgeWithPrefix T a.length L Z R D W := by
  have long := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    (show X <+: (List.replicate n a).flatten from xu.trans ⟨_,eq⟩)
    (by rw [length_flatten_replicate];omega)
  obtain ⟨J,ej⟩ := long.trans pre
  have ext : P++(List.replicate n a).flatten++R ∈ T.Can k := by
    rw [← ej] at can ⊢
    rw [← List.append_assoc] at can ⊢
    rw [List.append_assoc P,← flatten_replicate_add]
    exact T.ih11 k le_rfl a P J P J rt.prim rt.red rt.fresh can can (n+10) (by omega)

  have u : FracPower a U := ⟨n,(show U <+: _ from ⟨_,eq⟩).isInfix⟩
  have old : P++U++(invRev E++invRev W++(invRev B++R)) ∈ T.Can k := by
    rw [← eq,FreeGroup.invRev_append,FreeGroup.invRev_append] at ext
    simpa only [List.append_assoc] using ext
  have other : invRev Y++U++(invRev E++invRev W++(invRev D++invRev L)) ∈ T.Can k := by
    have z := T.invRev_mem_can le_rfl ex
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using z
  have mixed := mix_ten hn rt u (by have := xu.length_le;omega) old other
  refine ⟨B,P++U++invRev E,X,invRev a,cl,?_,?_,pre,by omega,rt.inverse le_rfl,
    FreeGroup.invRev_length,?_⟩
  · simpa only [List.append_assoc] using old
  · simpa only [List.append_assoc] using mixed
  · obtain ⟨F,f⟩ := xu
    refine ⟨n+n,B++W++E++invRev F,E++invRev U,?_⟩
    rw [flatten_replicate_add,← S41.invRev_pow,← eq,← f]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]


end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

theorem double_read_zero (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (hb : Selection.Root T k b) (lt : a.length ≠ b.length)
    (fa : FracPower a W) (fb : FracPower b W) :
    W.length < 11*a.length ∧ W.length < 11*b.length ∧ W.length < a.length+b.length := by
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fa
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fb
  have cx : (nextRoots T hn).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T hn).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have ne : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    lt (congrArg Line.p e)
  have z := overlap cx cy ne (x.common y le_rfl le_rfl le_rfl le_rfl)
  have z₂ := overlap cy cx ne.symm (y.common x le_rfl le_rfl le_rfl le_rfl)
  rw [Nat.add_sub_cancel_left] at z z₂
  exact ⟨z.1,z₂.1,z.2.1⟩


end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q B U Z J L : Wd m}

/-- Moving the cut along the same periodic segment leaves a literal occurrence of the
second period. This uses canonical equality and the six-copy splice at the first period. -/
theorem LongArm.recut [Splice6 T] (h : LongArm T (F++H++R) (F++C) W b)
    (hn : 1 ≤ n) (rt : Selection.Root T k a)
    (sub : C++W <+: (List.replicate n a).flatten)
    (eq : H++B++U=C++W) (large : 6*a.length ≤ U.length)
    (size : U.length ≤ 12*b.length)
    (other : Z++invRev U++J ∈ T.Can k)
    (cls : oldClass T B * oldClass T J = oldClass T R) :
    FracPower b U ∧ RecoverArm T (F++H++R) (F++(H++B)) U b := by
  obtain ⟨K,J₀,X,first,second,pow,deep,pr⟩ := h
  have pre : H++B++U <+: (List.replicate n a).flatten := eq ▸ sub
  have fp : FracPower a U := ⟨n,List.infix_append_right.trans pre.isInfix⟩
  have move : F++(H++B)++U = F++C++W := by
    rw [List.append_assoc F,eq,←List.append_assoc]
  rw [←move] at first pr
  have rev : K++invRev U++invRev (F++(H++B)) ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using T.invRev_mem_can le_rfl first
  have seen := join_six hn (rt.inverse le_rfl) (fracPower_invRev fp)
    (List.infix_refl _) (by simpa only [FreeGroup.invRev_length]) rev other
  have cc : oldClass T ((F++(H++B)++U++invRev K)++(K++invRev W++(J₀++X))) =
      oldClass T (F++H++R) := by
    unfold oldClass
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mpr
    rw [setData_can_of_le T (withRoots T) le_rfl,pr]
    exact (T.ih6 k le_rfl _ (pr ▸ T.toTower.can_mem k le_rfl _)).symm
  have tied : oldClass T (K++invRev U++J) = oldClass T (K++invRev W++(J₀++X)) := by
    apply mul_left_cancel (a:=oldClass T (F++(H++B)++U++invRev K))
    unfold oldClass at *
    rw [← Tower.cls_append,← Tower.cls_append,cc]
    simp only [Tower.cls_append,Tower.cls_invRev,← cls]
    group
  have same : K++invRev U++J = K++invRev W++(J₀++X) := by
    have p := ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp tied
    rw [setData_can_of_le T (withRoots T) le_rfl,T.ih6 _ le_rfl _ seen,T.ih6 _ le_rfl _ second] at p
    exact p
  have cut : invRev U++J=invRev W++J₀++X := by
    simp only [List.append_assoc] at same ⊢
    exact List.append_cancel_left same
  obtain ⟨J₁,t⟩ := List.prefix_of_prefix_length_le
    (show invRev U <+: invRev W++J₀++X from ⟨J,cut⟩)
    (List.prefix_append (invRev W++J₀) X) (by simp only [List.length_append,FreeGroup.invRev_length];omega)
  have e : invRev J₁++U=invRev J₀++W := by
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using congrArg invRev t
  have freq : FracPower b (invRev J₁++U) := e.symm ▸ pow
  have big : 12*b.length ≤ J₁.length := by
    have s := congrArg List.length t
    simp only [FreeGroup.invRev_length,List.length_append] at s
    omega
  have keep : K++invRev U++(J₁++X)=K++invRev W++(J₀++X) := by
    rw [List.append_assoc K,←List.append_assoc (invRev U),t,List.append_assoc,List.append_assoc]
  exact ⟨Sec72.fracPower_infix freq List.infix_append_right,
    K,J₁,X,first,by rw [keep];exact second,freq,big,by rw [keep];exact pr⟩


/-- A short right correction of a bar determines the exact second overlap.
The cut given by the original drawing need not be the correct one. -/
theorem LongArm.locate [Splice6 T] (h : LongArm T (F++H++R) (F++C) W b)
    (hn : 1 ≤ n) (rt : Selection.Root T k a) (rb : Selection.Root T k b)
    (lt : a.length < b.length)
    (sub : C++W <+: (List.replicate n a).flatten)
    (freq : FracPower b W)
    (late : 113*a.length < C.length+W.length)
    (early : C.length ≤ H.length+10*a.length)
    (high : H.length ≤ 95*a.length)
    (small : B.length < 10*a.length)
    (pre : H++B++V <+: (List.replicate n a).flatten)
    (wide : 32*a.length ≤ V.length)
    (other : Z++invRev V++J ∈ T.Can k)
    (cls : oldClass T B * oldClass T J = oldClass T R) :
    ∃ U, H++B++U=C++W ∧ 8*a.length < U.length ∧ U.length < 11*a.length ∧
      FracPower b U ∧ RecoverArm T (F++H++R) (F++(H++B)) U b := by
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨u,_,v⟩ := double_read_zero hn rt rb lt.ne fw freq
  have last := List.prefix_of_prefix_length_le sub pre
    (by simp only [List.length_append];omega)
  obtain ⟨U,eq⟩ := List.prefix_of_prefix_length_le (List.prefix_append (H++B) V |>.trans pre) sub
    (by simp only [List.length_append];omega)
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  obtain ⟨E,e⟩ := last
  rw [←eq,List.append_assoc] at e
  have vv := List.append_cancel_left e
  have other' : Z++invRev E++invRev U++J ∈ T.Can k := by
    rw [←vv,FreeGroup.invRev_append,←List.append_assoc Z] at other
    exact other
  obtain ⟨fr,new⟩ := h.recut hn rt sub eq (by omega) (by omega) other' cls
  have fU : FracPower a U := ⟨n,List.infix_append_right.trans (show H++B++U <+: (List.replicate n a).flatten by rwa [eq]).isInfix⟩
  exact ⟨U,eq,by omega,(double_read_zero hn rt rb lt.ne fU fr).1,fr,new⟩

#print axioms LongArm.locate
end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

theorem Bridge213.reject_zero (h : Bridge213 T q Z R D W)
    (hn : 1 ≤ n) (hb : Selection.Root T k b) (le : b.length < q)
    (dx : D++W = P++U)
    (size : 11*b.length ≤ U.length ∨ (q < b.length ∧ 10*b.length ≤ U.length))
    (can : K++invRev U++J ∈ T.Can k)
    (cl : oldClass T P * oldClass T J = oldClass T (Z++R))
    (vf : V <+: J) (lv : V.length=0*b.length) (fr : FracPower (invRev b) (invRev U++V)) : False := by
  obtain ⟨C,G,X,a,H,t,old,new,sub,big,ha,per,fa⟩ := h
  have same : oldClass T (invRev U++J) = oldClass T (invRev (C++W)++R) := by
    have t' : oldClass T Z * oldClass T (C++W) = oldClass T P * oldClass T U := by
      unfold oldClass at *
      rw [Tower.cls_append,← mul_assoc,t,← Tower.cls_append,dx,Tower.cls_append]
    unfold oldClass at *
    rw [Tower.cls_append] at cl
    rw [Tower.cls_append,Tower.cls_append _ _ _ R,Tower.cls_invRev,Tower.cls_invRev]
    apply mul_left_cancel (a:= (setData T (withRoots T)).toTower.cls k P * (setData T (withRoots T)).toTower.cls k U)
    conv_rhs => rw [← t']
    simp only [mul_assoc,mul_inv_cancel_left]
    exact cl
  have fresh : G++invRev U++(invRev P++H) ∈ T.Can k := by
    have v := congrArg invRev dx
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append] at v
    rw [List.append_assoc G,← List.append_assoc (invRev W),v] at new
    simpa only [List.append_assoc] using new
  have old' : G++(invRev (C++W)++R) ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,List.append_assoc] using old
  have shifted := mix_ten hn (hb.inverse le_rfl)
    (Sec72.fracPower_infix fr List.infix_append_left)
    (by simp only [FreeGroup.invRev_length];omega) fresh can
  rw [List.append_assoc] at shifted
  have eq : T.can k (G++(invRev U++J)) = T.can k (G++(invRev (C++W)++R)) := by
    rw [← setData_can_of_le T (withRoots T) le_rfl]
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
    unfold oldClass at same
    rw [Tower.cls_append,Tower.cls_append _ _ G _,same]
  rw [T.ih6 k le_rfl _ shifted,T.ih6 k le_rfl _ old'] at eq
  have agree := List.append_cancel_left eq
  have f₁ : invRev U++V <+: invRev (C++W)++R := by
      obtain ⟨N,ne⟩ := vf
      exact ⟨N,by rw [List.append_assoc,ne,agree]⟩
  have f₂ : invRev (C++W)++X <+: invRev (C++W)++R := by
      obtain ⟨E,h⟩ := sub
      exact ⟨E,by rw [List.append_assoc,h]⟩
  have rev := fracPower_invRev fa
  rw [List.append_assoc,FreeGroup.invRev_append,FreeGroup.invRev_invRev] at rev
  rcases le_total (invRev U++V).length (invRev (C++W)++X).length with h|h
  · have pre := List.prefix_of_prefix_length_le f₁ f₂ h
    have ov := double_read_zero hn (hb.inverse le_rfl) (ha.inverse le_rfl)
      (by simp only [FreeGroup.invRev_length];omega) fr (Sec72.fracPower_infix rev pre.isInfix)
    simp only [List.length_append,FreeGroup.invRev_length] at ov
    omega
  have pre := List.prefix_of_prefix_length_le f₂ f₁ h
  have ov := double_read_zero hn (hb.inverse le_rfl) (ha.inverse le_rfl)
    (by simp only [FreeGroup.invRev_length];omega) (Sec72.fracPower_infix fr pre.isInfix) rev
  simp only [List.length_append,FreeGroup.invRev_length] at ov
  omega

theorem RecoveredZero.reject_zero {c : ℕ} (h : RecoveredZero T A L i p c)
    (tr : Bridge213 T q Z R D W) (e : A = L++Z++R)
    (hn : 1 ≤ n) (hb : Selection.Root T k b) (per : b.length=p) (lt : p < q)
    (split : L = P++X) (lp : P.length=i)
    (fr : FracPower b (X++D++W)) (xl : 2*p ≤ X.length)
    (low : 22*p+c ≤ 2*(D.length+W.length) ∨ (q < p ∧ 20*p+c ≤ 2*(D.length+W.length))) (up : D.length+W.length ≤ 21*p)
    : False := by
  obtain ⟨F,H,R',B,M,C,J,a,eq,st,re,sm,large,ha,pa,⟨K,hk⟩,can,cl,V,vf,lv,frv⟩ := h
  have full := eq.symm.trans e
  have preL : L <+: F++H++R' := ⟨Z++R,by rw [full,List.append_assoc]⟩
  obtain ⟨δ,v⟩ := List.prefix_of_prefix_length_le preL (List.prefix_append _ _) re
  have len := congrArg List.length v
  rw [List.length_append] at len
  have vr : δ++R' = Z++R := by
    apply List.append_cancel_left (as:=L)
    rw [← List.append_assoc,v,full,List.append_assoc]
  obtain ⟨I,fi⟩ := List.prefix_of_prefix_length_le
    (show F <+: F++H++R' from ⟨H++R',by rw [List.append_assoc]⟩)
    ((show P <+: L from ⟨X,split.symm⟩).trans preL) (by omega)
  have hH : H = I++X++δ := by
    rw [split,← fi] at v
    apply List.append_cancel_left (as:=F)
    simpa only [List.append_assoc] using v.symm
  have base : I++X++(δ++B++M++K) = (List.replicate n a).flatten := by
    rw [hH] at hk
    simpa only [List.append_assoc] using hk
  obtain ⟨N,_,sub,_⟩ := align_for_deep hn ha hb base (by omega) (by omega)
    (show FracPower b ([]++X++(D++W)) by rwa [List.nil_append,← List.append_assoc])
  have s : D++W <+: δ++B++M := List.prefix_of_prefix_length_le sub
    ((List.prefix_append _ K).trans (List.prefix_append _ _))
    (by simp only [List.length_append];omega)

  obtain ⟨U,vU⟩ := List.prefix_of_prefix_length_le (List.prefix_append (δ++B) M)
    s (by simp only [List.length_append];omega)
  obtain ⟨Y,y⟩ := s
  rw [← vU,List.append_assoc] at y
  have my := List.append_cancel_left y
  have alt : C++invRev Y++invRev U++J ∈ T.Can k := by
    rw [← my,FreeGroup.invRev_append] at can
    simpa only [List.append_assoc] using can
  have lenU := congrArg List.length vU
  simp only [List.length_append] at lenU
  rw [← my,FreeGroup.invRev_append] at frv
  have pow := Sec72.fracPower_infix frv (show invRev U++V <:+ invRev Y++invRev U++V
    from ⟨invRev Y,by rw [List.append_assoc]⟩).isInfix
  apply tr.reject_zero hn ha (by omega) vU.symm (by omega) alt _ vf (by omega) pow
  unfold oldClass at *
  rw [← vr,Tower.cls_append,Tower.cls_append,mul_assoc,cl]

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k i t q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A L P Q Z R X W D E : Wd m} {I : Span}
    {F : Roots (Fin m × Bool)}

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k i q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A L P Q Z R X W D E : Wd m} {I : Span}
    {F : Roots (Fin m × Bool)}


theorem OneGuard.reject229 {J U : Wd m}
    (guard : OneGuard (nextRoots T hn) L W q) {b : Wd m} (hb : b ∈ (nextRoots T hn).set) (eq : b.length = q)
    {z : ℕ} (read : Reads (L++W++E) (lineOf b hb.prim z) J.length (J.length+U.length))
    (full : J <+: L++W++E)
    (long : q < W.length) (before : J.length+10*q ≤ L.length)
    (after : L.length+q ≤ J.length+U.length)
    (word : ∃ a ∈ (nextRoots T hn).set, a.length = q ∧ FracPower a W) : False := by
  obtain ⟨X,h⟩ := List.prefix_of_prefix_length_le full
    (show L <+: L++W++E from ⟨W++E,by rw [List.append_assoc]⟩) (by omega)
  obtain ⟨a,ha,per,frac⟩ := word
  obtain ⟨r,rd⟩ := (frac_iff ha.prim L W E).mp frac
  have mt := read.common rd (show J.length ≤ L.length by omega) le_rfl
    after (by omega)
  have same := eq_of_one mt (show b.length = a.length by omega)
    (show b.length ≤ L.length+q-L.length by omega)
  rw [← same] at rd
  have fr : FracPower b (X++W) := by
    refine (frac_iff hb.prim J _ E).mpr ⟨z,?_⟩
    rw [← List.append_assoc,h,List.length_append,← Nat.add_assoc,← List.length_append,h]
    refine ⟨by omega,rd.bound,?_⟩
    intro i lo hi
    by_cases le : L.length ≤ i
    · exact rd.at_pos i le hi
    · exact read.at_pos i lo (by omega)
  have short := guard long b hb eq X ⟨_,h⟩ fr
  rw [← h,List.length_append] at before
  omega

end Burnside253.Paths.WindowTurn

/-! The long part of a newly created arm has a smaller neighbour on the left,
and can pay for its excess by the unchanged correction to its left end. -/
