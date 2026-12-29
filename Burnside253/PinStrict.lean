-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PinMix209
import Burnside253.CreditRequest
import Burnside253.TransportChange

/-! A fixed extension and a short isolated image imply a genuine
interaction with a smaller predecessor.  The interaction is numerical
and can therefore be transported through the common prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State Chain entry live next site)
open Burnside253.Step (withRoots)
open Square (Bar Span)
open Cube (patch)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {L X : Wd m}

def Cube.StrictLeft (g : Cube T (withRoots T) hn N p O) (i : ℕ) : Prop :=
  On N (i-1) ∧ p (i-1) ≤ p i ∧
    g.w (patch i false false false) i ≠ g.w (patch i true false false) i

theorem Records.strict_prior (h : Records g A) (mix : PairMix T) (lb : 188 ≤ n)
    (ix : Index (nextRoots T hn) N p O) (fixed : Incoming.solve A n = zero) (hi : On N i)
    (wide : 104*p i ≤ (O.s i).width) (small : g.w (patch i false true false) i ≤ 83*p i) :
    PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start ∧ g.StrictLeft i := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [fixed] at use
  have lo := (v.rectangle li (act false) (act true) best).2.1 true
  rw [fixed] at lo
  simp only [site,↓reduceIte,zero,h.period _ li] at lo
  have cheap := v.cheap li (act true) (.inr best.right) a false
  change (entry A i).F a false false < (entry A i).F a false b + 12*(entry A i).p at cheap
  rw [h.period _ li] at cheap
  have width : g.w (patch i false false false) i = (O.s i).width := by
    rw [Cube.base_patch];unfold Cube.w;rw [g.start]
  rw [h.reading _ li] at cheap
  simp only [h.reading _ li] at lo
  have small' : g.w (patch i a false false) i < 100*p i := by
    rw [h.reading _ li] at cheap
    omega
  cases a
  · omega
  have left := best.left
  rw [fixed] at left
  obtain ⟨hj,le⟩ := h.allow_small li false left
  exact ⟨h.prior_of_allow ix v mix lb hi hj le left,hj,le,by omega⟩

theorem PriorSmall.maximal {F : Roots (Fin m × Bool)} (v : PriorSmall F O.w (p i) (O.s i).start)
    (ix : Index F N p O) (hi : On N i) {r : ℕ} {J : Span}
    (big : Square.Rich F O.w r J) (lt : J.start < (O.s i).start) :
    J.start ≤ (O.s (i-1)).start := by
  obtain ⟨u,K,bar,wide,le,before,keep,nxt⟩ := v
  obtain ⟨j,hj,rfl,per⟩ := ix.essential wide (keep.essential bar.pos nxt)
  have : j < i := by
    rcases lt_trichotomy j i with h|rfl|h
    · exact h
    · exact (lt_irrefl _ before).elim
    · exact (not_lt_of_ge (ix.strict hi hj h).1.le before).elim
  have eq : j=i-1 := by
    by_contra bad
    have hk : On N (i-1) := by unfold On at *;omega
    exact nxt _ _ (ix.bar hk) (ix.rich hk) (ix.strict hj hk (by omega)).1
      (ix.strict hk hi (by omega)).1
  subst j
  exact le_of_not_gt (fun low => nxt _ _ ((rich_iff_mark.mp big).bar (by decide)) big low lt)

private theorem before_prior {F : Roots (Fin m × Bool)}
    (v : PriorSmall F Y.w (q j) (Y.s j).start)
    (ix : Index F N p O) (iy : Index F M q Y) (hi : On N i) (hj : On M j)
    (il : On N (i-1)) (span : O.s i = Y.s j) (pr : p i = q j)
    (long : (O.s i).start+11*p i ≤ L.length) (a : L <+: O.w) (b : L <+: Y.w) :
    Square.Rich F Y.w (p (i-1)) (O.s (i-1)) ∧ (O.s (i-1)).start ≤ (Y.s (j-1)).start := by
  have lt := (ix.strict il hi (by have := hi.1;omega)).1
  have c := ((ix.bar il).contact (ix.bar hi) lt).2
  unfold Span.contact at c
  have rich : Square.Rich F Y.w (p (i-1)) (O.s (i-1)) := by
    obtain ⟨x,cx,px,rx,rg⟩ := ix.rich il
    refine ⟨x,cx,px,rx.copy (l:=L.length) ?_ (by omega) b.length_le,rg⟩
    obtain ⟨V,va⟩ := a
    obtain ⟨W,wb⟩ := b
    intro u hu
    rw [←va,←wb,List.getElem?_append_left hu,List.getElem?_append_left hu]
  exact ⟨rich,v.maximal iy hj rich (by rwa [←span])⟩


private theorem same_incident (ord : Ordered (nextRoots T hn) N p O) (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (prv : PriorSmall (nextRoots T hn) Y.w (q j) (Y.s j).start)
    (hi : On N i) (hj : On M j) (il : On M (j-1)) (span : O.s i = Y.s j) (pr : p i = q j)
    (long : (O.s i).start+11*p i ≤ L.length) (a : L <+: O.w) (b : L <+: Y.w) :
    On N (i-1) ∧ O.s (i-1) = Y.s (j-1) ∧ p (i-1) = q (j-1) := by
  have after := prv.transfer (iy.bar hj) (J:=O.s i) (B:=O.w) (by rw [←pr];exact ix.bar hi) (congrArg Span.start span.symm)
    (by rw [←pr];exact long) b a
  rw [←pr] at after
  have prev := (after.index ix ord hi).1
  obtain ⟨rich,le⟩ := before_prior prv ix iy hi hj prev span pr long a b
  obtain ⟨_,ge⟩ := before_prior after iy ix hj hi il span.symm pr.symm
    (by rw [←span,←pr];exact long) b a
  exact ⟨prev,((rich_iff_mark.mp rich).bar (by decide)).inject (iy.bar il) (le.antisymm ge)⟩

theorem Cube.StrictLeft.transfer (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (prv : PriorSmall (nextRoots T hn) Y.w (q j) (Y.s j).start)
    (strict : f.StrictLeft j)
    (hi : On N i) (hj : On M j) (span : O.s i = Y.s j) (pr : p i = q j)
    (long : (O.s i).start+11*p i ≤ L.length) (a : L <+: O.w) (b : L <+: Y.w)
    (pre : O.pre i = Y.pre j) (phase : O.phase p i = Y.phase q j) : g.StrictLeft i := by
  obtain ⟨il,ll,ne⟩ := strict
  obtain ⟨prev,e,r⟩ := same_incident g.pin_start ix iy prv hi hj il span pr long a b
  refine ⟨prev,by omega,?_⟩
  obtain ⟨V,va⟩ := a
  obtain ⟨W,wb⟩ := b
  have low := (ix.strict prev hi (by have := hi.1;omega)).1
  have pre' : O.pre (i-1) = Y.pre (j-1) := by
    simp only [Config.pre,←va,←wb,←e,List.take_append_of_le_length
      (show (O.s (i-1)).start ≤ L.length by omega)]
  have phase' : O.phase p (i-1) = Y.phase q (j-1) := by
    have head : (O.s (i-1)).start+p (i-1) ≤ L.length := by omega
    simp only [Config.phase,←va,←wb,←e,←r,List.take_drop,List.take_append_of_le_length head]
  have same (l : Bool) : g.leftAt i false l = f.leftAt j false l := by
    have eq := g.consecutive f (x:=patch i l false false) (y:=patch j l false false)
      (z:=1) prev (by rwa [Nat.sub_add_cancel hi.1]) il (by rwa [Nat.sub_add_cancel hj.1]) phase'
    rw [Nat.sub_add_cancel hi.1,Nat.sub_add_cancel hj.1] at eq
    exact eq phase (by simp [patch,show i-1≠i by have := hi.1;omega,
      show j-1≠j by have := hj.1;omega]) (by simp [patch]) (by rw [one_mul,pre']) (by rw [one_mul,pre])
  have a := g.leftAt_diff hi false false true
  have b := f.leftAt_diff hj false false true
  rw [same,same] at a
  simp only [Bool.false_eq_true,↓reduceIte] at a b
  omega

theorem Cube.pin_strict [Burnside253.Paths.Hub.Stable T] (g : Cube T (withRoots T) hn N p O)
    (mix : Mix T ∨ 211 ≤ n) (lb209 : 195 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (mem : X ∈ Decided.fixedWords T) (u : L <+: O.w) (u' : L <+: X)
    (hi : On N i) (before : (O.s i).stop < L.length)
    (small : g.w (patch i false true false) i ≤ 71*p i) : g.StrictLeft i := by
  obtain ⟨B,chart⟩ := ChartOf.of_fixed mem
  have fixed := chart.membership.mp mem
  obtain @⟨M,q,Y,_,_,f,iy,hf,_⟩ := chart
  have a := u
  have b := u'
  obtain ⟨V,eq⟩ := u
  obtain ⟨W,ew⟩ := u'

  have sum : n*p i + 2 ≤ (O.s i).width + g.w (patch i false true false) i + 20*p i :=
    ((g.pin_step hi).side.cost g.rules.selected).1
  have floor := Nat.mul_le_mul_right (p i) lb209
  have same : SamePrefix O.w Y.w L.length := by
    intro t ht
    rw [←eq,←ew,List.getElem?_append_left ht,List.getElem?_append_left ht]
  have bar : Bar (nextRoots T hn) Y.w (p i) (O.s i) := by
    obtain ⟨sz,w,cw,per,run⟩ := g.pin_start.bar _ hi
    exact Bar.of_long (by omega) cw per (run.copy same before (by rw [←ew,List.length_append];omega))
  obtain ⟨j,on,span,pr⟩ := Pin.locate iy f.pin_start bar (by omega)
  have head : (O.s i).start+p i ≤ L.length := by
    have := ix.width_lower hi
    unfold Span.stop at before
    omega
  have epre : O.pre i = Y.pre j := by
    simp only [Config.pre,←eq,←ew,←span,List.take_append_of_le_length
        (show (O.s i).start ≤ L.length by omega)]
  have ephase : O.phase p i = Y.phase q j := by
    simp only [Config.phase,←eq,←ew,←span,←pr,List.take_drop,List.take_append_of_le_length head]
  have ins : Function.update zero j true = patch j false true false := by
    funext u
    by_cases e : u = j <;> simp [patch,e,zero]
  rcases mix with mix|big
  · have pin := g.pin_transfer_mix mix (by omega) f hi on span pr epre ephase
    obtain ⟨prv,strict⟩ := hf.strict_prior Stable.mix (by omega) iy (Incoming.zero_iff.mpr fixed) on
      (by rw [←span,←pr];omega) (by rw [←pr];omega)
    exact strict.transfer g ix iy prv hi on span pr (by unfold Span.stop at before;omega) a b epre ephase
  exfalso
  have pin := g.pin_transfer f hi on span pr epre ephase
  have np := Nat.mul_le_mul_right (p i) big
  have cmp := hf.near_width (Incoming.zero_iff.mpr fixed) on (j:=116)
    (by rw [←span,←pr];omega) (by rw [←span,←pr];omega)
  rw [←pr,ins] at cmp
  unfold Cube.w at pin small
  omega

#print axioms Cube.pin_strict
end Burnside253.Paths.Track
