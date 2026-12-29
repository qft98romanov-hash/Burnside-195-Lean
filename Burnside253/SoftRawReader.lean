import Burnside253.SideCapacity
-- SPDX-License-Identifier: GPL-3.0-only

/-! With equal periods an overlap is shorter than one period. This
reduces both the trimming cost and the maximum gain to eleven periods.
A larger incoming period forces the stricter initial query. -/
namespace Burnside253.Incoming
open Descending Adaptive Paths
variable {A : Chain} {n : ℤ} {i : ℕ}

theorem Valid.accepted_raw (h : Valid A n) (lb : 195 ≤ n)
    (yes : allow A n Paths.zero i true true = true) :
    live A (i+1) ∧ ∃ l b, (if (entry A i).p ≤ (entry A (i+1)).p then 151 else 174)*
      ((entry A (i+1)).p : ℤ) < 2*(entry A (i+1)).F l false b := by
  rw [allow_zero] at yes
  split at yes
  · contradiction
  next active =>
    have live' : live A (i+1) := of_not_not (fun bad => active (.inl bad))
    refine ⟨live',?_⟩
    split at yes
    · contradiction
    change request n (walk A (i+1) true) 0 true = true at yes
    rw [walk_eq live'] at yes
    let c := atSite A (i+1) true
    have ok : c.t.Good n := pay_good h.toGood live' true
    have bound : 195*(c.t.p : ℤ) ≤ c.t.H n := mul_le_mul_of_nonneg_right lb (Int.natCast_nonneg _)
    by_contra! small
    have no (b : Bool) : c.calc.pass n (phase c 0) true b = false := by
      apply Bool.eq_false_iff.mpr
      intro test
      obtain ⟨l,q⟩ := calc_to_row test
      have sum := (ok.sum l true b).1
      have up := small l b
      have band := pay_band A (i+1) true l false b
      change c.t.F l false b = (entry A (i+1)).F l false b ∨ _ at band
      change (if c.a ≤ c.t.p then 151 else 174)*(c.t.p : ℤ) ≥ 2*(entry A (i+1)).F l false b at up
      simp only [Bool.not_true] at *
      unfold Site.level Site.R at q
      simp only [Bool.not_true] at q
      unfold phase at q
      rcases band with eq|bb
      · split at up
        next le =>
          rw [ite_eq_left le] at q
          split at q <;> omega
        next gt =>
          rw [ite_eq_right gt] at q
          simp only [↓reduceIte] at q
          omega
      have big : 87*(c.t.p : ℤ) < (entry A (i+1)).F l false b := bb.1
      split at up <;> omega
    change request n (c::_) 0 true = true at yes
    rw [request,no,no] at yes
    simp at yes


theorem Valid.allow216 (h : Valid A n) (lb : 195 ≤ n)
    (yes : allow A n Paths.zero i true true = true) :
    live A (i+1) ∧ ∃ l, (if (entry A i).p ≤ (entry A (i+1)).p then 109 else 132)*
      ((entry A (i+1)).p : ℤ) < 2*(entry A (i+1)).F l false false := by
  obtain ⟨hi,l,b,wide⟩ := h.accepted_raw lb yes
  refine ⟨hi,l,?_⟩
  have col := (h.table _ hi true).col l false b false
  simp only [site,↓reduceIte] at col
  split at wide <;> split <;> omega

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}

theorem Ordered.cost_side73 (ord : Ordered (nextRoots T hn) N p Y)
    (on : On N i) (after : On N j) (lt : i < j)
    (side : Geometry.Side (nextRoots T hn).family Y.w σ c₀)
    (stop : σ ≤ (Y.s i).stop) (large : 66*p j < (Y.s j).width) :
    c₀ < (Y.s j).start + 21*p j := by
  have gap := ((ord.bar _ on).contact (ord.bar _ after) (ord.lt _ _ on after lt)).2
  unfold Span.contact at gap
  obtain ⟨_,x,cx,px,run⟩ := ord.bar _ after
  by_contra! bad
  apply side x cx ((Y.s j).start+11*p j) ((Y.s j).start+11*p j) (by omega) (by omega)
  intro u hu
  exact run.at_pos _ (by omega) (by unfold Span.stop;omega)

theorem Ordered.equal_contact (ord : Ordered (nextRoots T hn) N p Y)
    (on : On N i) (after : On N j) (lt : i < j) (same : p i = p j) :
    (Y.s i).contact (Y.s j) < p j := by
  have early := ord.lt _ _ on after lt
  have left := ord.bar _ on
  have right := ord.bar _ after
  have late := left.order right early
  obtain ⟨_,x,_,px,rx⟩ := left
  obtain ⟨_,y,_,py,ry⟩ := right
  have pos := y.pos
  by_contra! bad
  unfold Span.contact at bad
  have same' : x = y :=
    eq_of_one (rx.common ry.toReads (l:=(Y.s j).start) (r:=(Y.s i).stop)
      early.le le_rfl le_rfl late.le) (by omega) (by omega)
  exact (rx.distinct ry early late (by omega)) same'

theorem Ordered.cost_equal (same : p i = p j) (ord : Ordered (nextRoots T hn) N p Y)
    (on : On N i) (after : On N j) (lt : i < j)
    (side : Geometry.Side (nextRoots T hn).family Y.w σ c₀)
    (stop : σ ≤ (Y.s i).stop) (large : 54*p j < (Y.s j).width) :
    c₀ < (Y.s j).start + 11*p j := by
  have gap := ord.equal_contact on after lt same
  unfold Span.contact at gap
  obtain ⟨_,x,cx,px,run⟩ := ord.bar _ after
  by_contra! bad
  apply side x cx ((Y.s j).start+p j) ((Y.s j).start+p j) (by omega) (by omega)
  intro u hu
  exact run.at_pos _ (by omega) (by unfold Span.stop;omega)

theorem Records.reader216 (h : Records g A) (lb : 195 ≤ n)
    (on : On N i)
    (old : Geometry.Side (nextRoots T hn).family O.w (O.s i).stop π)
    (face : SingleFace T hn O (g.v (patch i false true false)) i π)
    (yes : Incoming.allow A n zero i true true = true) :
    On N (i+1) ∧ 2*max π (O.s (i+1)).start + 87*p (i+1) < 2*(O.s (i+1)).stop := by
  obtain ⟨live',l,wide⟩ := h.force_valid.allow216 (by omega) yes
  have next := h.isOn.mp live'
  have cmp : p (i+1) ≤ p i := by
    rw [←h.period _ (h.isOn.mpr on),←h.period _ live']
    rw [Incoming.allow_zero] at yes
    split at yes
    · contradiction
    split at yes
    · contradiction
    next small => exact le_of_not_gt small
  refine ⟨next,?_⟩
  rw [h.reading _ live',h.period _ live',h.period _ (h.isOn.mpr on)] at wide
  have raw : (if p i ≤ p (i+1) then 109 else 132)*p (i+1) < 2* ((g.v (patch (i+1) l false false)).s (i+1)).width := by
    by_cases le : p i ≤ p (i+1) <;> simp only [le,↓reduceIte] at wide ⊢ <;> exact_mod_cast wide
  cases l
  · rw [Cube.base_patch,g.start] at raw
    unfold Span.stop
    split at raw
    next le =>
      have := g.pin_start.cost_equal (le_antisymm le cmp) on next (by omega) old le_rfl (by omega)
      omega
    have := g.pin_start.cost_side73 on next (by omega) old le_rfl (by omega)
    omega
  have one : patch (i+1) true false false = patch i false true false := by
    funext j
    by_cases h : j = i <;> simp [patch,h]
  rw [one] at raw
  have st := g.next (x:=zero) on rfl
  have ins : Function.update zero i true = patch i false true false := by
    funext j
    by_cases h : j = i <;> simp [patch,h,zero]
  rw [ins,g.start] at st
  obtain ⟨_,l,r,_,_,_,fit,_,stop,_,suf,side,_⟩ := face

  have back := st.right (i+1) next (by omega)
  have endp := back.same
  have size := back.gain
  simp only [Span.reflect,Track.cost,↓reduceIte] at endp size
  have oldEnd := (g.pin_start.bar _ next).bound
  have newEnd := ((g.valid (patch i false true false)).bar _ next).bound
  have length := congrArg List.length suf
  simp only [List.length_drop] at length
  split at raw
  next le =>
    have cost := (g.valid _).toOrdered.cost_equal (le_antisymm le cmp) on next (by omega) side stop (by omega)
    have valid := g.valid (patch i false true false)
    have bound := g.pin_start.bar _ next
    have low := (g.valid zero).low _ next
    simp only [g.start,active_zero,debt,Finset.notMem_empty,ite_false,Nat.add_zero] at low
    have inc := st.side.gain_right g.rules.selected bound (valid.bar _ next)
      (g.pin_start.lt _ _ on next (by omega)) endp (by omega)
    have contact := valid.toOrdered.equal_contact on next (by omega) (le_antisymm le cmp)
    unfold Span.stop at *
    omega
  have cost := (g.valid _).toOrdered.cost_side73 on next (by omega) side stop (by omega)
  unfold Span.stop at *
  omega

end Burnside253.Paths.Track

