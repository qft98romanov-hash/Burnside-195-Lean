-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawReader

/-! When an adjacent turn would need almost its full allowance of
twenty-one periods, subtract the part already touching the current site.
A separate intervening bar is handled by the zero-loss case. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k p q r j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I I' J J' K : Span}


theorem Side.gain_left_short {d : ℕ} (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (same : I.start = I'.start)
    (big : 31*p ≤ I.width) (dle : d ≤ 18*p) (hit : 2*J.start+d ≤ 2*I.stop) :
    2*I'.width + d < 2*I.width + 20*p + 2*I'.contact J' := by
  have early := old.order (ed.bars sel hn).1 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,_,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  rw [st] at lt
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  obtain ⟨f,run,_,start,keep,_,_,unchanged⟩ := one_end_aux (r:=10) (by decide)
    change read cx lt early (by unfold Span.stop;omega)
  obtain ⟨⟨wide,_⟩,u,_,pu,sight⟩ := now
  have pos := x.pos
  have same_line := eq_of_one (run.common sight.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl same.ge (by omega) (by unfold Span.stop;omega)) pu.symm (by omega)
  subst u
  have stop := (run.coincide sight (by omega) (by unfold Span.stop;omega)).2
  by_cases short : I.stop < l
  · have := unchanged short
    unfold Span.stop at stop this
    omega
  have prev := change.oldCut
  rw [st] at hit
  have mid := change.newCut
  have side := change.newSide.bound cx
    (run.restrict (a:=l) (b:=min f c) (by omega) (by omega) (by omega))
    le_rfl (min_le_right ..)
  unfold Span.contact
  unfold Span.stop at stop short hit ⊢
  omega

end Burnside253.Paths.Square

namespace Burnside253.Incoming
open Descending Adaptive Paths
variable {A : Chain} {n : ℤ} {i : ℕ}

theorem Valid.allow_far {e : ℕ} (h : Valid A n) (lb : 195 ≤ n)
    (smallGain : ∀ l b, 2*(entry A (i+1)).F l false b + e ≤
      2*(entry A (i+1)).F l false false + 42*((entry A (i+1)).p : ℤ))
    (yes : allow A n Paths.zero i true true = true) :
    live A (i+1) ∧ ∃ l, (if (entry A i).p ≤ (entry A (i+1)).p then 109 else 132)*((entry A (i+1)).p : ℤ) + e < 2*(entry A (i+1)).F l false false := by
  obtain ⟨hi,l,b,wide⟩ := h.accepted_raw lb yes
  have cost := smallGain l b
  refine ⟨hi,l,?_⟩
  split at wide <;> rename_i hlt <;> simp only [hlt,↓reduceIte] <;> omega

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

/-- A short visible part of a reader cannot enter a long bar on
its right if the latter starts before the 43rd period. -/
def ReaderBound (F : Roots (Fin m × Bool)) (X : Wd m) (c j p : ℕ) : Prop :=
  c + 52*p ≤ j ∨ ∀ q I, Bar F X q I → 31*q ≤ I.width →
    c < I.start → c + 43*p ≤ I.start

theorem Cube.guard_gain (g : Cube T D hn N p O) (on : On N i)
    {q : ℕ} {I : Span} (guard : Bar (nextRoots T hn) O.w q I)
    (big : 31*q ≤ I.width) (start : (O.s i).start < I.start)
    (dle : e ≤ 18*p i) (hit : 2*I.start + e ≤ 2*(O.s i).stop) :
    2*g.w (patch i false false true) i + e ≤ 2*g.w zero i + 42*p i := by
  rw [← Cube.updR i false false false true,Cube.base_patch]
  by_cases next : On N (i+1)
  swap
  · rw [← Cube.base_patch i,Cube.updR]
    unfold w
    rw [g.flatR next]
    omega
  by_cases before : I.start < (O.s (i+1)).start
  · have shield : g.ShieldAt zero i (i+1) := by
      unfold ShieldAt
      rw [g.start]
      exact ⟨_,_,guard,Marked.of_long guard (by omega),.inl ⟨start,before⟩⟩
    rw [g.flat_of_shield on next rfl shield]
    omega
  have st := g.next (x:=zero) next rfl
  rw [g.start] at st
  have first := g.pin_start.bar _ on
  have old := g.pin_start.bar _ next
  have near := st.left _ on (by omega)
  have valid := g.valid (Function.update zero (i+1) true)
  have current := valid.bar _ on
  have lt := g.pin_start.lt _ _ on next (by omega)
  have lower : 47*p i ≤ (O.s i).width := by
    have low := (g.valid zero).low _ on
    simpa only [g.start,active_zero,debt,Finset.notMem_empty,ite_false,Nat.add_zero] using low
  have gain := st.side.gain_left_short g.rules.selected first current lt near.same
    (by omega) dle (by omega)
  have contact := (current.contact (valid.bar _ next) (valid.lt _ _ on next (by omega))).1
  unfold w
  rw [g.start]
  omega

theorem Records.guard_gain (h : Records g A) (on : On N i)
    {q : ℕ} {I : Span} (guard : Bar (nextRoots T hn) O.w q I)
    (big : 31*q ≤ I.width) (start : (O.s i).start < I.start)
    (dle : e ≤ 18*p i) (hit : 2*I.start + e ≤ 2*(O.s i).stop) :
    ∀ l b, 2*(entry A i).F l false b + e ≤ 2*(entry A i).F l false false + 42*((entry A i).p : ℤ) := by
  intro l b
  have live' := h.isOn.mpr on
  rw [h.reading _ live',h.reading _ live',h.period _ live']
  have gain := g.guard_gain on guard big start dle hit
  have add := g.additive on false
  rw [Cube.base_patch] at add
  cases l <;> cases b <;> (try simp only [Cube.base_patch]) <;> omega

theorem Records.reader_strong (h : Records g A) (lb : 195 ≤ n)
    (on : On N i)
    (old : Geometry.Side (nextRoots T hn).family O.w (O.s i).stop π)
    (face : SingleFace T hn O (g.v (patch i false true false)) i π)
    (smallGain : ∀ l b, 2*(entry A (i+1)).F l false b + e ≤
      2*(entry A (i+1)).F l false false + 42*((entry A (i+1)).p : ℤ))
    (yes : Incoming.allow A n zero i true true = true) :
    On N (i+1) ∧ 2*max π (O.s (i+1)).start + 87*p (i+1) + e < 2*(O.s (i+1)).stop := by
  obtain ⟨live',l,wide⟩ := h.force_valid.allow_far (by omega) smallGain yes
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
  have raw : (if p i ≤ p (i+1) then 109 else 132)*p (i+1) + e < 2*((g.v (patch (i+1) l false false)).s (i+1)).width := by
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

theorem Records.reader_guard (h : Records g A) (lb : 195 ≤ n)
    (on : On N i)
    (old : Geometry.Side (nextRoots T hn).family O.w (O.s i).stop π)
    (face : SingleFace T hn O (g.v (patch i false true false)) i π)
    (yes : Incoming.allow A n zero i true true = true) :
    ReaderBound (nextRoots T hn) O.w (max π (O.s (i+1)).start)
      (O.s (i+1)).stop (p (i+1)) := by
  by_cases long : max π (O.s (i+1)).start + 52*p (i+1) ≤ (O.s (i+1)).stop
  · exact .inl long
  right
  intro q I guard big start
  by_contra! hit
  obtain ⟨after,wide⟩ := h.reader216 lb on old face yes
  let e := 2*(O.s (i+1)).stop - (2*max π (O.s (i+1)).start + 86*p (i+1))
  have cap := h.guard_gain (e:=e) after guard big (by omega) (by unfold e;omega) (by unfold e;omega)
  have := (h.reader_strong lb on old face cap yes).2
  unfold e at this
  omega

#print axioms Records.reader_guard
end Burnside253.Paths.Track
