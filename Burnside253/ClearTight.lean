-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextInnerCount
import Burnside253.GapDoors
import Burnside253.ViewShield

/-! A turned image without thirty clean periods has two active neighbours.
Neither adjacent open interval contains a full current tenth power. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


def NoDoor (T : TowerFull m n 10 0 (k : ℕ∞)) (Y : Config m) (i j : ℕ) : Prop :=
  ∀ P a Q, Y.w = P++ten a++Q → Selection.Root T k a →
    (Y.s i).stop ≤ P.length → (P++ten a).length ≤ (Y.s j).start → False

namespace Cube
variable (g : Cube T D one N p O)


def Broad (g : Cube T D one N p O) (x : State) (i : ℕ) : Prop :=
  30*p i < ((g.v x).s i).width ∧ g.mark x i 30

private theorem fifty {p q v : ℕ} {A B : Wd m} {I I' J J' : Span}
    (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T one) A p I) (after : Bar (nextRoots T one) B p I')
    (lt : I.start < J.start) (keep : Front p v A B I I') (big : 51*p ≤ I.width) :
    Marked (nextRoots T one) B p I' 30 := by
  have old := (ed.bars sel one).1
  have h : Marked (nextRoots T one) A p I (30+20) := Marked.of_long before big
  apply h.pay_front after old lt keep.same (Marked.take_prefix keep.full keep.same)
  have := (before.contact old lt).1
  exact (ed.loss_left sel before after keep.same (by omega)).le

private theorem copy_flat30 (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 30) : g.mark x i 30 := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by decide) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by decide)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Square.Span.width_reflect];have := old.1;omega) eq.le)

theorem beside_strict (on : On N i) (own : x i = true) (no : j ∉ active N x)
    (near : i+1 = j ∨ j+1 = i) : g.Broad x i := by
  have pos := on.1
  have pd := (g.pin_start.bar _ on).pos
  have aux (r : ℕ) (ar : r ∈ active N x) (nr : i+1 = r ∨ r+1 = i)
      (lr : j ≠ r) : g.Broad x i := by
    obtain ⟨hr,bit⟩ := mem_active.mp ar
    have cap : OverlapCap (nextRoots T one).family (p i) (p r) (11*p i-1) := by
      intro z w s u hz hw pz pw ne mt
      have := (overlap hz hw ne mt).1
      omega
    have e := g.pair hr x
    rw [←bit,Function.update_eq_self] at e
    have step := (e.near i on nr).edit g.rules.selected
    have cost := step.exact_cost pd cap
    have old := (g.valid (Function.update x r false)).turned _ on (mem_active.mpr ⟨on, by rwa [Function.update_of_ne (show i ≠ r by omega)]⟩)
    have pre : i-1 ∉ (active N x).erase r := by
      simp only [Finset.mem_erase]; rintro ⟨ne,in'⟩
      exact no (by rwa [show j = i-1 by omega])
    have post : i+1 ∉ (active N x).erase r := by
      simp only [Finset.mem_erase]; rintro ⟨ne,in'⟩
      exact no (by rwa [show j = i+1 by omega])
    rw [active_minus,debt,ite_eq_right pre,ite_eq_right post] at old
    refine ⟨by omega,?_⟩
    have bar := (g.valid (Function.update x r false)).bar _ on
    have now := (g.valid x).bar _ on
    rcases lt_or_gt_of_ne (by omega : i ≠ r) with lt|gt
    · exact fifty e.side g.rules.selected bar now ((g.valid _).lt _ _ on hr lt)
        (e.left _ on lt) (by omega)
    apply Marked.unmirror now (by decide)
    have other := (g.valid (Function.update x r false)).bar _ hr
    exact fifty (e.side.mirror g.rules.selected) g.rules.selected (bar.mirror g.rules.selected)
      (now.mirror g.rules.selected) ((Marked.reflect_lt other bar).mpr ((g.valid _).lt _ _ hr on gt))
      (e.right _ on gt) (by rw [Span.width_reflect];omega)
  by_cases pre : i-1 ∈ active N x
  · exact aux _ pre (.inr (by omega)) (by rintro rfl;contradiction)
  by_cases post : i+1 ∈ active N x
  · exact aux _ post (.inl rfl) (by rintro rfl;contradiction)
  have lo := (g.valid x).turned _ on (mem_active.mpr ⟨on,own⟩)
  rw [debt,ite_eq_right pre,ite_eq_right post] at lo
  exact ⟨by omega,Marked.of_long ((g.valid x).bar _ on) (by omega)⟩

theorem small_neighbors (on : On N i) (own : x i = true) (tiny : ¬g.Broad x i) :
    i-1 ∈ active N x ∧ i+1 ∈ active N x := by
  have pos := on.1
  exact ⟨Classical.byContradiction fun no => tiny (g.beside_strict on own no (.inr (by omega))),
    Classical.byContradiction fun no => tiny (g.beside_strict on own no (.inl rfl))⟩

theorem tiny_door (on : On N i) (own : x i = true) (tiny : ¬g.Broad x i) :
    NoDoor T (g.v x) (i-1) i ∧ NoDoor T (g.v x) i (i+1) := by
  have pos := on.1
  obtain ⟨prev,nxt⟩ := g.small_neighbors on own tiny
  have val := (g.valid x).toOrdered
  constructor
  · intro P a Q eq root start stop
    obtain ⟨on',bit⟩ := mem_active.mp prev
    have e := g.pair on' x
    rw [←bit,Function.update_eq_self] at e
    have old := g.valid (Function.update x (i-1) false)
    have bound := g.beside_strict (x:=Function.update x (i-1) false) (j:=i-1) on (by rwa [Function.update_of_ne (by omega)]) (by rw [active_minus];simp) (.inr (by omega))
    have fix := congrArg Span.width
      (e.output_shield g.rules.selected old.toOrdered val on (by omega) eq root start stop)
    simp only [Span.width_reflect] at fix
    exact tiny ⟨by have := bound.1;omega,g.copy_flat30 on x _ (by omega) fix bound.2⟩
  · intro P a Q eq root start stop
    obtain ⟨on',bit⟩ := mem_active.mp nxt
    have e := g.pair on' x
    rw [←bit,Function.update_eq_self] at e
    have old := g.valid (Function.update x (i+1) false)
    have bound := g.beside_strict (x:=Function.update x (i+1) false) (j:=i+1) on (by rwa [Function.update_of_ne (by omega)]) (by rw [active_minus];simp) (.inl rfl)
    have keep := e.side.output_keep_before g.rules.selected eq root stop (val.bar _ on) start
    have fix := ((old.bar _ on).inject keep (e.left _ on (by omega)).same).1
    have fix := congrArg Span.width fix
    exact tiny ⟨by have := bound.1;omega,g.copy_flat30 on x _ (by omega) fix bound.2⟩

theorem near_lower (hi : On N i) (hj : On N j)
    (near : i+1=j ∨ j+1=i) (cheap : p j ≤ p i) (own : x i = true) (bit : x j = true) :
    18*p i < g.w x i := by
  have cap : OverlapCap (nextRoots T one).family (p i) (p j) (2*p i-1) := by
    intro z w s u hz hw pz pw ne mt
    have := (overlap hz hw ne mt).2.1
    omega
  have e := g.pair hj x
  rw [←bit,Function.update_eq_self] at e
  have step := (e.near i hi near).edit g.rules.selected
  have cost := step.exact_cost (g.pin_start.bar _ hi).pos cap
  have next := g.beside_strict (x:=Function.update x j false) hi (by rw [Function.update_of_ne (show i ≠ j by omega),own])
    (j:=j) (by rw [active_minus];simp) near
  have := (g.pin_start.bar _ hi).pos
  have := next.1
  unfold w
  omega

end Cube
end Burnside253.Paths.Track

