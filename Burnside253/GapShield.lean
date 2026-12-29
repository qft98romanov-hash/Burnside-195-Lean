-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackInitial
import Burnside253.HiddenQuiet

/-! A second image in an open gap shields one side of its neighbour.
We put the turn at that end of the gap last and copy the entire first
reading, including its two blockers, across the common prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {A B O : Config m} {M K : Span}

theorem Valid.beside_mark {s : Finset ℕ} (h : Valid T hn N p s A) (hj : On N j)
    (no : i ∉ s) (near : j+1 = i ∨ i+1 = j) :
    Marked (nextRoots T hn) A.w (p j) (A.s j) 27 := by
  by_cases own : j ∈ s
  · apply Marked.of_long (h.bar j hj)
    have low := h.turned j hj own
    unfold debt at low
    rcases near with l|r
    · rw [l,ite_eq_right no] at low
      split at low <;> omega
    · rw [show j-1 = i by omega,ite_eq_right no] at low
      split at low <;> omega
  have mark := h.reserve.clean j hj own _ h.toOrdered
  have ge : 27 ≤ unpaid s j := by
    unfold unpaid
    rcases near with l|r
    · rw [l];by_cases h : j-1 ∈ s <;> simp [h,no]
    · rw [show j-1=i by omega];by_cases h : j+1 ∈ s <;> simp [h,no]
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le ge
  rw [eq] at mark
  exact mark.weaken

/-- A marker with one period missing can protect an adjacent mark
whenever the seam they share has short contact. -/
def Screen (F : Roots (Fin m × Bool)) (W : Wd m) (a : ℕ) (I J : Span) : Prop :=
  Marked F W a I 30 ∨ (Marked F W a I 27 ∧
    (I.contact J ≤ 2*a ∨ J.contact I ≤ 2*a))

theorem Screen.mark {X : Wd m} {a : ℕ} {I J : Span} (v : Screen F X a I J) :
    Marked F X a I 27 := by
  rcases v with h|h
  · exact Marked.weaken (d:=3) h
  · exact h.1

theorem Screen.mirror {X : Wd m} {a : ℕ} {I J : Span} (v : Screen (nextRoots T hn) X a I J)
    (rev : Bar (nextRoots T hn) (invRev X) a (I.reflect X.length))
    (hi : I.stop ≤ X.length) (hj : J.stop ≤ X.length) :
    Screen (nextRoots T hn) (invRev X) a (I.reflect X.length) (J.reflect X.length) := by
  rcases v with h|⟨h,c⟩
  · exact .inl (h.mirror (by decide) rev)
  refine .inr ⟨h.mirror (by decide) rev,?_⟩
  rw [Span.reflect_contact hj hi, Span.reflect_contact hi hj]
  exact c.symm

theorem Marked.shield {a b : ℕ} {X : Wd m} {I J : Span}
    (h : Marked F X a I 30) (left : Bar F X r M) (right : Bar F X b J)
    (lt : M.start < I.start) (gt : I.start < J.start) :
    21*a + M.contact I + I.contact J < I.width+11*a := by
  have middle : Bar F X a I := by
    have size := h.width
    obtain ⟨x,c,e,r,_⟩ := h
    exact Bar.of_long (by omega) c e r
  have e := left.order middle lt
  have f := middle.order right gt
  obtain ⟨_,y,cy,_,ry⟩ := left
  obtain ⟨_,z,cz,_,rz⟩ := right
  obtain ⟨x,cx,rfl,rx,u,l,h,clean⟩ := h
  have pos := x.pos
  have one : M.stop < u+10*x.p := by
    by_cases inter : I.start ≤ M.stop
    · have mt := rx.common ry.toReads (l:=I.start) (r:=M.stop) le_rfl lt.le e.le le_rfl
      have := mt.clean_left cx cy (ry.distinct rx lt e inter).symm l clean
      omega
    omega
  have two : u+20*x.p < J.start := by
    by_cases inter : J.start ≤ I.stop
    · have mt := rx.common rz.toReads (l:=J.start) (r:=I.stop) gt.le le_rfl le_rfl f.le
      have ck := (x.clean_mul u 30).mpr clean
      have := mt.clean_right cx cz (rx.distinct rz gt f inter) (by omega) ck
      omega
    omega
  unfold Span.contact
  unfold Span.stop at *
  omega

theorem Screen.shield {a b : ℕ} {X : Wd m} {I J : Span}
    (h : Screen F X a I M) (left : Bar F X r M) (right : Bar F X b J)
    (lt : M.start < I.start) (gt : I.start < J.start) :
    21*a + M.contact I + I.contact J < I.width+11*a := by
  rcases h with full|⟨thin,small⟩
  · exact full.shield left right lt gt
  have middle : Bar F X a I := by
    have size := thin.width
    obtain ⟨x,c,e,r,_⟩ := thin
    exact Bar.of_long (by omega) c e r
  have c := (middle.contact right gt).1
  have := thin.width
  rcases small with hit|hit
  · unfold Span.contact Span.stop at hit
    omega
  · omega

theorem Cube.restore29 (g : Cube T D hn N p O) (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 27) : g.mark x i 27 := by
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
        (by rw [Span.width_reflect];have := old.1;omega) eq.le)

theorem Cube.restore30 (g : Cube T D hn N p O) (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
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
        (by rw [Span.width_reflect];have := old.1;omega) eq.le)

namespace GapShield
section
variable {X Y : Wd m} {I J J' : Span} {a b : ℕ}

/-- On the output side an intervening 31-period bar keeps the
entire target away from the edited part of the word. -/
theorem protected_screen_keep (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : Screen (nextRoots T hn) Y a I M) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start ∧
      (Marked (nextRoots T hn) Y r M 30 → Marked (nextRoots T hn) X r M 30) := by
  have joint := big.shield target (ed.bars sel hn).2 left right
  have early := target.order guard left
  have later := guard.order (ed.bars sel hn).2 right
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,central,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := guard
  obtain ⟨low,u,cu,rfl,run⟩ := target
  change I.stop < J'.start + J'.width at later
  rw [st',wd'] at later
  have large := ready.large
  have cut' := change.newCut
  have past : M.stop < l := by
    by_contra! bad
    have side := change.newSide.bound cx
      (read.restrict (a:=max I.start l) (b:=min I.stop d)
        (by omega) (max_le (le_min read.order (by omega)) (le_min (by omega) (by omega))) (by omega)) (by omega) (by omega)
    unfold Span.contact at joint
    rw [st'] at joint
    unfold Span.stop at *
    omega
  have back : SamePrefix (P++G++Q) (L++U++R) l := fun t ht => (change.same _ ht).symm
  have ov := (run.ordered_overlap read cu cx left early).2.1
  have cut := change.oldCut
  have bound := change.old.bound
  have ord := run.order
  have cl : Closed (nextRoots T hn) (L++U++R) M.start M.stop := by
    intro v b z cv rd le ge
    have := change.newRead.order
    have := change.newRead.bound
    have pre := (rd.restrict (a:=b) (b:=min z l) le_rfl (by omega) (by omega)).copy
      change.same (by omega) (by omega)
    have := low.2 cv pre le (by omega)
    omega
  refine ⟨⟨⟨low.1,cl⟩,u,cu,rfl,run.copy back (by omega) (by omega)⟩,by omega,?_⟩
  rintro ⟨x,cx,px,rx,tag⟩
  exact ⟨x,cx,px,rx.copy back (by omega) (by omega),tag⟩

theorem protected_keep (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : Marked (nextRoots T hn) Y a I 30) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start ∧
      (Marked (nextRoots T hn) Y r M 30 → Marked (nextRoots T hn) X r M 30) := by
  exact protected_screen_keep sel ed guard target left right (.inl big)

theorem protected_screen (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : Screen (nextRoots T hn) Y a I M) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start := by
  obtain ⟨a,b,_⟩ := protected_screen_keep sel ed guard target left right big
  exact ⟨a,b⟩

theorem protected_marked (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : Marked (nextRoots T hn) Y a I 30) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start := by
  obtain ⟨a,b,_⟩ := protected_keep sel ed guard target left right big
  exact ⟨a,b⟩

theorem protected_front (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) Y a I)
    (target : Bar (nextRoots T hn) Y r M) (left : M.start < I.start)
    (right : I.start < J'.start) (big : 31*a ≤ I.width) :
    Bar (nextRoots T hn) X r M ∧ M.start < J.start :=
  protected_marked sel ed guard target left right (Marked.of_long guard big)

theorem reflect_lt (h : Bar F X a I) (g : Bar F X b J) :
    (J.reflect X.length).start < (I.reflect X.length).start ↔ I.start < J.start := by
  have bound := g.bound
  simp only [Span.reflect]
  constructor
  · intro lt
    rcases lt_trichotomy I.start J.start with e|e|e
    · exact e
    · have := (h.inject g e).1
      subst I;omega
    · have := g.order h e
      omega
  · intro lt
    have := h.order g lt
    omega

end

theorem old_gap_left (va : Ordered (nextRoots T hn) N p A)
    (e : Step T D hn N p i A B) (hi : On N i)
    (gap : Gap N B j M) (ji : j < i) (same : K.start = M.start)
    (early : K.start < (A.s i).start) : Gap N A j K := by
  refine ⟨gap.le,?_,?_⟩
  · intro a ha aj
    rw [(e.left a ha (by omega)).same,same]
    exact gap.left a ha aj
  · intro a ha ja
    rcases lt_trichotomy a i with lt|rfl|gt
    · rw [(e.left a ha lt).same,same]
      exact gap.right a ha ja
    · exact early
    · exact early.trans (va.lt _ _ hi ha gt)

theorem old_gap_right (va : Ordered (nextRoots T hn) N p A)
    (vb : Ordered (nextRoots T hn) N p B) (e : Step T D hn N p i A B) (hi : On N i)
    (gap : Gap N B j M) (ij : i ≤ j)
    (old : Bar (nextRoots T hn) A.w r K) (nw : Bar (nextRoots T hn) B.w r M)
    (same : (K.reflect A.w.length).start = (M.reflect B.w.length).start)
    (later : (K.reflect A.w.length).start < ((A.s i).reflect A.w.length).start) :
    Gap N A j K := by
  have lt := (reflect_lt (va.bar i hi) old).mp later
  refine ⟨gap.le,?_,?_⟩
  · intro a ha aj
    rcases lt_trichotomy a i with ai|rfl|ia
    · exact (va.lt _ _ ha hi ai).trans lt
    · exact lt
    · apply (reflect_lt (va.bar a ha) old).mp
      rw [same,(e.right a ha ia).same]
      exact (reflect_lt (vb.bar a ha) nw).mpr (gap.left a ha aj)
  · intro a ha ja
    apply (reflect_lt old (va.bar a ha)).mp
    rw [same,(e.right a ha (by omega)).same]
    exact (reflect_lt nw (vb.bar a ha)).mpr (gap.right a ha ja)

end GapShield

namespace Cube
open GapShield
variable (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    {x : State} {s : ℕ} {I J : Span}
include g ix

theorem gap_shield_left_exact
    (h : Bar (nextRoots T hn) (g.v x).w r I) (u : Bar (nextRoots T hn) (g.v x).w s J)
    (hi : Gap N (g.v x) j I) (hj : Gap N (g.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (g.v x).w s J 30) :
    I.width ≤ (51+21*sideCount N (active N x) j)*r := by
  by_cases act : On N (j+1) ∧ j+1 ∈ active N x
  · have edge := g.pair act.1 x
    have bit := (mem_active.mp act.2).2
    rw [← bit,Function.update_eq_self] at edge
    obtain ⟨old,early⟩ := protected_marked g.rules.selected edge.side u h lt
      (hj.right _ act.1 (Nat.lt_succ_self j)) big
    have gap := old_gap_left (g.valid _).toOrdered edge act.1 hi (Nat.lt_succ_self j) rfl early
    have bound := ((g.reach _).coverage g.rules.selected ix.coverage).tight old gap
    simpa [adjacent,sideCount,active_minus] using bound
  · have bound := ((g.reach x).coverage g.rules.selected ix.coverage).tight h hi
    simpa only [adjacent,sideCount,ite_eq_right act,Nat.add_zero] using bound

theorem gap_shield_right_exact
    (h : Bar (nextRoots T hn) (g.v x).w r I) (u : Bar (nextRoots T hn) (g.v x).w s J)
    (hi : Gap N (g.v x) j I) (hj : Gap N (g.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (g.v x).w r I 30) :
    J.width ≤ (51+21*sideCount N (active N x) (j+1))*s := by
  by_cases act : On N j ∧ j ∈ active N x
  · have edge := g.pair act.1 x
    have bit := (mem_active.mp act.2).2
    rw [← bit,Function.update_eq_self] at edge
    have left := (reflect_lt h u).mpr lt
    have right := (reflect_lt ((g.valid x).bar j act.1) h).mpr (hi.left _ act.1 le_rfl)
    obtain ⟨prev,later⟩ := protected_marked g.rules.selected (edge.side.mirror g.rules.selected)
      (h.mirror g.rules.selected) (u.mirror g.rules.selected) left right (big.mirror (by decide) (h.mirror g.rules.selected))
    let W := (g.v (Function.update x j false)).w
    let L := J.reflect (g.v x).w.length
    let K := L.reflect W.length
    have old : Bar (nextRoots T hn) W s K := by
      have rev := prev.mirror g.rules.selected
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect W.length = L := by
      have bound := prev.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have gap := old_gap_right (g.valid _).toOrdered (g.valid _).toOrdered edge act.1 hj
      le_rfl old u (congrArg Span.start rev) (by rw [rev]; exact later)
    have bound := ((g.reach _).coverage g.rules.selected ix.coverage).tight old gap
    simpa [adjacent,sideCount,active_minus,K,L] using bound
  · have bound := ((g.reach x).coverage g.rules.selected ix.coverage).tight u hj
    simpa only [adjacent,sideCount,ite_eq_right act,Nat.zero_add] using bound

theorem gap_shield_left
    (h : Bar (nextRoots T hn) (g.v x).w r I) (u : Bar (nextRoots T hn) (g.v x).w s J)
    (hi : Gap N (g.v x) j I) (hj : Gap N (g.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (g.v x).w s J 30) : I.width ≤ 74*r := by
  apply le_trans (g.gap_shield_left_exact ix h u hi hj lt big)
  exact Nat.mul_le_mul_right _ (by unfold sideCount;split <;> decide)

theorem gap_shield_right
    (h : Bar (nextRoots T hn) (g.v x).w r I) (u : Bar (nextRoots T hn) (g.v x).w s J)
    (hi : Gap N (g.v x) j I) (hj : Gap N (g.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (g.v x).w r I 30) : J.width ≤ 74*s := by
  apply le_trans (g.gap_shield_right_exact ix h u hi hj lt big)
  exact Nat.mul_le_mul_right _ (by unfold sideCount;split <;> decide)

end Cube
end Burnside253.Paths.Track
