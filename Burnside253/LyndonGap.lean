-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LyndonCarry
import Burnside253.CornerSquare
import Burnside253.GapShield

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open GapShield
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {s : Finset ℕ} {F : Roots (Fin m × Bool)}
    {A B O : Config m} {M K : Span}

namespace Marked

theorem bar (h : Marked F A.w r M j) (big : 11 ≤ j) : Bar F A.w r M := by
  have size := h.width
  obtain ⟨x,cx,px,rx,_⟩ := h
  exact Bar.of_long ((Nat.mul_le_mul_right _ big).trans size) cx px rx

section
variable {X Y : Wd m} {I J J' : Span} {a b : ℕ}

theorem pull (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (big : 47*r ≤ M.width) :
    ∃ K, Bar (nextRoots T hn) X r K ∧ K.start = M.start ∧ K.start < J.start ∧
      M.width < K.width + 21*r ∧ SamePrefix Y X (M.start+r) := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  have large := ready.large
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  obtain ⟨f,old,lo,_,stay,same,cost,take⟩ := change.pull_strict (r:=26) (by decide)
    read cx (by omega) early (by unfold Span.stop;omega) run hc
    (.inr (fun r low high => (Closed.of_maxOcc (nextRoots_ctx T D hn sel) ready.maximal cx r low high).1))
  refine ⟨⟨M.start,f-M.start⟩,Bar.of_long ?_ cx rfl ?_,rfl,lo.trans_eq st.symm,?_,?_⟩
  · dsimp only;omega
  · have stop : (⟨M.start,f-M.start⟩ : Span).stop = f := by unfold Span.stop;dsimp;omega
    rw [stop]; exact old
  · unfold Span.stop at take same
    dsimp only;omega
  · exact fun t ht => (change.same _ (by omega)).symm

theorem unchanged (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (old : Bar (nextRoots T hn) X r M)
    {v : ℕ} (h : Marked (nextRoots T hn) Y r M v) (ge : 30 ≤ v := by decide) : Marked (nextRoots T hn) X r M v := by
  have early := bar.order (ed.bars sel hn).2 lt
  have size := (Nat.mul_le_mul_right r ge).trans h.width
  apply h.copy_front old rfl _ (by omega) le_rfl
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  rw [st'] at lt
  have pos := x.pos
  have cut := change.newCut
  have ov := (read.ordered_overlap run cx change.newCurrent lt early).1
  have ord := read.order
  intro i hi
  apply Eq.symm
  apply change.same
  by_cases small : M.stop ≤ l
  · unfold Span.stop at small;omega
  have bound := change.newSide.bound cx
    (read.restrict (a := max M.start l) (b := min M.stop d) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  unfold Span.stop at *
  omega

theorem pay (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (old : Bar (nextRoots T hn) X r K)
    (early : K.start < J.start) (same : K.start=M.start)
    (gain : M.width < K.width+21*r) (full : SamePrefix Y X (M.start+r))
    (h : Marked (nextRoots T hn) Y r M (j+20)) (big : 47 ≤ j) :
    Marked (nextRoots T hn) X r K j := by
  have low := h.width
  rw [Nat.add_mul] at low
  have := Nat.mul_le_mul_right r big
  exact h.pay_front old (ed.bars sel hn).2 lt same.symm full
    (ed.gain_left sel old bar early same (by omega)).le

theorem fixed (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) X a I)
    (old : Bar (nextRoots T hn) X r K) (nw : Bar (nextRoots T hn) Y r M)
    (left : K.start < I.start) (right : I.start < J.start)
    (room : 21*a+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) X a I 30) (same : K.start = M.start)
    (full : SamePrefix Y X (M.start+r))
    (h : Marked (nextRoots T hn) Y r M j) : Marked (nextRoots T hn) X r K j := by
  have bar := (Corner.prefix_far ed sel old guard left right room).1
  have eq := (bar.inject nw same).1
  exact h.copy_front old same.symm full (by have := nw.1;omega) (by rw [eq])

end

private theorem adj (hi : On N i) (fresh : i ∉ s) :
    adjacent N (insert i s) j = adjacent N s j + (if i = j ∨ i = j+1 then 1 else 0) := by
  by_cases a : i = j
  · subst i
    simp [adjacent,sideCount,fresh,hi]
    omega
  by_cases b : i = j+1
  · subst i
    simp [adjacent,sideCount,fresh,hi]
  · simp [adjacent,sideCount,a,Ne.symm a,b,Ne.symm b]

def Absent (F : Roots (Fin m × Bool)) (N : ℕ) (s : Finset ℕ) (A : Config m) : Prop :=
  ∀ {j r M}, Gap N A j M → ¬Marked F A.w r M (50+20*adjacent N s j)

theorem next (h : Absent (nextRoots T hn) N s A)
    (va : Valid227 T hn N p s A) (vb : Valid227 T hn N p (insert i s) B)
    (e : Step T D hn N p i A B) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (fresh : i ∉ s) : Absent (nextRoots T hn) N (insert i s) B := by
  intro j r M gap rich
  have bar := rich.bar (by omega)
  have big : 47*r ≤ M.width := (Nat.mul_le_mul_right _ (by omega : 47 ≤ 50+20*adjacent N (insert i s) j)).trans rich.width
  rcases lt_or_ge j i with ji|ij
  · have lt := gap.right i hi ji
    obtain ⟨K,old,same,early,gain,full⟩ := pull sel e.side bar lt big
    have before := old_gap_left va.toOrdered e hi gap ji same early
    apply h (r:=r) before
    rw [adj hi fresh] at rich
    by_cases near : i = j+1
    · rw [ite_eq_left (Or.inr near),Nat.mul_add,Nat.mul_one,←Nat.add_assoc] at rich
      exact pay sel e.side bar lt old early same gain full rich (by omega)
    rw [ite_eq_right (by omega : ¬(i=j ∨ i=j+1)),Nat.add_zero] at rich
    have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
    exact fixed sel e.side (va.bar _ hj) old bar
      (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
      (va.reserve.right_guard va.toOrdered hj hi fresh (by have := hj.1;omega)) same full rich
  · have right := (reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij)
    obtain ⟨L,back,same,early,gain,full⟩ :=
      pull sel (e.side.mirror sel) (bar.mirror sel) right big
    let K := L.reflect A.w.length
    have old : Bar (nextRoots T hn) A.w r K := by
      have rev := back.mirror sel
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect A.w.length = L := by
      have bound := back.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have before := old_gap_right va.toOrdered vb.toOrdered e hi gap ij old bar (by rw [rev];exact same)
      (by rw [rev];exact early)
    apply h (r:=r) before
    apply unmirror old (by omega)
    rw [rev]
    have z := rich.mirror (by omega) (bar.mirror sel)
    rw [adj hi fresh] at z
    by_cases near : i = j
    · rw [ite_eq_left (Or.inl near),Nat.mul_add,Nat.mul_one,←Nat.add_assoc] at z
      exact pay sel (e.side.mirror sel) (bar.mirror sel) right back early same gain full z (by omega)
    rw [ite_eq_right (by omega : ¬(i=j ∨ i=j+1)),Nat.add_zero] at z
    have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
    have first := (reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
    rw [rev] at first
    have second := (reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
      (va.lt _ _ hi hj (Nat.lt_succ_self _))
    exact fixed (K:=L) (M:=M.reflect B.w.length) sel (e.side.mirror sel)
      ((va.bar _ hj).mirror sel)
      back (bar.mirror sel) first second (by
        rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
        exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
          (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same full z

theorem reach (h : Reach227 T D hn N p O s A) (sel : D.Rel = Selection.nextRel T k)
    (initial : Absent (nextRoots T hn) N ∅ O) :
    Absent (nextRoots T hn) N s A := by
  induction h with
  | base _ => exact initial
  | turn past hi fresh va step ih => exact next ih past.valid va step sel hi fresh

end Marked
end Burnside253.Paths.Track
