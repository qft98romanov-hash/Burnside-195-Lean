-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerSquare

/-! Propagation of the 95-period gap bound. The actual contact replaces
the uniform 32-period shield used at larger exponents. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span)
open FreeGroup (invRev)

variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {s : Finset ℕ} {F : Roots (Fin m × Bool)}
    {A B O : Config m} {M K : Span}

section Geometry
variable {X Y : Wd m} {I J J' : Span} {a b : ℕ}

private theorem reflect_lt (h : Bar F X a I) (g : Bar F X b J) :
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

/-- Pull a 52-period run from the left flank back through one change.
The input run is still a Bar, even when it is not an input mark. -/
private theorem pull_front (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (big : 51*r ≤ M.width) :
    ∃ K, Bar (nextRoots T hn) X r K ∧ K.start = M.start ∧ K.start < J.start ∧
      M.width < K.width + 21*r := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  have large := ready.large
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  obtain ⟨f,old,lo,_,stay,eqPart,_,cost⟩ := change.pull_strict (r:=30) (by decide) read cx (by omega) early
    (by unfold Span.stop;omega) run hc
    (.inr (fun r low high => (Closed.of_maxOcc (nextRoots_ctx T D hn sel) ready.maximal cx r low high).1))
  have := x.pos
  refine ⟨⟨M.start,f-M.start⟩,Bar.of_long ?_ cx rfl ?_,rfl,lo.trans_eq st.symm,?_⟩
  · dsimp only;omega
  · have stop : (⟨M.start,f-M.start⟩ : Span).stop = f := by unfold Span.stop;dsimp;omega
    rw [stop]; exact old
  · unfold Span.stop at cost eqPart
    dsimp only;omega

private theorem protected_front (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) X a I)
    (old : Bar (nextRoots T hn) X r K) (nw : Bar (nextRoots T hn) Y r M)
    (left : K.start < I.start) (right : I.start < J.start)
    (room : 21*a+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) X a I 30) (same : K.start = M.start) : K.width = M.width := by
  have bar := (Corner.prefix_far ed sel old guard left right room).1
  exact congrArg Span.width (bar.inject nw same).1

end Geometry


private theorem old_gap_left (va : Valid227 T hn N p s A)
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

private theorem old_gap_right (va : Valid227 T hn N p s A)
    (vb : Valid227 T hn N p (insert i s) B) (e : Step T D hn N p i A B) (hi : On N i)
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

private theorem adjacent_insert (hi : On N i) (fresh : i ∉ s) :
    adjacent N (insert i s) j = adjacent N s j + (if i = j ∨ i = j+1 then 1 else 0) := by
  by_cases a : i = j
  · subst i
    simp [adjacent,sideCount,fresh,hi]
    omega
  by_cases b : i = j+1
  · subst i
    simp [adjacent,sideCount,fresh,hi]
  · simp [adjacent,sideCount,a,Ne.symm a,b,Ne.symm b]

private theorem charged (hi : On N i) (fresh : i ∉ s)
    (h : K.width ≤ (51 + 21 * adjacent N s j) * r)
    (gain : M.width < K.width + 21*r)
    (fixed : i ≠ j → i ≠ j+1 → K.width = M.width) :
    M.width ≤ (51 + 21 * adjacent N (insert i s) j) * r := by
  rw [adjacent_insert hi fresh]
  split
  · rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,Nat.add_mul]
    omega
  · next miss =>
    rw [Nat.add_zero,← fixed (fun a => miss (.inl a)) (fun a => miss (.inr a))]
    exact h

/-- An unturned site can change the estimate only in one of its two
adjacent gaps. The argument for the opposite direction uses reflected
coordinates but leaves the original list indices unchanged. -/
theorem Coverage.next227 (h : Coverage (nextRoots T hn) N s A)
    (va : Valid227 T hn N p s A) (vb : Valid227 T hn N p (insert i s) B)
    (e : Step T D hn N p i A B) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (fresh : i ∉ s) : Coverage (nextRoots T hn) N (insert i s) B := by
  constructor
  intro j r M bar gap
  by_cases big : 51*r ≤ M.width
  case neg =>
    exact (le_of_not_ge big).trans (Nat.mul_le_mul_right _ (by omega))
  rcases lt_or_ge j i with ji|ij
  · obtain ⟨K,old,same,early,gain⟩ := pull_front sel e.side bar (gap.right i hi ji) big
    have before := old_gap_left va e hi gap ji same early
    apply charged hi fresh (h.tight old before) gain
    intro _ far
    have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
    exact protected_front sel e.side (va.bar _ hj) old bar
      (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
      (va.reserve.right_guard va.toOrdered hj hi fresh (by have := hj.1;omega)) same
  · have right := (reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij)
    obtain ⟨L,back,same,early,gain⟩ :=
      pull_front sel (e.side.mirror sel) (bar.mirror sel) right big
    let K := L.reflect A.w.length
    have old : Bar (nextRoots T hn) A.w r K := by
      have rev := back.mirror sel
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect A.w.length = L := by
      have bound := back.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have before := old_gap_right va vb e hi gap ij old bar (by rw [rev];exact same)
      (by rw [rev];exact early)
    apply charged hi fresh (h.tight old before) gain
    intro far _
    have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
    have first := (reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
    rw [rev] at first
    have second := (reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
      (va.lt _ _ hi hj (Nat.lt_succ_self _))
    exact protected_front (K:=L) (M:=M.reflect B.w.length) sel (e.side.mirror sel)
      ((va.bar _ hj).mirror sel)
      back (bar.mirror sel) first second (by
        rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
        exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
          (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same

theorem Reach227.coverage (h : Reach227 T D hn N p O s A) (sel : D.Rel = Selection.nextRel T k)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Coverage (nextRoots T hn) N s A := by
  induction h with
  | base _ => exact initial
  | turn past hi fresh va step ih => exact ih.next227 past.valid va step sel hi fresh

end Burnside253.Paths.Track
