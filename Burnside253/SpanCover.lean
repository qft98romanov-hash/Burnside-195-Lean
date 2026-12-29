-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SpanRun
import Burnside253.Carry
import Burnside253.Square

/-!
Coverage through one or two turns. A long reading other than the
turned image pulls back to the input with a loss below 21 periods.
Reflecting the configuration treats the opposite flank without
constructing an inverse turn.
-/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Wd m} {I J I' J' M : Span} {F : Roots (Fin m × Bool)}
    {a b u : Label m} {v : Vertex m} {hn : 1 ≤ n}

def Full (F : Roots (Fin m × Bool)) (A : Wd m) (p q : ℕ) (I J : Span) (t : ℕ) : Prop :=
  ∀ {r : ℕ} {M : Span}, Bar F A r M → t*r < M.width →
    (M = I ∧ r = p) ∨ (M = J ∧ r = q)

theorem Full.first (two : Marks.all F.family A = [a,b]) :
    Full F A a.line.p b.line.p (span a) (span b) 52 := by
  intro r M bar big
  obtain ⟨z,hz,hp,eq⟩ := bar.hit big.le
  rw [two,List.mem_cons,List.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact .inl ⟨eq,hp.symm⟩
  · exact .inr ⟨eq,hp.symm⟩

theorem Full.mono {s : ℕ} (h : Full F A p q I J t) (le : t ≤ s) :
    Full F A p q I J s :=
  fun {_ _} bar big => h bar (lt_of_le_of_lt (Nat.mul_le_mul_right _ le) big)

theorem marked_bar (hu : u ∈ Marks.all F.family A) :
    Bar F A u.line.p (span u) := by
  have g := Marks.mem_iff.mp hu
  have wd := g.bounds.2.2
  have stop : (span u).stop = u.stop := by
    have := g.run.order
    simp only [span,Span.stop,Marks.Mark.width]; omega
  refine Bar.of_long (by change 11*u.line.p ≤ u.width;omega) g.current rfl ?_
  rw [stop]; exact g.run

theorem Full.covers (h : Full F v.word a.line.p b.line.p v.left v.right 95)
    (hu : u ∈ Marks.all F.family v.word) (long : 95*u.line.p < u.width) : Covers a b v u := by
  rcases h (marked_bar hu) long with ⟨eq,per⟩|⟨eq,per⟩
  · exact .inl ⟨eq.symm,per.symm⟩
  · exact .inr ⟨eq.symm,per.symm⟩

theorem Full.mirror (h : Full (nextRoots T hn) A p q I J t)
    (sel : D.Rel = Selection.nextRel T k) :
    Full (nextRoots T hn) (invRev A) q p (J.reflect A.length) (I.reflect A.length) t := by
  intro r M bar big
  have bound := bar.bound
  have back := bar.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  rw [FreeGroup.invRev_length] at bound
  rcases h back big with ⟨eq,per⟩|⟨eq,per⟩
  · exact .inr ⟨by rw [← eq,Span.refl_twice bound],per⟩
  · exact .inl ⟨by rw [← eq,Span.refl_twice bound],per⟩

/-- Pull back an output run lying strictly to the left of the new
image. Its absolute start is unchanged, even if its length changes. -/
theorem Side.pullLeft (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (bar : Bar (nextRoots T hn) B r M) (lt : M.start < J'.start)
    (ge : 52 ≤ t) (big : (t+21)*r < M.width) :
    ∃ K, Bar (nextRoots T hn) A r K ∧ t*r < K.width ∧ K.start = M.start ∧ K.start < J.start := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,c,d,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  have large := ready.large
  have low := Nat.mul_le_mul_right x.p ge
  rw [Nat.add_mul] at big
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  obtain ⟨e,old,lo,_,stay,_,cost⟩ := change.pull_closed read cx (by omega) early
    (by unfold Span.stop;omega) run hc hd
    (fun r low high => (Closed.of_maxOcc (nextRoots_ctx T D hn sel) ready.maximal cx r low high).1)
  refine ⟨⟨M.start,e-M.start⟩,Bar.of_long ?_ cx rfl ?_,?_,rfl,by exact lo.trans_eq st.symm⟩
  · dsimp only;omega
  · have stop : (⟨M.start,e-M.start⟩ : Span).stop = e := by unfold Span.stop;dsimp;omega
    rw [stop]; exact old
  · unfold Span.stop at cost
    dsimp only;omega


/-- If the rightmost input image is turned, there can be no output
run above the increased threshold strictly to its right. -/
theorem Full.no_right (h : Full (nextRoots T hn) A p q I J t)
    (sel : D.Rel = Selection.nextRel T k) (ed : Side T D q A B J J')
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start) (ge : 52 ≤ t)
    (bar : Bar (nextRoots T hn) B r M) (big : (t+21)*r < M.width)
    (later : J'.start < M.start) : False := by
  obtain ⟨src,dst⟩ := ed.bars sel hn
  have earlier := old.order src lt
  have after := dst.order bar later
  have bound := bar.bound
  have rev : (M.reflect B.length).start < (J'.reflect B.length).start := by
    simp only [Span.reflect];omega
  obtain ⟨K,bk,bigk,_,low⟩ :=
    (ed.mirror sel).pullLeft sel (bar.mirror sel) rev ge big
  rcases h.mirror sel bk bigk with ⟨eq,_⟩|⟨eq,_⟩
  · rw [eq] at low
    exact Nat.lt_irrefl _ low
  · rw [eq] at low
    simp only [Span.reflect] at low
    omega

/-- A turn of the second image raises the coverage threshold by 21.
The left image is identified from its start, without any assumed
agreement of the two lists of maximal occurrences. -/
theorem Full.nextRight (h : Full (nextRoots T hn) A p q I J t)
    (sel : D.Rel = Selection.nextRel T k) (ed : Side T D q A B J J')
    (old : Bar (nextRoots T hn) A p I) (nw : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (st : I.start = I'.start) (ge : 52 ≤ t) :
    Full (nextRoots T hn) B p q I' J' (t+21) := by
  intro r M bar big
  rcases lt_trichotomy M.start J'.start with left|eq|right
  · obtain ⟨K,bk,bigk,start,low⟩ := ed.pullLeft sel bar left ge big
    rcases h bk bigk with ⟨eq,_⟩|⟨eq,_⟩
    · exact .inl (bar.inject nw (start.symm.trans ((congrArg Span.start eq).trans st)))
    · rw [eq] at low
      exact (Nat.lt_irrefl _ low).elim
  · exact .inr (bar.inject (ed.bars sel hn).2 eq)
  · exact (h.no_right sel ed old lt ge bar big right).elim

/-- The symmetric step uses the distance to the right end of the
word as the invariant start in the reversed picture. -/
theorem Full.nextLeft (h : Full (nextRoots T hn) A p q I J t)
    (sel : D.Rel = Selection.nextRel T k) (ed : Side T D p A B I I')
    (old : Bar (nextRoots T hn) A q J) (nw : Bar (nextRoots T hn) B q J')
    (lt : I.start < J.start) (st : A.length-J.stop = B.length-J'.stop) (ge : 52 ≤ t) :
    Full (nextRoots T hn) B p q I' J' (t+21) := by
  obtain ⟨src,dst⟩ := ed.bars sel hn
  have order := src.order old lt
  have bound := old.bound
  have rev : (J.reflect A.length).start < (I.reflect A.length).start := by
    simp only [Span.reflect];omega
  have back : Full (nextRoots T hn) (invRev B) q p
      (J'.reflect B.length) (I'.reflect B.length) (t+21) :=
    Full.nextRight (h.mirror sel) sel (ed.mirror sel)
      (old.mirror sel) (nw.mirror sel) rev st ge
  have result : Full (nextRoots T hn) (invRev (invRev B)) p q
      ((I'.reflect B.length).reflect (invRev B).length)
      ((J'.reflect B.length).reflect (invRev B).length) (t+21) := back.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice dst.bound,
    Span.refl_twice nw.bound] at result
  exact @result

end Burnside253.Paths.Square

