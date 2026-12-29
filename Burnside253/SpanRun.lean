-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SquareBase
import Burnside253.Closed
import Burnside253.ReverseEdge

/-! Intervals with an actual active run, including those shorter than
the 52-period threshold at which an input mark is recorded. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Wd m} {I J K M : Span} {F : Roots (Fin m × Bool)}

@[simp] theorem Span.width_reflect (I : Span) (N : ℕ) : (I.reflect N).width = I.width := rfl

theorem Span.eq (st : I.start = J.start) (wd : I.width = J.width) : I = J := by
  cases I; cases J; simp_all

theorem Span.refl_twice {N : ℕ} (h : I.stop ≤ N) : (I.reflect N).reflect N = I := by
  refine Span.eq ?_ rfl
  simp only [Span.reflect,Span.stop] at *
  omega

theorem Span.end_refl {N : ℕ} (h : I.stop ≤ N) : (I.reflect N).stop = N-I.start := by
  simp only [Span.reflect,Span.stop] at *
  omega

def Bar (F : Roots (Fin m × Bool)) (A : Wd m) (p : ℕ) (I : Span) : Prop :=
  (10*p ≤ I.width ∧ Closed F A I.start I.stop) ∧
  ∃ x, F.family.current x ∧ x.p = p ∧ Run A x I.start I.stop

theorem Bar.large (h : Bar F A p I) : 10*p ≤ I.width := h.1.1
theorem Bar.protected (h : Bar F A p I) : Closed F A I.start I.stop := h.1.2

theorem Bar.of_long {x : Line (Fin m × Bool)} (len : 11*p ≤ I.width)
    (hx : F.family.current x) (px : x.p = p) (r : Run A x I.start I.stop) :
    Bar F A p I :=
  ⟨⟨by omega,Closed.of_long hx r (by unfold Span.stop;omega)⟩,x,hx,px,r⟩

theorem Bar.of_clean {x : Line (Fin m × Bool)} {a : ℕ} (hx : F.family.current x)
    (px : x.p = p) (r : Run A x I.start I.stop) (l : I.start ≤ a) (t : a+10*p ≤ I.stop)
    (c : x.clean a) : Bar F A p I :=
  ⟨⟨by unfold Span.stop at t;omega,Closed.of_clean hx r l (by omega) c⟩,x,hx,px,r⟩

def Rich (F : Roots (Fin m × Bool)) (A : Wd m) (p : ℕ) (I : Span) : Prop :=
  ∃ x, F.family.current x ∧ x.p=p ∧ Run A x I.start I.stop ∧ x.rich I.start I.stop

theorem Rich.hit (h : Rich F A p I) :
    ∃ u ∈ Marks.all F.family A, u.line.p = p ∧ I = ⟨u.start,u.width⟩ := by
  obtain ⟨x,cur,rfl,r,rich⟩ := h
  refine ⟨⟨x,I.start,I.stop⟩,Marks.mem_iff.mpr ⟨cur,r,rich⟩,rfl,?_⟩
  refine Span.eq rfl ?_
  simp [Marks.Mark.width,Span.stop]

theorem Rich.width (h : Rich F A p I) : 47*p ≤ I.width := by
  obtain ⟨x,_,rfl,_,a,lo,hi,_⟩ := h
  unfold Span.stop at hi
  omega

theorem Bar.rich (h : Bar F A p I) (big : 52*p ≤ I.width) : Rich F A p I := by
  obtain ⟨_,x,cur,rfl,r⟩ := h
  exact ⟨x,cur,rfl,r,x.rich_of_long (Nat.add_le_add_left big _)⟩

theorem Bar.bound (h : Bar F A p I) : I.stop ≤ A.length := by
  obtain ⟨_,x,_,_,r⟩ := h
  exact r.bound

theorem Bar.pos (h : Bar F A p I) : 0 < p := by
  obtain ⟨_,x,_,rfl,_⟩ := h
  exact x.pos

theorem Bar.hit (h : Bar F A p I) (long : 52*p ≤ I.width) :
    ∃ u ∈ Marks.all F.family A, u.line.p = p ∧ I = ⟨u.start,u.width⟩ := by
  obtain ⟨_,x,cur,rfl,r⟩ := h
  refine ⟨⟨x,I.start,I.stop⟩,Marks.mem_iff.mpr ⟨cur,r,x.rich_of_long (Nat.add_le_add_left long _)⟩,rfl,?_⟩
  refine Span.eq rfl ?_
  simp [Marks.Mark.width,Span.stop]

theorem Bar.inject (h : Bar F A p I) (g : Bar F A q J) (st : I.start = J.start) :
    I = J ∧ p = q := by
  obtain ⟨⟨l,a⟩,x,cx,rfl,r⟩ := h
  obtain ⟨⟨l',b⟩,y,cy,rfl,ry⟩ := g
  have e : I.stop = J.stop := by
    rcases le_total I.stop J.stop with le|le
    · exact (a cy ry.toReads st.ge le).2
    · exact (b cx r.toReads st.le le).2.symm
  have same : x = y := by
    by_contra ne
    have mt : Match x y I.start I.width := by simpa only [Span.stop,Nat.add_sub_cancel_left] using r.common ry.toReads le_rfl st.ge le_rfl e.le
    have := (overlap cx cy ne mt).2.1
    unfold Span.stop at e
    omega
  unfold Span.stop at e
  exact ⟨Span.eq st (by omega),by rw [same]⟩

theorem Bar.order (h : Bar F A p I) (g : Bar F A q J) (st : I.start < J.start) :
    I.stop < J.stop := by
  obtain ⟨_,x,cx,_,r⟩ := h
  by_contra! bad
  exact st.ne (g.protected cx r.toReads st.le bad).1
variable {hn : 1 ≤ n}
theorem Bar.mirror (h : Bar (nextRoots T hn) A p I) (sel : D.Rel = Selection.nextRel T k) :
    Bar (nextRoots T hn) (invRev A) p (I.reflect A.length) := by
  obtain ⟨lg,x,cx,rfl,r⟩ := h
  have eq := nextRoots_ctx T D hn sel
  obtain ⟨L,U,R,b,e,l,u,hb,per,fr,occ⟩ := split_closed eq cx r lg.2
  have ht := ((at_root sel hn).mp hb).inverse le_rfl
  obtain ⟨y,cy,py,run⟩ := run_of_maxOcc eq (reverse_occ hn sel occ)
    ((at_root sel hn).mpr ht) (fracPower_invRev fr)
  rw [FreeGroup.invRev_length,per] at py
  have cl : Closed _ _ _ _ := Closed.of_maxOcc eq (reverse_occ hn sel occ)
  have a : (I.reflect A.length).start = (invRev R).length := by
    rw [FreeGroup.invRev_length]
    simp only [Span.reflect,Span.stop,e,List.length_append,l,u];omega
  refine ⟨⟨lg.1,?_⟩,y,cy,py,?_⟩ <;>
    rw [Span.stop,a,Span.width_reflect,← u,e,FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc]
  · simpa only [Closed,FreeGroup.invRev_length] using @cl
  · simpa only [FreeGroup.invRev_length] using run

theorem Side.mirror (h : Side T D p A B I J) (sel : D.Rel = Selection.nextRel T k) :
    Side T D p (invRev A) (invRev B) (I.reflect A.length) (J.reflect B.length) := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,rfl,rfl,rfl,l,x,u,w⟩ := h
  refine ⟨_,_,_,_,_,_,_,_,t.mirror_edge sel,g.mirror_edge t.pos sel,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [List.length_rotate,FreeGroup.invRev_length,FreeGroup.invRev_append,
      List.append_assoc,List.length_append,Span.reflect,Span.stop,l,x,u,w] <;> omega

theorem Side.bars (h : Side T D p A B I J) (sel : D.Rel = Selection.nextRel T k) (hn : 1 ≤ n) :
    Bar (nextRoots T hn) A p I ∧ Bar (nextRoots T hn) B p J := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,rfl,rfl,rfl,l,x,u,w⟩ := h
  obtain ⟨y,z,_,_,_,py,change,newRun,_⟩ := t.left_change_plus sel g
  refine ⟨⟨⟨by rw [u];exact t.large,?_⟩,_,change.oldCurrent,py,?_⟩,
    Bar.of_long (by rw [w];exact (t.cost sel g).2.2.1) change.newCurrent (change.lengthEq.symm.trans py) ?_⟩
  · rw [Span.stop,l,u];exact Closed.of_maxOcc (nextRoots_ctx T D hn sel) t.maximal
  · rw [Span.stop,l,u]; exact change.old
  · rw [Span.stop,x,w]; exact newRun

theorem Side.can (h : Side T D p A B I J) : B ∈ T.Can k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,g,_,_,rfl,_⟩ := h
  rw [← g.result]
  exact T.toTower.can_mem _ le_rfl _

theorem Side.cost (h : Side T D p A B I J) (sel : D.Rel = Selection.nextRel T k) :
    n*p+2 ≤ I.width+J.width+20*p ∧ I.width+J.width+2 ≤ n*p+20*p := by
  obtain ⟨_,_,_,_,_,_,_,_,t,g,rfl,_,_,_,_,u,w⟩ := h
  rw [u,w]; exact ⟨(t.cost sel g).1,(t.cost sel g).2.1⟩
theorem Bar.turn (h : Bar (nextRoots T hn) A p I) (sel : D.Rel = Selection.nextRel T k)
    (can : A ∈ T.Can k) (room : I.width+31*p ≤ n*p+2) :
    ∃ B J, Side T D p A B I J := by
  have pos := h.pos
  obtain ⟨lg,x,cx,rfl,r⟩ := h
  obtain ⟨L,U,R,b,e,l,u,hb,per,fr,occ⟩ := split_closed (nextRoots_ctx T D hn sel) cx r lg.2
  have rt := (at_root sel hn).mp hb
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot rt.prim.length_pos fr
  have pref : U <+: (List.replicate n (b.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate,per,u];omega
  obtain ⟨S,pow⟩ := pref
  have t : Ready T D L U R (b.rotate j) S :=
    ⟨e ▸ can,rt.rotate hn le_rfl j,occ,pow,by rw [List.length_rotate,per,u];exact lg.1,
      by rw [List.length_rotate,per,u];exact room⟩
  obtain ⟨X,G,Y,g⟩ := t.exists_corresponding sel
  exact ⟨_,⟨X.length,G.length⟩,_,_,_,_,_,_,_,_,t,g,by rw [List.length_rotate,per],
    e,rfl,l.symm,rfl,u.symm,rfl⟩

end Burnside253.Paths.Square
