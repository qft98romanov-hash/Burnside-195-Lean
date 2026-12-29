-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackInitial
import Burnside253.MarkMirror
import Burnside253.CreditLabel

/-!
Initial bounds for a flexible word. The exceptional credit is a
one-ended condition, so it can be applied after reflection and to
any choice of the next-rank data with the prescribed relator list.
-/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Burnside253.Step (withRoots)

variable {m n k N i j u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {D E : RankData m} {hn : 1 ≤ n} {I J : Span} {X Y : Wd m}
  {O : Config m} {p : ℕ → ℕ}

private theorem moveMax {L U R : Wd m} (rel : D.Rel = E.Rel)
    (h : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R) :
    ((setData T E).toTower.ctxS (k+1) 10).MaxOcc L U R := by
  have e : ((setData T D).toTower.ctxS (k+1) 10).Root =
      ((setData T E).toTower.ctxS (k+1) 10).Root := by
    change {a | (List.replicate n a).flatten ∈ (setData T D).Rel (k+1)} =
      {a | (List.replicate n a).flatten ∈ (setData T E).Rel (k+1)}
    rw [setData_rel_succ, setData_rel_succ,rel]
  unfold RankCtx.MaxOcc RankCtx.IsFrac at *
  rw [e] at h
  exact h

private theorem moveSide (rel : D.Rel = E.Rel) (h : Square.Side T D u X Y I J) :
    Square.Side T E u X Y I J := by
  obtain ⟨L,U,R,a,S,A,G,B,r,⟨maxi,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,ex,ey,eg⟩,rest⟩ := h
  refine ⟨L,U,R,a,S,A,G,B,⟨r.can,r.root,moveMax rel r.maximal,r.eq,r.large,r.room⟩,
    ⟨moveMax rel maxi,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,?_,ex,ey,eg⟩,rest⟩
  have can : ((setData T D).toTower.ctxS (k+1) 10).can =
      ((setData T E).toTower.ctxS (k+1) 10).can :=
    (setData_can_of_le T D le_rfl).trans (setData_can_of_le T E le_rfl).symm
  have tri : ((setData T D).toTower.ctxS (k+1) 10).Tri =
      ((setData T E).toTower.ctxS (k+1) 10).Tri :=
    ((setData_extends T D).tri_eq (i:=k) (by omega)).trans
      ((setData_extends T E).tri_eq (i:=k) (by omega)).symm
  exact ⟨cut.hL,cut.hR,cut.hv,by rw [←can];exact cut.hres,cut.hne,
    by rw [←tri];exact cut.triD,by rw [←tri];exact cut.triE⟩

theorem FirstCredit.of_rel {e : ℕ} (h : FirstCredit T D X u i e) (rel : E.Rel = D.Rel) :
    FirstCredit T E X u i e :=
  fun side start keep => h (moveSide rel side) start keep

theorem Qualified.upper (q : Qualified T hn X u I) : I.width+65*u ≤ n*u := by
  rcases q with lo|permit|permit
  · omega
  · exact permit.1
  · exact permit.1

theorem Qualified.long (q : Qualified T hn X u I) (long : ¬ HasShortGate T) :
    I.width+72*u ≤ n*u := by
  rcases q with lo|permit|permit
  · exact lo
  · exact (long permit.2.1).elim
  · exact (long permit.2.1).elim

theorem Qualified.turn (q : Qualified T hn X u I) (sel : D.Rel = Selection.nextRel T k)
    (side : Square.Side T D u X Y I J) : 51*u+2 ≤ J.width := by
  rcases q with lo|permit|permit
  · have := (side.cost sel).1
    omega
  · have := (FirstCredit.of_rel (E:=D) (D:=withRoots T) permit.2.2.2 sel) side rfl rfl
    omega
  · have := (FirstCredit.of_rel (E:=D) (D:=withRoots T) permit.2.2.2 sel) (side.mirror sel) rfl rfl
    simp only [Span.width_reflect] at this
    omega

theorem Flexible.inv (h : Flexible T hn X) : Flexible T hn (invRev X) := by
  refine ⟨T.invRev_mem_can le_rfl h.1,?_⟩
  intro u I bar big
  have back := bar.mirror (D:=withRoots T) rfl
  rw [FreeGroup.invRev_invRev] at back
  rcases h.2 back big with lo|permit|permit
  · exact .inl lo
  · exact .inr (.inr (by rw [FreeGroup.invRev_invRev]; exact permit))
  · rw [← (show (invRev X).length = X.length from FreeGroup.invRev_length), Span.refl_twice bar.bound] at permit
    exact .inr (.inl permit)

theorem Flexible.of_strip (lb : 144 ≤ n) (h : Strip T (withRoots T) (n-144) X) :
    Flexible T (Nat.le_trans (by decide : 1 ≤ 144) lb) X := by
  refine ⟨h.1,?_⟩
  intro u I bar big
  obtain ⟨a,ha,per,rfl⟩ := bar.hit big
  have fit : Fits (nextRoots T (by omega)).set (n+(n-144)) X := by
    rw [nextRoots_eq T (withRoots T) (by omega) rfl]
    exact h.2
  have cap := Marks.mark_fit fit ha
  rw [per,Nat.add_mul,Nat.sub_mul] at cap
  have := Nat.mul_le_mul_right u lb
  exact .inl (show a.width + 72*u ≤ n*u by omega)

theorem rich_mirror (reg : Square.Rich (nextRoots T hn) X u I) :
    Square.Rich (nextRoots T hn) (invRev X) u (I.reflect X.length) := by
  obtain ⟨a,ha,pa,rfl⟩ := reg.hit
  obtain ⟨b,hb,opp⟩ := Marks.exists_mirror (nextRoots_ctx T (withRoots T) hn rfl) (Marks.next_closed T hn) ha
  have eq : (Span.mk a.start a.width).reflect X.length = Square.span b := by
    refine Span.eq ?_ opp.width.symm
    have := (Marks.mem_iff.mp ha).run.order
    have := opp.1
    simp only [Span.reflect,Span.stop,Marks.Mark.width,Square.span]
    omega
  rw [eq,←pa,←opp.2.2]
  exact ordered_rich hb

theorem Flexible.qualified (h : Flexible T hn O.w) (lb : 144 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (ord : Ordered (nextRoots T hn) N p O) (i : ℕ) (hi : On N i) :
    Qualified T hn O.w (p i) (O.s i) := by
  by_cases big : 52*p i ≤ (O.s i).width
  · exact h.2 (ord.bar i hi) big
  have := Nat.mul_le_mul_right (p i) lb
  left
  omega

theorem Flexible.future (h : Flexible T hn O.w) (lb : 144 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (ord : Ordered (nextRoots T hn) N p O) : Future T hn N p ∅ O (fun _ => 0) := by
  intro D sel i B hi _ step _
  have := (h.qualified lb ix ord i hi).turn sel step.side
  omega

private theorem mirrorAsc (ord : Ordered (nextRoots T hn) N p O)
    (hi : On N i) (hj : On N j) (lt : i < j) :
    ((O.s j).reflect O.w.length).start < ((O.s i).reflect O.w.length).start := by
  have h := (ord.bar _ hi).order (ord.bar _ hj) (ord.lt _ _ hi hj lt)
  have := (ord.bar _ hj).bound
  simp only [Span.reflect]
  omega

theorem Qualified.small (q : Qualified T hn O.w (p i) (O.s i))
    (ix : Index (nextRoots T hn) N p O) (ord : Ordered (nextRoots T hn) N p O)
    (hi : On N i) (bad : ¬ (O.s i).width+72*p i ≤ n*p i) :
    HasSmall N p i := by
  rcases q with lo|permit|permit
  · exact (bad lo).elim
  · obtain ⟨u,K,bar,big,small,before,guard,prev⟩ := permit.2.2.1
    obtain ⟨j,hj,rfl,per⟩ := ix.essential big (guard.essential bar.pos prev)
    have lt : j < i := by
      rcases lt_trichotomy j i with h|rfl|h
      · exact h
      · exact (lt_irrefl _ before).elim
      · exact (not_lt_of_ge (ord.lt _ _ hi hj h).le before).elim
    have eq : j = i-1 := by
      by_contra ne
      have next : On N (j+1) := by unfold On at *; omega
      exact prev _ _ (ord.bar _ next) (ix.rich next)
        (ord.lt _ _ hj next (by omega)) (ord.lt _ _ next hi (by omega))
    exact .inl (eq ▸ And.intro hj (per.le.trans small))
  · obtain ⟨u,K,bar,big,small,before,guard,prev⟩ := permit.2.2.1
    have back := bar.mirror (D:=withRoots T) rfl
    rw [FreeGroup.invRev_invRev] at back
    have bm := rich_mirror big
    rw [FreeGroup.invRev_invRev] at bm
    have force := (guard.essential bar.pos prev).mirror bar
    rw [FreeGroup.invRev_invRev] at force
    obtain ⟨j,hj,sp,per⟩ := ix.essential bm force
    have eq : (O.s j).reflect O.w.length = K := by
      rw [sp,← (show (invRev O.w).length = O.w.length from FreeGroup.invRev_length),
        Span.refl_twice bar.bound]
    rw [← eq] at before
    have lt : i < j := by
      rcases lt_trichotomy i j with h|rfl|h
      · exact h
      · exact (lt_irrefl _ before).elim
      · exact (not_lt_of_ge (mirrorAsc ord hj hi h).le before).elim
    have adj : j = i+1 := by
      by_contra ne
      have next : On N (i+1) := by unfold On at *; omega
      have mb := (ord.bar _ next).mirror (D:=withRoots T) rfl
      exact prev _ _ mb (rich_mirror (ix.rich next))
        (by rw [← eq];exact mirrorAsc ord next hj (by omega)) (mirrorAsc ord hi next (by omega))
    exact .inr (adj ▸ And.intro hj (per.le.trans small))

end Burnside253.Paths.Track
