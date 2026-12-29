-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerBars

/-! A contact measured before a turn pays for the loss of a neighbour.
This estimate applies even when that neighbour has fewer than 32 periods. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {w v : List α} {x y z : Line α}
    {s e a b l c d : ℕ}

theorem LeftChange.precise_cut (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x)
    (room : s+20*x.p+(e-a) ≤ e) :
    s+10*x.p < min e l ∧ e < min e l + 10*x.p + (e-a) := by
  have pos := x.pos
  have cut := h.oldCut
  by_cases early : e < l
  · omega
  have side := h.oldSide.bound hx
    (g.restrict (a:=max s l) (b:=min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

theorem LeftChange.precise_carry (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x)
    (room : s+20*x.p+(e-a) ≤ e) :
    ∃ f, Run v x s f ∧ s+10*x.p < f ∧ e < f+10*x.p+(e-a) ∧
      f < e+21*x.p ∧ f < d ∧ min e l ≤ f := by
  obtain ⟨part,loss⟩ := h.precise_cut g hx room
  have pos := x.pos
  have cut := h.newCut
  have bound := h.newRead.bound
  have ord := h.newRead.order
  by_cases early : e < l
  · exact ⟨e,g.copy h.same early (by omega),by omega,by omega,by omega,by omega,by omega⟩
  have keep := (g.restrict (a:=s) (b:=l) le_rfl (by omega)
    (by omega)).copy h.same le_rfl (by omega)
  have left : ∀ i, i+1 = s → v[i]? ≠ some (x.letter i) := by
    intro i hi
    rw [← h.same i (by omega)]
    exact g.left i hi
  obtain ⟨f,hf,run⟩ := extend_right keep left
  obtain ⟨stop,gain⟩ := h.new_cost run hx (by omega) hf
  exact ⟨f,run,by omega,by omega,by omega,stop,by omega⟩

theorem LeftChange.precise_shield {u : Line α} {i j : ℕ}
    (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x)
    (room : s+21*x.p+(e-a) ≤ e)
    (f : Run w u i j) (hu : S.current u)
    (hi : i < s) (hj : j < e) : j < l ∧ Run v u i j := by
  have := h.newCut
  have := h.newRead.bound
  have := h.newRead.order
  have := x.pos
  have := h.oldCut
  by_cases hle : e < l
  · exact ⟨by omega, f.copy h.same (by omega) (by omega)⟩
  have := h.oldSide.bound hx
    (g.restrict (a:=max s l) (b:=min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  have := (f.ordered_overlap g hu hx hi hj).2.1
  exact ⟨by omega, f.copy h.same (by omega) (by omega)⟩
end Burnside253.Geometry

namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Wd m} {I I' J J' : Span}

theorem Side.loss_left (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (same : I.start = I'.start) (room : 20*p + I.contact J ≤ I.width) :
    I.width < I'.width + 10*p + I.contact J := by
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,_,_,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,_⟩ := ready.left_change sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  unfold Span.contact at room ⊢
  rw [st] at room ⊢
  obtain ⟨f,run,start,loss,_,_⟩ := change.precise_carry read cx (by unfold Span.stop at *;omega)
  obtain ⟨wide,z,_,pz,rz⟩ := now
  have eq := eq_of_one (run.common rz.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl same.ge (by omega) (by unfold Span.stop;omega)) pz.symm (by omega)
  subst z
  have := x.pos
  have stop := (run.coincide rz (by omega) (by unfold Span.stop;omega)).2
  unfold Span.stop at stop loss ⊢
  omega

theorem Span.reflect_contact {w : ℕ} (fi : I.stop ≤ w) (fj : J.stop ≤ w) :
    (J.reflect w).contact (I.reflect w) = I.contact J := by
  rw [Span.contact,Span.end_refl fj]
  simp only [Span.reflect,Span.contact,Span.stop] at *
  omega

theorem Side.loss_right (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (same : A.length-I.stop = B.length-I'.stop)
    (room : 20*p + J.contact I ≤ I.width) :
    I.width < I'.width + 10*p + J.contact I := by
  have eq := Span.reflect_contact (ed.bars sel hn).1.bound old.bound
  have e := (ed.mirror sel).loss_left sel (old.mirror sel) (now.mirror sel) same
    (by rw [eq];exact room)
  rw [eq] at e
  exact e

end Burnside253.Paths.Square
