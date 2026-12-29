-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgePanel

/-! Every bit used by the minimax sweep is present in the full list
after adjoining a letter. The extreme changed bit starts above 77,
and all earlier changes have a later marked witness. -/
namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix target)
open Square (Bar Span)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {i j q : ℕ} {X Y U V L : Wd m} {I : Span} {F : Roots (Fin m × Bool)}

theorem post_bar (h : Bar F (L++U) q I) (big : 52*q ≤ I.width)
    (hu : Fits F.set 20 U)
    (away : 63*q ≤ I.width ∨ ∃ J r, Bar F (L++U) r J ∧ I.start < J.start ∧ 52*r ≤ J.width)
    (V : Wd m) :
    ∃ K, Bar F (L++V) q K ∧ 52*q ≤ K.width ∧ I.start = K.start ∧
      (L++U).take (I.start+10*q) = (L++V).take (K.start+10*q) := by
  have cut : I.start + 52*q ≤ L.length := by
    by_cases early : I.stop < L.length
    · unfold Span.stop at early; omega
    rcases away with hi|⟨J,r,g,lt,lg⟩
    · obtain ⟨_,x,hx,rfl,run⟩ := h
      have b := tail_bound (P:=L) hu _ _ _ hx run
      have := x.pos
      unfold Span.stop at b
      omega
    · obtain ⟨u,hu',pu,eu⟩ := h.hit big
      obtain ⟨v,hv',pv,ev⟩ := g.hit lg
      have late : L.length ≤ v.stop := by
        have := h.order g lt
        rw [ev] at this
        simp only [Span.stop,Marks.Mark.width] at this early
        have := (Marks.mem_iff.mp hv').run.order
        omega
      have hit : v ∈ Marks.touching L.length (Marks.all F.family (L++U)) :=
        List.mem_filter.mpr ⟨hv',by simpa using late⟩
      have a := (Marks.reach hu hit).2.1
      rw [eu,ev] at lt
      have e := ((Marks.mem_iff.mp hu').overlap (Marks.mem_iff.mp hv') lt).2
      rw [eu] at early
      simp only [Span.stop,Marks.Mark.width] at early
      have := (Marks.mem_iff.mp hu').run.order
      omega
  obtain ⟨_,x,hx,rfl,run⟩ := h
  have same : SamePrefix (L++U) (L++V) L.length := by
    intro j hj
    rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
  have cp := (run.restrict le_rfl (by omega : I.start ≤ I.start+52*x.p)
    (by unfold Span.stop;omega)).copy same cut (by simp)
  obtain ⟨a,b,lo,hi,t⟩ := Windows.maximal cp
  have st : a = I.start := by
    by_contra! bad
    have ne := x.pos
    have e := t.at_pos (I.start-1) (by omega) (by omega)
    rw [← same _ (by omega)] at e
    exact run.left _ (by omega) e
  subst a
  refine ⟨⟨I.start,b-I.start⟩,Bar.of_long (by dsimp;omega) hx rfl ?_,by dsimp;omega,rfl,?_⟩
  · simp only [Span.stop,Nat.add_sub_cancel' (show I.start ≤ b by omega)]
    exact t
  · dsimp
    rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]

namespace Panel
variable (P : Panel T D) {x : State}

theorem mark (x : State) (hi : live P.A i) :
    Bar (nextRoots T (by have := P.lb;omega)) (P.w x) (P.p i) (P.b x i) :=
  (P.g.valid x).bar i (P.h.isOn.mp hi)

theorem find (h : Bar (nextRoots T (by have := P.lb;omega)) (P.w zero) q I)
    (big : 52*q ≤ I.width) : ∃ i, live P.A i ∧ P.b zero i = I ∧ P.p i = q := by
  rw [P.start] at h
  obtain ⟨u,hu,per,e⟩ := h.hit big
  obtain ⟨j,on,start,p⟩ := P.ix.covers _ hu (.inl (by
    rw [Anchors.Full,per]
    change I = Square.span u at e
    rw [←e]
    exact Marked.of_long h (by omega)))
  exact ⟨j,P.h.isOn.mpr on,by unfold b;rw [P.g.start,start,e];rfl,p.trans per⟩

theorem support (hi : live P.A i) (ne : x i ≠ Sweep.target P.A x i) :
    56 * P.p i ≤ (P.b x i).width ∧
    (63 * P.p i ≤ (P.b x i).width ∨ x (i+1) ≠ Sweep.target P.A x (i+1)) := by
  have hn : (195:ℤ) ≤ n := by exact_mod_cast P.lb
  have low := Sweep.target_step P.sheet.good x i hi ne
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (P.p i))
  have lenx := P.h.length_at hi x
  have aux := (P.sheet.good.table i hi true).col (x (i-1)) (x i)
    (Sweep.target P.A x (i+1)) (x (i+1))
  rw [Sweep.mix_here,sub_mul] at low
  unfold len at lenx
  change 56 * P.p i ≤ ((P.g.v x).s i).width ∧
    (63 * P.p i ≤ ((P.g.v x).s i).width ∨ _)
  rw [← (show (site P.A i true).p = P.p i from P.h.period i hi)] at bound ⊢
  constructor
  · omega
  · by_cases h : x (i+1) = Sweep.target P.A x (i+1)
    · rw [← h] at low
      left;omega
    · exact .inr h

theorem post_find (Q : Panel T D) (z : Fin m × Bool) (eq : T.can k (P.w x++[z]) = Q.w zero)
    (hi : live P.A i) (ne : x i ≠ Sweep.target P.A x i) :
    ∃ j, live Q.A j ∧ 52 * Q.p j ≤ (Q.b zero j).width ∧ P.p i = Q.p j ∧ P.s x i = Q.s zero j ∧
      (P.w x).take (P.s x i+10*P.p i) = (Q.w zero).take (Q.s zero j + 10*Q.p j) := by
  have hn := P.lb
  obtain ⟨L,U,V,e,e',u,_⟩ := tails T D (by omega) P.g.rules.selected (P.sheet.can x) z
  rw [eq] at e'
  rw [← nextRoots_eq T D (by omega) P.g.rules.selected] at u
  have h := P.mark x hi
  rw [e] at h
  obtain ⟨lo,t⟩ := P.support hi ne
  have alt : 63 * P.p i ≤ (P.b x i).width ∨
      ∃ J r, Bar (nextRoots T (by omega)) (L++U) r J ∧ (P.b x i).start < J.start ∧ 52*r ≤ J.width := by
    rcases t with t|t
    · exact .inl t
    have hj : live P.A (i+1) := by_contra fun no => t (Sweep.target_out _ _ _ no)
    have b := P.mark x hj
    rw [e] at b
    have c := (P.support hj t).1
    exact .inr ⟨_,_,b,(P.g.valid x).lt _ _ (P.h.isOn.mp hi) (P.h.isOn.mp hj) (by omega),by omega⟩
  obtain ⟨K,m,big,st,pre⟩ := post_bar h (by omega) u alt V
  rw [← e'] at m
  obtain ⟨j,hj,ej,pj⟩ := Q.find m big
  refine ⟨j,hj,by rw [pj,ej];exact big,pj.symm,?_,?_⟩
  · unfold s;rw [ej];exact st
  · unfold s;rw [e,e',pj,ej];exact pre

end Panel
end Burnside253.Paths.Bridge
