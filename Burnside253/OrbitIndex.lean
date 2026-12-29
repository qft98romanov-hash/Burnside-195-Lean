-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OrbitMax

/-! Choosing the optional endpoints of a periodic block. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

structure Loop (F : Roots (Fin m × Bool)) (W : Wd m) (l v : ℕ) : Prop extends Slide W l v where
  short : ∀ q I, Rich F W q I → I.start ≤ l+2*v → I.stop < l+4*v

theorem loop (ha : NewFree T a) (old : X.w ∈ T.Can k)
    (ex : X.w = L++ten a++R) : Loop (nextRoots T hn) X.w L.length a.length := by
  refine ⟨slide ha ex,?_⟩
  intro q I ri early
  have := raw_stop (d:=10) ha old ⟨L,R,ex.symm⟩ ex ri early (by omega)
  omega

namespace Loop
variable (w : Loop F W l v)
include w

theorem admit (ri : Rich F W q I) (it : inner l v I) (phase : Phase F W l v q I) :
    LightL F W q I ∨ LightR F W q I := by
  have pos := w.pos
  rcases le_or_gt I.start (l+2*v) with le|gt
  · have cap := w.short q I ri le
    obtain ⟨J,rj,jt,st,wd⟩ := w.next ri it (by omega)
    have size : J.stop = I.stop+v := by unfold Span.stop;omega
    obtain ⟨K,rk,kt,sk,wk⟩ := w.next rj jt (by omega)
    have ej := (phase.same st wd).core rj jt
      ⟨⟨_,_,ri,it.1,by omega⟩,⟨_,_,rk,by omega,kt.2⟩⟩
    have high : l+v < J.start := by have := it.1;omega
    have s : J.start+l = I.start+(l+v) := by omega
    right
    rcases ej with full|low
    · exact .inl (w.block.symm.marked full high (by omega) s wd)
    right
    exact w.block.symm.low_right high (by omega) s wd rj
      (fun _ _ b r => (low _ _ b r).2) ⟨_,_,rj,by omega,by omega⟩
  obtain ⟨J,rj,jt,st,wd⟩ := w.prev ri it (by omega)
  obtain ⟨K,rk,kt,sk,wk⟩ := w.prev rj jt (by omega)
  have ej := (phase.prev st wd).core rj jt
    ⟨⟨_,_,rk,kt.1,by omega⟩,⟨_,_,ri,by omega,it.2⟩⟩
  have cap : J.stop < l+(10*v-v) := by unfold inner Span.stop at *;omega
  have s : J.start+(l+v) = I.start+l := by omega
  left
  rcases ej with full|low
  · exact .inl (w.block.marked full jt.1 cap s wd.symm)
  right
  exact w.block.low_left jt.1 cap s wd.symm rj (fun _ _ b r => (low _ _ b r).1)
    ⟨_,_,rj,by omega,by omega⟩

end Loop

def Site (F : Roots (Fin m × Bool)) (p : ℕ → ℕ) (X : Config m) (N l v i : ℕ) : Prop :=
  On N i ∧ inner l v (X.s i) ∧ Phase F X.w l v (p i) (X.s i)

structure Atlas (ix : Index F N p X) (l v : ℕ) : Prop where
  loop : Loop F X.w l v
  chosen : ix.Chosen (select F X.w l v)

namespace Atlas
variable {ix : Index F N p X} (atlas : Atlas ix l v)
include atlas

theorem find (ri : Rich F X.w q I) (it : inner l v I) (phase : Phase F X.w l v q I) :
    ∃ j, Site F p X N l v j ∧ X.s j = I ∧ p j = q := by
  have allow := atlas.loop.admit ri it phase
  obtain ⟨z,m,rfl,rfl⟩ := ri.hit
  have good : Anchors.Admissible F X.w z :=
    allow.elim (fun e => (Anchors.left _ _).sound _ (Anchors.left_iff.mpr e))
      (fun e => (Anchors.right _ _).sound _ (Anchors.right_iff.mpr e))
  obtain ⟨j,on,s,w⟩ := atlas.chosen.covers _ m (.inr ⟨good,it,phase⟩)
  exact ⟨_,⟨on,by rw [s];exact it,by rw [s,w];exact phase⟩,s,w⟩

theorem exists_site (ri : Rich F X.w q I) (it : inner l v I) :
    ∃ j, Site F p X N l v j := by
  obtain ⟨r,J,rj,jt,phase⟩ := has_phase ri it
  obtain ⟨j,s,_,_⟩ := atlas.find rj jt phase
  exact ⟨_,s⟩

theorem complete (on : On N i) (it : inner l v (X.s i)) (pad : OpenAt F X.w l v (X.s i)) :
    Site F p X N l v i := by
  refine ⟨on,it,?_⟩
  obtain ⟨z,m,e,q,required|other⟩ := atlas.chosen.picked _ on
  · apply atlas.loop.spread (ix.rich on) it _ pad
    rw [e,q]
    rcases required with full|⟨low,low'⟩
    · exact .inl full
    exact merge (Anchors.left_iff.mp (.inr low)) (Anchors.right_iff.mp (.inr low'))
  rw [e,q]
  exact other.2.2

theorem next (si : Site F p X N l v i) (room : (X.s i).stop+v < l+10*v) :
    ∃ j, Site F p X N l v j ∧ (X.s j).start = (X.s i).start+v ∧
      (X.s j).width = (X.s i).width ∧ p j = p i := by
  obtain ⟨J,rj,jt,s,w⟩ := atlas.loop.next (ix.rich si.1) si.2.1 room
  obtain ⟨j,hj,e,pe⟩ := atlas.find rj jt (si.2.2.same s w)
  exact ⟨_,hj,by rw [e,s],by rw [e,w],pe⟩

theorem prev (sj : Site F p X N l v j) (room : l+v < (X.s j).start) :
    ∃ i, Site F p X N l v i ∧ (X.s j).start = (X.s i).start+v ∧
      (X.s j).width = (X.s i).width ∧ p j = p i := by
  obtain ⟨I,ri,it,s,w⟩ := atlas.loop.prev (ix.rich sj.1) sj.2.1 room
  obtain ⟨i,hi,e,pe⟩ := atlas.find ri it (sj.2.2.prev s w)
  exact ⟨_,hi,by rw [e,s],by rw [e,w],pe.symm⟩

theorem between {t u : ℕ} (st : Site F p X N l v t) (su : Site F p X N l v u)
    (lo : t < i) (hi : i < u) :
    inner l v (X.s i) ∧ OpenAt F X.w l v (X.s i) := by
  have on : On N i := ⟨st.1.1.trans lo,hi.le.trans su.1.2⟩
  have left := (ix.strict st.1 on lo).1
  obtain ⟨right,fin⟩ := ix.strict on su.1 hi
  exact ⟨⟨st.2.1.1.trans left,fin.trans su.2.1.2⟩,
    ⟨_,_,ix.rich st.1,st.2.1.1,left⟩,⟨_,_,ix.rich su.1,right,su.2.1.2⟩⟩

theorem interval (found : ∃ i, Site F p X N l v i) :
    ∃ t u, Site F p X N l v t ∧ Site F p X N l v u ∧
      (∀ i, Site F p X N l v i ↔ t ≤ i ∧ i ≤ u) ∧
      (∀ i, t < i → i < u → Essential F X.w (p i) (X.s i)) := by
  classical
  let P := Site F p X N l v
  let t := Nat.find found
  let u := Nat.findGreatest P N
  have low (i) (si : P i) : t ≤ i := Nat.find_min' found si
  have high (i) (si : P i) : i ≤ u := by
    by_contra! lt
    exact Nat.findGreatest_is_greatest (P:=P) lt si.1.2 si
  have st : P t := Nat.find_spec found
  have su : P u :=
    Nat.findGreatest_of_ne_zero (P:=P) (n:=N) rfl (st.1.1.trans_le (high _ st)).ne'
  have core (i) (l : t < i) (r : i < u) := atlas.between st su l r
  have site (i) (l : t < i) (r : i < u) : P i :=
    atlas.complete ⟨st.1.1.trans l,r.le.trans su.1.2⟩ (core _ l r).1 (core _ l r).2
  refine ⟨t,u,st,su,?_,?_⟩
  · intro i
    refine ⟨fun si => ⟨low _ si,high _ si⟩,?_⟩
    rintro ⟨l,r⟩
    rcases l.eq_or_lt with rfl|lt
    · exact st
    rcases r.eq_or_lt with rfl|gt
    · exact su
    exact site _ lt gt
  intro i lt gt
  have h := site i lt gt
  exact h.2.2.core (ix.rich h.1) h.2.1 (core _ lt gt).2

end Atlas
#print axioms Atlas.interval
end Burnside253.Paths.Track.Orbit
