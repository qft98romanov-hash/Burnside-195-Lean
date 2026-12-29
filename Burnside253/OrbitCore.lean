-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OrbitBase

/-! Mandatory membership transports through the interior. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

theorem mod_gap {s t : ℕ} (eq : s % v = t % v) (lt : s < t) : s+v ≤ t := by
  have a := Nat.mod_add_div s v
  have b := Nat.mod_add_div t v
  have le : s/v < t/v := by
    by_contra! bad
    have := Nat.mul_le_mul_left v bad
    omega
  have e := Nat.mul_le_mul_left v (show s/v+1 ≤ t/v from le)
  rw [Nat.mul_succ] at e
  omega

theorem merge (left : LightL F W q I) (right : LightR F W q I) :
    Essential F W q I := by
  rcases left with e|a
  · exact .inl e
  rcases right with e|b
  · exact .inl e
  exact .inr (fun r J bar rich => ⟨a _ _ bar rich,b _ _ bar rich⟩)

namespace Slide
variable (h : Slide W l v)
include h

theorem ascend (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start = I.start+v) (wd : J.width = I.width)
    (core : Essential F W q I) (pre : before F W l I)
    (post : after F W (l+10*v) J) : Essential F W q J := by
  apply merge _ (h.right ri rj it jt st wd core post)
  have cap : I.stop < l+(10*v-v) := by unfold inner Span.stop at *;omega
  have s : I.start+(l+v)=J.start+l := by omega
  rcases core with full|low
  · exact .inl (h.block.marked full it.1 cap s wd.symm)
  right
  refine h.block.low_left it.1 cap s wd.symm ri (fun _ _ b r => (low _ _ b r).1) ?_
  obtain ⟨q,B,rb,lB,lt⟩ := pre
  have e := (LetterBlock.bar rb).order (LetterBlock.bar ri) lt
  let C : Span := ⟨B.start+v,B.width⟩
  exact ⟨_,C,h.block.rich rb lB (by omega) (by simp only [C];omega) rfl,
    by simp only [C];omega,by simp only [C];omega⟩

theorem descend (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start = I.start+v) (wd : J.width = I.width)
    (core : Essential F W q J) (pre : before F W l I)
    (post : after F W (l+10*v) J) : Essential F W q I := by
  apply merge (h.left ri rj it jt st wd core pre)
  have cap : J.stop < l+v+(10*v-v) := by unfold inner at jt;omega
  have high : l+v < J.start := by have := it.1;omega
  have s : J.start+l=I.start+(l+v) := by omega
  rcases core with full|low
  · exact .inl (h.block.symm.marked full high cap s wd)
  right
  refine h.block.symm.low_right high cap s wd rj (fun _ _ b r => (low _ _ b r).2) ?_
  obtain ⟨q,B,rb,lt,rB⟩ := post
  let C : Span := ⟨B.start-v,B.width⟩
  exact ⟨_,C,h.block.symm.rich rb (by omega) (by omega) (by simp only [C];omega) rfl,
    by simp only [C];omega,by simp only [C,Span.stop] at *;omega⟩

theorem up {I J : Span} (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start % v = I.start % v) (wd : J.width = I.width) (le : I.start ≤ J.start)
    (core : Essential F W q I) (pre : before F W l I)
    (post : after F W (l+10*v) J) : Essential F W q J := by
  rcases le.eq_or_lt with eq|lt
  · rwa [Span.eq eq.symm wd]
  have g := mod_gap st.symm lt
  have amount : I.stop+v ≤ J.stop := by unfold Span.stop;omega
  obtain ⟨K,rk,kt,ks,kw⟩ := h.next ri it (amount.trans_lt jt.2)
  have kpost : after F W (l+10*v) K := by
    rcases (show K.start ≤ J.start by omega).eq_or_lt with e|l
    · rwa [Span.eq e (kw.trans wd.symm)]
    exact ⟨_,_,rj,l,jt.2⟩
  have kcore := h.ascend ri rk it kt ks kw core pre kpost
  have pos := h.pos
  exact up rk rj kt jt (by rw [ks,Nat.add_mod_right,st]) (wd.trans kw.symm)
    (by omega) kcore ⟨_,_,ri,it.1,by omega⟩ post
termination_by J.start-I.start
decreasing_by omega

theorem down {I J : Span} (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start % v = I.start % v) (wd : J.width = I.width) (le : I.start ≤ J.start)
    (core : Essential F W q J) (pre : before F W l I)
    (post : after F W (l+10*v) J) : Essential F W q I := by
  rcases le.eq_or_lt with eq|lt
  · rwa [Span.eq eq wd.symm]
  have g := mod_gap st.symm lt
  have low := it.1
  obtain ⟨K,rk,kt,ks,kw⟩ := h.prev rj jt (by omega)
  have kpre : before F W l K := by
    rcases (show I.start ≤ K.start by omega).eq_or_lt with e|l
    · rwa [Span.eq e.symm (kw.symm.trans wd)]
    exact ⟨_,_,ri,it.1,l⟩
  have kcore := h.descend rk rj kt jt ks kw core kpre post
  have pos := h.pos
  rw [ks,Nat.add_mod_right] at st
  exact down ri rk it kt st (kw.symm.trans wd) (by omega) kcore pre ⟨_,_,rj,by omega,jt.2⟩
termination_by J.start-I.start
decreasing_by omega

theorem spread (ri : Rich F W q I) (it : inner l v I)
    (core : Essential F W q I) (pad : OpenAt F W l v I) : Phase F W l v q I := by
  intro J st wd rj jt guard
  rcases le_total I.start J.start with le|le
  · exact h.up ri rj it jt st wd le core pad.1 guard.2
  exact h.down rj ri jt it st.symm wd.symm le core guard.1 pad.2

end Slide

#print axioms Slide.spread
end Burnside253.Paths.Track.Orbit
