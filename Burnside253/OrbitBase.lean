-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ShiftSeven
import Burnside253.FastJoint

/-! A phase is retained if every occurrence with a complete mark on both
sides is mandatory. This test is invariant under translations within the
given tenth power. The first and last occurrences may require optional
marks. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

def inner (l v : ℕ) (I : Span) : Prop := l < I.start ∧ I.stop < l+10*v

def before (F : Roots (Fin m × Bool)) (W : Wd m) (l : ℕ) (I : Span) : Prop :=
  ∃ q J, Rich F W q J ∧ l < J.start ∧ J.start < I.start

def after (F : Roots (Fin m × Bool)) (W : Wd m) (e : ℕ) (I : Span) : Prop :=
  ∃ q J, Rich F W q J ∧ I.start < J.start ∧ J.stop < e

def OpenAt (F : Roots (Fin m × Bool)) (W : Wd m) (l v : ℕ) (I : Span) : Prop :=
  before F W l I ∧ after F W (l+10*v) I

def Phase (F : Roots (Fin m × Bool)) (W : Wd m) (l v q : ℕ) (I : Span) : Prop :=
  ∀ J : Span, J.start % v = I.start % v → J.width = I.width →
    Rich F W q J → inner l v J → OpenAt F W l v J → Essential F W q J

def select (F : Roots (Fin m × Bool)) (W : Wd m) (l v : ℕ) (z : Label m) : Prop :=
  Anchors.Required F W z ∨ Anchors.Admissible F W z ∧ inner l v (span z) ∧
    Phase F W l v z.line.p (span z)

theorem policy (F : Roots (Fin m × Bool)) (W : Wd m) (l v : ℕ) :
    Anchors.Policy F W (select F W l v) := by
  constructor
  · rintro z (m|a)
    · exact (Anchors.required F W).sound z m
    exact a.1
  · exact fun _ h => .inl h

theorem Phase.core (h : Phase F W l v q I) (ri : Rich F W q I) (it : inner l v I)
    (guard : OpenAt F W l v I) : Essential F W q I := h I rfl rfl ri it guard

theorem Phase.same (h : Phase F W l v q I) (st : J.start = I.start+v)
    (wd : J.width = I.width) : Phase F W l v q J := by
  unfold Phase at *
  simp only [st, Nat.add_mod_right, wd]
  exact h

theorem Phase.prev (h : Phase F W l v q J) (st : J.start = I.start+v)
    (wd : J.width = I.width) : Phase F W l v q I := by
  unfold Phase at *
  simp only [st, Nat.add_mod_right, wd] at h
  exact h

structure Slide (W : Wd m) (l v : ℕ) : Prop where
  pos : 0 < v
  block : LetterBlock W W l (l+v) (10*v-v)

theorem slide (ha : NewFree T a) (ex : X.w = L++ten a++R) :
    Slide X.w L.length a.length :=
  ⟨ha.1.length_pos,Index.block_shift (q:=10) ex (by decide)⟩

namespace Slide
variable (h : Slide W l v)
include h

theorem next (ri : Rich F W q I) (it : inner l v I) (room : I.stop+v < l+10*v) :
    ∃ J, Rich F W q J ∧ inner l v J ∧ J.start = I.start+v ∧ J.width = I.width := by
  let J : Span := ⟨I.start+v,I.width⟩
  unfold inner at it
  exact ⟨J,h.block.rich ri it.1 (by omega) (by simp only [J];omega) rfl,
    by simp only [inner,J,Span.stop] at *;omega,rfl,rfl⟩

theorem prev (ri : Rich F W q I) (it : inner l v I) (room : l+v < I.start) :
    ∃ J, Rich F W q J ∧ inner l v J ∧ I.start = J.start+v ∧ I.width = J.width := by
  let J : Span := ⟨I.start-v,I.width⟩
  unfold inner at it
  exact ⟨J,h.block.symm.rich ri room (by omega) (by simp only [J];omega) rfl,
    by simp only [inner,J,Span.stop] at *;omega,by simp only [J];omega,rfl⟩

theorem right (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start = I.start+v) (wd : J.width = I.width)
    (core : Essential F W q I) (post : after F W (l+10*v) J) :
    LightR F W q J := by
  have cap : I.stop < l+(10*v-v) := by unfold inner Span.stop at *;omega
  have s : I.start+(l+v)=J.start+l := by omega
  rcases core with full|low
  · exact .inl (h.block.marked full it.1 cap s wd.symm)
  right
  exact h.block.low_right it.1 cap s wd.symm ri (fun _ _ b r => (low _ _ b r).2)
    (by rw [show l+v+(10*v-v)=l+10*v by omega]; exact post)

theorem left (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start = I.start+v) (wd : J.width = I.width)
    (core : Essential F W q J) (pre : before F W l I) :
    LightL F W q I := by
  have cap : J.stop < l+v+(10*v-v) := by unfold inner at jt;omega
  have high : l+v < J.start := by have := it.1;omega
  have s : J.start+l=I.start+(l+v) := by omega
  rcases core with full|low
  · exact .inl (h.block.symm.marked full high cap s wd)
  right
  exact h.block.symm.low_left high cap s wd rj (fun _ _ b r => (low _ _ b r).1) pre

end Slide
end Burnside253.Paths.Track.Orbit
