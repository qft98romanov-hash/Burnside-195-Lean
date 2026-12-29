-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ReflectCube
import Burnside253.CorePick

/-! Reversing one particular admissible choice of marks. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span)
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
variable {m n k N i u : ℕ} {F : Roots (Fin m × Bool)}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {X : Wd m} {I : Span} {p q : ℕ → ℕ} {O Y : Config m}

def LightL (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (I : Span) : Prop :=
  Marked F X u I 50 ∨ ∀ v J, Bar F X v J → Square.Rich F X v J →
    J.start < I.start → J.contact I < 2*u

def LightR (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (I : Span) : Prop :=
  Marked F X u I 50 ∨ ∀ v J, Bar F X v J → Square.Rich F X v J →
    I.start < J.start → I.contact J < 2*u

theorem Anchors.left_iff {w : Square.Label m} :
    Anchors.Left F X w ↔ LightL F X w.line.p (span w) := by
  apply or_congr Iff.rfl
  constructor
  · intro low v J _ rich
    obtain ⟨z,hz,rfl,rfl⟩ := rich.hit
    exact fun lt => lt_of_not_ge (fun ge => low ⟨z,hz,lt,ge⟩)
  · rintro low ⟨v,hv,lt,ge⟩
    exact ge.not_gt (low _ _ (Square.marked_bar hv) (ordered_rich hv) lt)

theorem Anchors.right_iff {w : Square.Label m} :
    Anchors.Right F X w ↔ LightR F X w.line.p (span w) := by
  apply or_congr Iff.rfl
  constructor
  · intro low v J _ rich
    obtain ⟨z,hz,rfl,rfl⟩ := rich.hit
    exact fun lt => lt_of_not_ge (fun ge => low ⟨z,hz,lt,ge⟩)
  · rintro low ⟨v,hv,lt,ge⟩
    exact ge.not_gt (low _ _ (Square.marked_bar hv) (ordered_rich hv) lt)

theorem Anchors.lights {w : Square.Label m} :
    Anchors.Admissible F X w ↔ LightL F X w.line.p (span w) ∨ LightR F X w.line.p (span w) := by
  rw [← Anchors.left_iff,← Anchors.right_iff]
  unfold Anchors.Admissible Anchors.Left Anchors.Right
  tauto

theorem Anchors.both {w : Square.Label m} :
    Anchors.Required F X w ↔ Essential F X w.line.p (span w) := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨l,r⟩ v J _ rich
    obtain ⟨z,hz,rfl,rfl⟩ := rich.hit
    exact ⟨fun lt => lt_of_not_ge (fun ge => l ⟨z,hz,lt,ge⟩),
      fun lt => lt_of_not_ge (fun ge => r ⟨z,hz,lt,ge⟩)⟩
  · intro low
    constructor
    · rintro ⟨v,hv,lt,ge⟩
      exact ge.not_gt ((low _ _ (Square.marked_bar hv) (ordered_rich hv)).1 lt)
    · rintro ⟨v,hv,lt,ge⟩
      exact ge.not_gt ((low _ _ (Square.marked_bar hv) (ordered_rich hv)).2 lt)

theorem LightL.mirror (h : LightL (nextRoots T hn) X u I)
    (bar : Bar (nextRoots T hn) X u I) :
    LightR (nextRoots T hn) (invRev X) u (I.reflect X.length) := by
  rcases h with full|low
  · exact .inl (full.mirror (by decide) (bar.mirror (D:=withRoots T) rfl))
  right
  intro v J b rich lt
  have back := b.mirror (D:=withRoots T) rfl
  have hit := rich_mirror rich
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back hit
  have rev : (J.reflect X.length).reflect X.length = J := by
    have := b.bound
    rw [FreeGroup.invRev_length] at this
    exact Span.refl_twice this
  rw [← rev] at lt ⊢
  rw [Span.reflect_contact back.bound bar.bound]
  exact low _ _ back hit ((Marked.reflect_lt back bar).mp lt)

theorem LightR.mirror (h : LightR (nextRoots T hn) X u I)
    (bar : Bar (nextRoots T hn) X u I) :
    LightL (nextRoots T hn) (invRev X) u (I.reflect X.length) := by
  rcases h with full|low
  · exact .inl (full.mirror (by decide) (bar.mirror (D:=withRoots T) rfl))
  right
  intro v J b rich lt
  have back := b.mirror (D:=withRoots T) rfl
  have hit := rich_mirror rich
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back hit
  have rev : (J.reflect X.length).reflect X.length = J := by
    have := b.bound
    rw [FreeGroup.invRev_length] at this
    exact Span.refl_twice this
  rw [← rev] at lt ⊢
  rw [Span.reflect_contact bar.bound back.bound]
  exact low _ _ back hit ((Marked.reflect_lt bar back).mp lt)

theorem Index.lights (ix : Index F N p O) (hi : On N i) :
    LightL F O.w (p i) (O.s i) ∨ LightR F O.w (p i) (O.s i) := by
  obtain ⟨a,_,s,d,good⟩ := ix.picked _ hi
  rw [s,d]
  exact Anchors.lights.mp good

theorem Index.mirrored (ix : Index (nextRoots T hn) N p O) :
    ∃ q Y, Reflected N p q O Y ∧ Index (nextRoots T hn) N q Y ∧
      Ordered (nextRoots T hn) N q Y := by
  classical
  let Y : Config m := ⟨invRev O.w,fun j => if On N j then
      (O.s (N+1-j)).reflect O.w.length else ⟨0,0⟩⟩
  let q := fun j => p (N+1-j)
  have yj (j : ℕ) (hj : On N j) : Y.s j = (O.s (N+1-j)).reflect O.w.length := by
    simp only [Y,hj,ite_true]
  have rev : Reflected N p q O Y := by
    refine ⟨rfl,?_,?_⟩
    · intro i hi
      rw [yj _ hi.reverse,show N+1-(N+1-i)=i by have := hi.2;omega]
    · intro i hi
      unfold q
      rw [show N+1-(N+1-i)=i by have := hi.2;omega]
  have ord : Ordered (nextRoots T hn) N q Y := by
    constructor
    · intro j hj
      rw [yj _ hj]
      exact (ix.bar hj.reverse).mirror (D:=withRoots T) rfl
    · intro i j hi hj lt
      rw [yj _ hi,yj _ hj]
      exact (Marked.reflect_lt (ix.bar hj.reverse) (ix.bar hi.reverse)).mpr
        (ix.lt _ _ hj.reverse hi.reverse (by have := hj.2;omega))
    · intro i hi
      simp only [Y,hi,ite_false]
  refine ⟨q,Y,rev,⟨?_,?_,ord.lt⟩,ord⟩
  · intro j hj
    have hit := rich_mirror (ix.rich hj.reverse)
    have chosen : LightL (nextRoots T hn) Y.w (q j) (Y.s j) ∨
        LightR (nextRoots T hn) Y.w (q j) (Y.s j) := by
      rw [yj _ hj]
      rcases ix.lights hj.reverse with l|r
      · exact .inr (l.mirror (ix.bar hj.reverse))
      exact .inl (r.mirror (ix.bar hj.reverse))
    obtain ⟨u,hu,per,sp⟩ := hit.hit
    have a : Y.s j = span u := (yj j hj).trans sp
    have b : q j = u.line.p := per.symm
    refine ⟨_,hu,a,b,Anchors.lights.mpr ?_⟩
    rwa [a,b] at chosen
  · intro w hw req
    have old := (Anchors.both.mp req).mirror (Square.marked_bar hw)
    have reg := rich_mirror (ordered_rich hw)
    change Essential _ (invRev (invRev O.w)) _ ((span w).reflect (invRev O.w).length) at old
    change Square.Rich _ (invRev (invRev O.w)) _ ((span w).reflect (invRev O.w).length) at reg
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at old reg
    obtain ⟨i,hi,s,d⟩ := ix.essential reg old
    refine ⟨_,hi.reverse,?_,(rev.period _ hi).trans d⟩
    rw [rev.span _ hi,s,Span.refl_twice]
    have b := (Square.marked_bar hw).bound
    rwa [rev.word,FreeGroup.invRev_length] at b

#print axioms Index.mirrored
end Burnside253.Paths.Track
