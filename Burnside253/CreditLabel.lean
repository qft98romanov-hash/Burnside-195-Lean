-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Anchors

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
variable {m n k N u v i : ℕ} {F : Roots (Fin m × Bool)}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {X : Wd m} {I J : Span} {p : ℕ → ℕ} {O : Config m}

/-- Marks present for every admissible choice of the list. -/
def Essential (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (I : Span) : Prop :=
  Marked F X u I 50 ∨ ∀ v J, Bar F X v J → Square.Rich F X v J →
    (J.start < I.start → J.contact I < 2*u) ∧
    (I.start < J.start → I.contact J < 2*u)

theorem PriorGuard.essential (h : PriorGuard F X u I i) (pos : 0 < u)
    (nxt : ∀ v J, Bar F X v J → Square.Rich F X v J → I.start < J.start → J.start < i → False) :
    Essential F X u I := by
  rcases h with full|⟨hi,before⟩
  · exact .inl full
  right
  intro v J bar rich
  constructor
  · intro lt
    have := before _ _ bar rich lt
    unfold Span.contact
    omega
  · intro lt
    have := le_of_not_gt (nxt _ _ bar rich lt)
    unfold Span.contact
    omega

theorem Essential.predecessor (h : Essential F X u I) (bar : Bar F X v J)
    (rich : Square.Rich F X v J) (lt : I.start < J.start) :
    PriorGuard F X u I J.start := by
  rcases h with full|low
  · exact .inl full
  right
  constructor
  · have := (low _ _ bar rich).2 lt
    unfold Span.contact at this
    omega
  · intro w K b r before
    have := (low _ _ b r).1 before
    unfold Span.contact at this
    omega

theorem Index.essential {u} {I} (ix : Index F N p O)
    (rich : Square.Rich F O.w u I) (must : Essential F O.w u I) :
    ∃ j, On N j ∧ O.s j = I ∧ p j = u := by
  obtain ⟨a,ha,rfl,rfl⟩ := rich.hit
  apply ix.covers a ha
  rcases must with full|low
  · exact .inl full
  right
  constructor
  · rintro ⟨v,hv,left,over⟩
    exact over.not_gt ((low _ _ (Square.marked_bar hv) (ordered_rich hv)).1 left)
  · rintro ⟨v,hv,right,over⟩
    exact over.not_gt ((low _ _ (Square.marked_bar hv) (ordered_rich hv)).2 right)

theorem Essential.mirror (h : Essential (nextRoots T hn) X u I)
    (bar : Bar (nextRoots T hn) X u I) :
    Essential (nextRoots T hn) (invRev X) u (I.reflect X.length) := by
  rcases h with full|low
  · exact .inl (full.mirror (by decide) (bar.mirror (D:=withRoots T) rfl))
  right
  intro v J b rich
  have back := b.mirror (D:=withRoots T) rfl
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  have mark : Marked (nextRoots T hn) (invRev X) v J 47 := by
    obtain ⟨x,c,rfl,r,m⟩ := rich
    exact ⟨x,c,rfl,r,m⟩
  have backMark := mark.mirror (by decide) (b.mirror (D:=withRoots T) rfl)
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at backMark
  have backRich : Square.Rich (nextRoots T hn) X v (J.reflect X.length) := by
    obtain ⟨x,c,rfl,r,m⟩ := backMark
    exact ⟨x,c,rfl,r,m⟩
  have rev : (J.reflect X.length).reflect X.length = J := by
    have := b.bound
    rw [FreeGroup.invRev_length] at this
    exact Span.refl_twice this
  have bounds := low _ _ back backRich
  constructor
  · intro lt
    rw [← rev] at lt ⊢
    rw [Span.reflect_contact bar.bound back.bound]
    exact bounds.2 ((Marked.reflect_lt bar back).mp lt)
  · intro lt
    rw [← rev] at lt ⊢
    rw [Span.reflect_contact back.bound bar.bound]
    exact bounds.1 ((Marked.reflect_lt back bar).mp lt)

end Burnside253.Paths.Track
