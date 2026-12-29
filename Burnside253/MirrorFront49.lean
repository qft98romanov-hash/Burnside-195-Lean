-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.MirrorInit
import Burnside253.HubRecognition

/-! Front and rear portions of a chart can be chosen independently.
Only complete marks strictly inside the protected portion are prescribed. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span Label)
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N M i u d e : ℕ} {F : Roots (Fin m × Bool)}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {X : Wd m} {I : Span} {p q : ℕ → ℕ} {O Y : Config m}

class Forward (ix : Index F N p O) (d : ℕ) : Prop where
  light : ∀ i, On N i → (O.s i).stop < d → LightL F O.w (p i) (O.s i)
  covers : ∀ r I, Square.Rich F O.w r I → I.stop < d → LightL F O.w r I →
    ∃ i, On N i ∧ O.s i = I ∧ p i = r

class Backward (ix : Index F N p O) (d : ℕ) : Prop where
  light : ∀ i, On N i → O.w.length < (O.s i).start + d → LightR F O.w (p i) (O.s i)
  covers : ∀ r I, Square.Rich F O.w r I → O.w.length < I.start + d → LightR F O.w r I →
    ∃ i, On N i ∧ O.s i = I ∧ p i = r

theorem Forward.mono {ix : Index F N p O} (h : Forward ix d) (le : e ≤ d) : Forward ix e :=
  ⟨fun i hi lt => h.light _ hi (lt.trans_le le),
    fun r I z lt => h.covers r I z (lt.trans_le le)⟩

theorem Backward.mono {ix : Index F N p O} (h : Backward ix d) (le : e ≤ d) : Backward ix e :=
  ⟨fun i hi lt => h.light _ hi (by omega),
    fun r I z lt => h.covers r I z (by omega)⟩

theorem Backward.mirror {ix : Index (nextRoots T hn) N p O}
    (h : Backward ix d) (base : Reflected N p q O Y)
    (iy : Index (nextRoots T hn) N q Y) : Forward iy d := by
  constructor
  · intro i hi lt
    have x := hi.reverse
    have eq : N+1-(N+1-i)=i := by have := hi.2;omega
    have a := base.span _ x
    have b := base.period _ x
    have c := base.stop x (ix.bar x).bound
    rw [eq] at a b c
    rw [a,b,base.word]
    exact (h.light _ x (by omega)).mirror (ix.bar x)
  · intro r I reg lt low
    have bar := LetterBlock.bar reg
    have old := low.mirror bar
    have hit := rich_mirror reg
    have bound := bar.bound
    rw [base.word,FreeGroup.invRev_invRev,FreeGroup.invRev_length] at old hit
    rw [base.word,FreeGroup.invRev_length] at bound
    obtain ⟨j,hj,s,per⟩ := h.covers _ _ hit (by simp only [Span.reflect];omega) old
    exact ⟨_,hj.reverse,by rw [base.span _ hj,s,Span.refl_twice bound],
      (base.period _ hj).trans per⟩

def selectEnds (F : Roots (Fin m × Bool)) (X : Wd m) (d e : ℕ) (v : Label m) : Prop :=
  Anchors.Required F X v ∨
    (span v).stop < d ∧ Anchors.Left F X v ∨
    X.length < (span v).start + e ∧ Anchors.Right F X v

theorem selectEnds.policy (F : Roots (Fin m × Bool)) (X : Wd m) (d e : ℕ) :
    Anchors.Policy F X (selectEnds F X d e) := by
  constructor
  · rintro v (req|⟨_,l⟩|⟨_,r⟩)
    · exact (Anchors.required F X).sound _ req
    · exact (Anchors.left F X).sound _ l
    · exact (Anchors.right F X).sound _ r
  · exact fun _ r => .inl r

theorem Index.Chosen.ends {ix : Index F N p O} (h : ix.Chosen (selectEnds F O.w d e))
    (le : d+e ≤ O.w.length) : Forward ix d ∧ Backward ix e := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i hi lt
    obtain ⟨v,hv,a,b,choose⟩ := h.picked i hi
    rw [a] at lt
    rw [a,b]
    apply Anchors.left_iff.mp
    rcases choose with req|l|r
    · exact (Anchors.left F O.w).complete _ req
    · exact l.2
    have := r.1
    unfold Span.stop at lt
    omega
  · intro r I reg lt low
    obtain ⟨z,hz,rfl,rfl⟩ := reg.hit
    exact h.covers _ hz (.inr (.inl ⟨lt,Anchors.left_iff.mpr low⟩))
  · intro i hi lt
    obtain ⟨v,hv,a,b,choose⟩ := h.picked i hi
    rw [a] at lt
    rw [a,b]
    apply Anchors.right_iff.mp
    rcases choose with req|l|r
    · exact (Anchors.right F O.w).complete _ req
    · have := l.1
      unfold Span.stop at this
      omega
    exact r.2
  · intro r I reg lt low
    obtain ⟨z,hz,rfl,rfl⟩ := reg.hit
    exact h.covers _ hz (.inr (.inr ⟨lt,Anchors.right_iff.mpr low⟩))

theorem Index.Chosen.front {ix : Index F N p O} (h : ix.Chosen (Anchors.Left F O.w)) (d : ℕ) :
    Forward ix d := by
  constructor
  · intro i hi _
    obtain ⟨v,_,a,b,c⟩ := h.picked i hi
    rw [a,b]
    exact Anchors.left_iff.mp c
  · intro r I reg _ low
    obtain ⟨z,hz,rfl,rfl⟩ := reg.hit
    exact h.covers _ hz (Anchors.left_iff.mpr low)

open Hub
theorem flex_front (lb : 144 ≤ n) (fl : Flexible T hn X) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (A : Chain)
      (g : Cube T (withRoots T) hn N p O) (ix : Index (nextRoots T hn) N p O),
      O.w = X ∧ Records g A ∧
      (∀ i, live A i → (entry A i).tie = g.priority listCode i) ∧
      ∀ d, Forward ix d := by
  obtain ⟨N,p,O,rfl,v,ix,picked⟩ := initial_policy lb fl (Anchors.left _ _)
  let g := Cube.make (Track.rules (D:=withRoots T) rfl) v
  obtain ⟨A,h,tg⟩ := g.frames ix (g.priority listCode)
  exact ⟨_,_,_,_,g,ix,rfl,h,tg,picked.front⟩

theorem front_fixed [st : Stable T] (one : 1 ≤ n) (m : X ∈ Decided.fixedWords T) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config _) (A : Chain)
      (g : Cube T (withRoots T) one N p O) (ix : Index (nextRoots T one) N p O),
      O.w = X ∧ Records g A ∧
      (∀ i, live A i → (entry A i).tie = g.priority listCode i) ∧
      (∀ d, Forward ix d) ∧ Incoming.ZeroTest A n := by
  obtain ⟨N,p,O,A,g,ix,rfl,h,tg,front⟩ := flex_front (hn:=one) (by have := st.lb;omega)
    ((show Computed _ _ _ from m).input (by have := st.lb;omega))
  exact ⟨_,_,_,_,g,ix,rfl,h,tg,front,(ChartOf.make g ix h tg).membership.mp m⟩

theorem flex_ends [st : Stable T] {Z : Wd m} (one : 1 ≤ n)
    (c : Computed T X Z) (le : d+e ≤ X.length) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (A : Chain)
      (g : Cube T (withRoots T) one N p O) (ix : Index (nextRoots T one) N p O),
      O.w = X ∧ Records g A ∧
      (∀ i, live A i → (entry A i).tie = g.priority listCode i) ∧
      Forward ix d ∧ Backward ix e ∧ (g.v (Incoming.solve A n)).w = Z := by
  have lb : 144 ≤ n := by have := st.lb;omega
  obtain ⟨N,p,O,rfl,v,ix,picked⟩ := initial_policy lb (c.input lb) (selectEnds.policy _ _ d e)
  let g := Cube.make (Track.rules (D:=withRoots T) rfl) v
  obtain ⟨A,h,tg⟩ := g.frames ix (g.priority listCode)
  exact ⟨_,_,_,_,g,ix,rfl,h,tg,(picked.ends le).1,(picked.ends le).2,
    (Computed.make g ix h tg).functional c rfl⟩

#print axioms flex_ends
end Burnside253.Paths.Track
