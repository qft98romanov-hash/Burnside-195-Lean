-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairedGap
import Burnside253.TrackStepCarry

/-! An intervening run of 31 periods freezes an incoming column even
when the run itself is absent from the index of the current cube. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Descending (State Chain live entry site next)
open Incoming (Pinned)
open Square (Span Bar)
variable {m n k N M i j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x a b : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {code : Wd m → ℕ}

def Cube.ShieldAt (f : Cube T D hn M q Y) (b : State) (j t : ℕ) : Prop :=
  ∃ r I, Bar (nextRoots T hn) (f.v b).w r I ∧ Marked (nextRoots T hn) (f.v b).w r I 30 ∧
    ((((f.v b).s j).start < I.start ∧ I.start < ((f.v b).s t).start) ∨
      (((f.v b).s t).start < I.start ∧ I.start < ((f.v b).s j).start))

def GapShield (g : Cube T D hn N p O) (f : Cube T D hn M q Y)
    (x : State) (r : ℤ) : Prop :=
  ∀ j t, Missing N M (g.v x) Y j → Missing N M (g.v x) Y t → (t+1=j ∨ j+1=t) →
    ∀ b : State, (∀ i, Missing N M (g.v x) Y i → b i = false) →
    (f.w b j : ℤ) ≤ r*q j ∨ f.ShieldAt b j t

theorem Cube.ShieldAt.symm (h : f.ShieldAt b j t) : f.ShieldAt b t j := by
  obtain ⟨r,I,bar,large,between⟩ := h
  exact ⟨r,I,bar,large,between.symm⟩

theorem Contact.shield_of_between (c : Contact g f x)
    (bits : MatchBits N M (g.v x) Y a b) (hi : On N i)
    (large : g.mark (renameBits x a) i 30)
    (lt : ((f.v b).s j).start < ((g.v (renameBits x a)).s i).start)
    (gt : ((g.v (renameBits x a)).s i).start < ((f.v b).s t).start) :
    f.ShieldAt b j t := by
  have bar := (g.valid (renameBits x a)).bar i hi
  unfold Cube.mark at large
  rw [(c.after_iff bits).1] at bar large
  exact ⟨_,_,bar,large,.inl ⟨lt,gt⟩⟩

/-- A turn on either side of the intervening bar has zero cost at
the other site. There is no lower bound on its width apart from the
one already carried by the cube. -/
theorem Cube.flat_of_shield (f : Cube T D hn M q Y)
    (hj : On M j) (ht : On M t) (bit : b t = false)
    (shield : f.ShieldAt b j t) :
    f.w (Function.update b t true) j = f.w b j := by
  obtain ⟨r,I,bar,large,between⟩ := shield
  have turn := f.next ht bit
  have old := (f.valid b).bar j hj
  have nw := (f.valid (Function.update b t true)).bar j hj
  have ord {u v} (hu : On M u) (hv : On M v)
      (lt : ((f.v b).s u).start < ((f.v b).s v).start) : u < v := by
    rcases lt_trichotomy u v with a|rfl|a
    · exact a
    · exact (lt_irrefl _ lt).elim
    · exact (lt.not_ge ((f.valid b).lt v u hv hu a).le).elim
  unfold w
  rcases between with ⟨l,h⟩|⟨l,h⟩
  · obtain ⟨K,other,front,_⟩ := Corner.passLeft turn.side f.rules.selected old
      (l.trans h) (d:=0) (.inr ⟨rfl,r,I,bar,l,h,.inr large⟩)
    have eq := (nw.inject other
      ((turn.left j hj (ord hj ht (l.trans h))).same.symm.trans front.same)).1
    rw [eq]
    have := front.loss
    have := front.gain
    omega
  · obtain ⟨K,other,back,_⟩ := Corner.passRight turn.side f.rules.selected old
      (l.trans h) (d:=0) (.inr ⟨rfl,r,I,bar,l,h,.inr large⟩)
    have eq := nw.ends other
      ((Front.same (turn.right j hj (ord ht hj (l.trans h)))).symm.trans (Front.same back))
    rw [eq]
    have u := Front.loss back
    have v := Front.gain back
    simp only [Span.width_reflect] at u v
    omega


/-- The state with the two specified neighbours and a false centre.
The first bit is the incoming one. -/
def rowBits (j : ℕ) (d l r : Bool) : State := fun t =>
  if t = next j (!d) then l else if t = next j d then r else false

private theorem row_off {E : ℕ → Prop} {l d r : Bool}
    (hl : E (next j (!d)) → l = false) (hr : E (next j d) → r = false) :
    ∀ i, E i → rowBits j d l r i = false := by
  intro i e
  unfold rowBits
  split
  · next eq => exact hl (eq ▸ e)
  split
  · next eq => exact hr (eq ▸ e)
  · rfl

theorem Records.read_row (hf : Records f B) (hj : On M j) (d l r : Bool) :
    (site B j d).F l false r = (f.w (rowBits j d l r) j : ℤ) := by
  have pos := hj.1
  rw [← hf.read_at hj]
  cases d <;> simp [site,Incoming.readAt,rowBits,next,show j ≠ j-1 by omega,
    show j+1 ≠ j-1 by omega,show j-1 ≠ j+1 by omega]

end Burnside253.Paths.Track
