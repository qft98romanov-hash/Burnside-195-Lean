-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerSheet
import Burnside253.Orbit

/-! The chain of a 227-sheet gives the word trajectory of the selector
and guarded travel between any two core inputs with the same output. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip Guard)
open ChartWords (flip_mono guard_mono)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Chain} {w v : State → Wd m} {s t : State → ℕ → ℕ}
    {x : State} {hn : 227 ≤ n}

namespace Sheet227

theorem turn (h : Sheet227 T D A w s hn) (x y : State) (hx : Width A n n x) (e : Flip A 22 x y) :
    FullTurn T D (n-22) (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := e
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at hx hi
  refine ⟨L,U,R,a,S,eq,root,occ,pow,?_,out⟩
  rw [u,per] at big
  rw [show n-(n-22)=22 by omega]
  omega

theorem link (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    {c r : ℤ} (hc : 22 ≤ c) (hr : r ≤ 61)
    (e : Sweep.Edge A c (Guard A n r) x y) : Link T D (w x) (w y) :=
  link_of_last (by omega) sel
    ⟨h.fit x 83 (by decide) e.1.1,h.fit y 83 (by decide) e.2.1.1,
      h.turn x y (e.1.1.mono (by omega)) (flip_mono hc e.2.2)⟩
    (h.last x ⟨e.1.1,fun i hi k => (e.1.2 i hi k).mono (by omega)⟩)
    (h.last y ⟨e.2.1.1,fun i hi k => (e.2.1.2 i hi k).mono (by omega)⟩)

theorem travel (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    {c r : ℤ} (hc : 22 ≤ c) (hr : r ≤ 61)
    (e : Relation.EqvGen (Sweep.Edge A c (Guard A n r)) x y) : Travel T D (w x) (w y) := by
  induction e with
  | rel _ _ e => exact .rel _ _ (h.link sel hc hr e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem connect (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : Width A n 41 x) (hy : Width A n 41 y) : Travel T D (w x) (w y) := by
  obtain ⟨z,hz,p⟩ := Sweep.connect_live h.good (by omega) hx hy
  rw [← h.same z y hz]
  exact h.travel sel (by decide) (by decide) p

theorem extend (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i) :
    ∃ y, Core T D (w y) ∧ Travel T D (w x) (w y) := by
  obtain ⟨y,hy,path⟩ := Sweep.extend_keep h.good (by omega) hx
  exact ⟨y,h.fit y 41 le_rfl hy,h.travel sel (by decide) (by decide) path⟩

theorem safe (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i)
    (eq : T.can k Z = w x) : Safe T D Z := by
  obtain ⟨y,hy,path⟩ := h.extend sel hx
  unfold Safe
  rw [eq]
  refine ⟨h.fit _ 61 (by decide) ?_,_,hy,path⟩
  intro i hi
  exact (hx i hi).mono (by split <;> decide)

theorem read_path (h : Sheet227 T D A w s hn) {x y : State} {q : ℕ} (hq : 126 ≤ q)
    (p : Relation.ReflTransGen (Sweep.Edge A 52 (Width A n 126)) x y) :
    Connected T D q (w x) (w y) := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih =>
    exact .trans _ _ _ ih (.rel _ _
      ⟨h.fit _ q (by omega) (e.1.mono (by omega)),
        h.fit _ q (by omega) (e.2.1.mono (by omega)),
        h.turn _ _ (e.1.mono (by omega)) (flip_mono (by decide) e.2.2)⟩)

theorem closure (h : Sheet227 T D A w s hn) {Y : Wd m} (hx : Strip T D 86 (w x))
    (turn : ChartWords.LongTurn T D (w x) Y) : ∃ y, w y = Y := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := turn
  obtain ⟨z,⟨hit,l,r,p⟩,_⟩ := Marks.of_maxOcc (nextRoots_ctx T D (by omega) h.selected)
    eq occ ((at_root h.selected (by omega)).mpr root)
    ⟨n,(show U <+: _ from ⟨S,pow⟩).isInfix⟩ (by omega)
  have wd : z.width = U.length := by unfold Marks.Mark.width;omega
  obtain ⟨i,hi,st,_,le⟩ := h.cover x z hit (by omega)
  obtain ⟨L',U',R',a',S',eq',st',_,le',rt',_,pow',out'⟩ :=
    h.turn_at ((h.reads.width hx).mono (by omega)) hi
  have same := eq.symm.trans eq'
  rw [List.append_assoc,List.append_assoc] at same
  obtain ⟨rfl,tail⟩ := List.append_inj same (by omega)
  obtain ⟨rfl,rfl⟩ := List.append_inj tail (by omega)
  have ra := coincident root rt' ⟨S,pow⟩ ⟨S',pow'⟩ (by omega)
  subst a'
  have rs := List.append_cancel_left (pow.trans pow'.symm)
  subst S'
  exact ⟨_,out'.symm.trans out⟩


theorem trajectory (h : Sheet227 T D A w s hn) :
    Connected T D (n-40) (w zero) (w (Incoming.solve A n)) :=
  h.read_path (by omega) (Sweep.selector_path h.good
    ((h.reads.width h.initial).mono (by decide)) h.large)

theorem lift (h : Sheet227 T D A w s hn) (g : Sheet227 T D B v t hn) :
    ChartWords.Lift n B v w := by
  intro a b c eq hb e
  exact h.closure (eq.symm ▸ g.fit b 86 (by decide) hb) (eq.symm ▸ g.source hb e)

theorem common (h : Sheet227 T D A w s hn) (g : Sheet227 T D B v t hn)
    (hx : Core T D (w zero)) (hy : Core T D (v zero))
    (eq : w (Incoming.solve A n) = v (Incoming.solve B n)) :
    Travel T D (w zero) (v zero) := by
  obtain ⟨z,hz,path⟩ := Sweep.core_keep_width h.good (by omega)
    (by decide) (Sweep.output_width h.good)
  obtain ⟨y,ey⟩ := (g.lift h).walk eq.symm path
  have core : Core T D (w z) := h.fit _ 41 le_rfl hz
  have p := h.connect h.selected (h.reads.core hx) hz
  have q := g.connect g.selected (g.reads.core hy) (g.reads.core (x:=y) (by rwa [ey]))
  rw [ey] at q
  exact .trans _ _ _ p (.symm _ _ q)

end Sheet227

/-- A witnessed word family for a single input and its chosen value. -/
def Orbit227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 227 ≤ n)
    (X Y : Wd m) : Prop :=
  ∃ A w s, Sheet227 T D A w s hn ∧ X = w zero ∧ Y = w (Incoming.solve A n)

theorem Orbit227.common {X Y Z : Wd m} (a : Orbit227 T D hn X Z) (b : Orbit227 T D hn Y Z)
    (hx : Core T D X) (hy : Core T D Y) : Travel T D X Y := by
  obtain ⟨_,_,_,h,rfl,rfl⟩ := a
  obtain ⟨_,_,_,g,rfl,eq⟩ := b
  exact h.common g hx hy eq

end Burnside253.Paths
