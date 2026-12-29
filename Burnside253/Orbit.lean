-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Sheet
import Burnside253.Trajectory

/-! Long turns lift to *any* family containing their source.
Thus a common value gives guarded travel between the two inputs. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Chain} {w v : State → Wd m} {s t : State → ℕ → ℕ}
    {x : State} {hn : 229 ≤ n}

namespace Sheet
theorem closure (h : Sheet T D A w s hn) {Y : Wd m} (hx : Strip T D 86 (w x))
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

theorem lift (h : Sheet T D A w s hn) (g : Sheet T D B v t hn) :
    ChartWords.Lift n B v w :=
  ChartWords.Lift.of_long (fun _ _ => g.source) (fun _ _ => h.closure) g.chart

/-- The common word can be swept in the first family itself. -/
theorem common (h : Sheet T D A w s hn) (g : Sheet T D B v t hn)
    (hx : Core T D (w zero)) (hy : Core T D (v zero))
    (eq : w (Incoming.solve A n) = v (Incoming.solve B n)) :
    Travel T D (w zero) (v zero) := by
  have fit : Strip T D 44 (w (Incoming.solve A n)) :=
    ⟨h.can _,h.models.output (by omega)⟩
  exact h.chart.common g.chart h.chart h.selected h.reads g.reads (h.lift h) (g.lift h)
    hx hy (h.reads.width fit) ⟨_,rfl⟩ ⟨_,eq.symm⟩

theorem trajectory (h : Sheet T D A w s hn) :
    Connected T D (n-40) (w zero) (w (Incoming.solve A n)) :=
  h.chart.trajectory (h.reads.width h.initial) h.large

end Sheet

/-- A witnessed word family for a single input and its chosen value. -/
def Orbit (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 229 ≤ n)
    (X Y : Wd m) : Prop :=
  ∃ A w s, Sheet T D A w s hn ∧ X = w zero ∧ Y = w (Incoming.solve A n)

theorem Orbit.common {X Y Z : Wd m} (a : Orbit T D hn X Z) (b : Orbit T D hn Y Z)
    (hx : Core T D X) (hy : Core T D Y) : Travel T D X Y := by
  obtain ⟨_,_,_,h,rfl,rfl⟩ := a
  obtain ⟨_,_,_,g,rfl,eq⟩ := b
  exact h.common g hx hy eq

end Burnside253.Paths
