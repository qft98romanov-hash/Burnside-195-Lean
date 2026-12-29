-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexPeriodic
import Burnside253.Lower227Direct
import Burnside253.RepeatDescent
import Burnside253.HubDemand


/-! Power samples for the improved cyclic descent. The sample
size n−72 is exactly the half-width of the full ordinary domain. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {a : Wd m}

/-- The same two ends work for every length. No canonical forms or
product decompositions at k+1 are assumed. -/
theorem Demand.strip_family73 (hn : 144 ≤ n) (h : Demand T (n-72) a) :
    ∃ L U, ∀ q, 10 ≤ q → T.can k (List.replicate (q+20) a).flatten =
      L ++ (List.replicate q a).flatten ++ U ∧
      Strip T (Step.withRoots T) (n-144) (L ++ (List.replicate q a).flatten ++ U) := by
  let D := Step.withRoots T
  let V := setData T D
  have h3 := selected_ih3 T D (by omega) rfl
  have h5 : RootOverlap V.toTower k :=
    RootOverlap.ofSelection (T:=T) V.toTower (by omega) (setData_rel_succ T D)
  obtain ⟨L,U,f⟩ := Pair.Sample.old_family (T:=V.toTower) (i:=k) (w:=n-72)
    (K:=(n-44)/2) (a:=a) (by omega) V.ih7 V.ih11 V.ih12 le_rfl h3 h5
    (V.ih9 k le_rfl) (by omega) (by omega) h
  refine ⟨L,U,?_⟩
  intro q hq
  obtain ⟨eq,bd⟩ := f q hq
  rw [setData_can_of_le T D le_rfl] at eq
  refine ⟨eq,by rw [← eq];exact T.toTower.can_mem k le_rfl _,?_⟩
  intro a ha u hu fu
  rw [← rt_eq T D] at ha
  have b := bd a u ha fu hu
  have l := Nat.mul_le_mul_right a.length (show 2*(n-72) ≤ n+(n-144) by omega)
  rw [Nat.mul_assoc] at l
  omega

open Track
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
namespace Decided
variable (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
include hn ho hs hk

theorem all_powers227 [Burnside253.Paths.Hub.Stable T] (h : Demand T (n-72) a) {M : ℕ} (hm : 43 ≤ M) :
    let X := rule227 hn T (List.replicate M a).flatten
    Realizes T a X ∨ Realizes T a (invRev X) := by
  let D := Step.withRoots T
  have eqR : (nextRoots T (by omega)).set = Rt (setData T D).toTower (k+1) :=
    (nextRoots_eq T D (by omega) rfl).trans (rt_eq T D).symm
  obtain ⟨L,U,fixEnds⟩ := h.strip_family73 (by omega)
  obtain ⟨eq,s⟩ := fixEnds (M-20) (by omega)
  rw [Nat.sub_add_cancel (by omega : 20 ≤ M)] at eq
  suffices aux : ∀ {P Z}, Computed T P Z → P = L++(List.replicate (M-20) a).flatten++U →
      Realizes T a Z ∨ Realizes T a (invRev Z) by
    have q : nextClass T (List.replicate M a).flatten =
        nextClass T (L++(List.replicate (M-20) a).flatten++U) := by
      rw [← eq]
      exact QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _))
    dsimp only
    rw [class227 hn ho hs hk q]
    exact aux ((band227 hn ho hs hk).mpr ⟨Track.Flexible.of_strip (by omega) s,rfl⟩) rfl
  intro P Z c e
  obtain ⟨N,p,O,rfl,v,ix,core⟩ := initial_core (by omega) (c.input (by omega))
  let g := Cube.make (Track.rules (D:=withRoots T) rfl) v
  obtain ⟨A,rec,ties⟩ := g.frames ix (g.priority listCode)
  have eqZ := c.functional (.make g ix rec ties) rfl
  rw [eqZ]
  obtain ⟨i,r,t⟩ := ix.long_frame (u:=19) (K:=(n-44)/2) core e eqR
    (by omega) (by omega) h.prim h.mark
  have gap := t.gap
  have rep := t.solved_at (b:=i+r) e rec.force_valid rec.length (by omega) (by omega)
    (by
      intro j lo hi
      apply (t.five_iff rec e (by omega : i < j) (by omega)).mpr
      have last := t.last
      have first := t.first
      exact ⟨t.compares g e (by omega) (by omega),
        (ties j (rec.isOn.mpr (by unfold On;omega))).trans
        ((t.tie (j:=j) g e (by omega) (by omega) listCode).trans
          (ties (j+r) (rec.isOn.mpr (by unfold On;omega))).symm)⟩)
  obtain ⟨Y,cy,occ⟩ := rep.recover g
  exact occ.imp (fun h => ⟨Y,cy,h⟩) (fun h => ⟨Y,cy,h⟩)

theorem powers227 [Burnside253.Paths.Hub.Stable T] : Powers T (language227 hn T) (n-72) := by
  intro a h
  rcases all_powers227 hn ho hs hk h (M:=43) le_rfl with y|y
  · exact ⟨_,⟨_,rfl⟩,y⟩
  · exact ⟨_,⟨_,invert227 hn ho hs hk _⟩,y⟩

end Decided
end Burnside253.Paths.Hub
