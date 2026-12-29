-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexAlgebra
import Burnside253.VertexSeed
import Burnside253.VertexShift

/-! Old and new classes of the correction made by the turns to
the left of a cut. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i j r q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {x : State} {O A B : Config m} {L a U : Wd m}
local notation "cv" => T.toTower.cls k

theorem Step.jump_eq (e : Step T D hn N p i A B) :
    cv B.w = jump (cv (A.pre i)) (cv (A.phase p i) ^ n) true * cv A.w := by
  obtain ⟨L,V,R,b,S,X,G,Y,h,f,per,u,v,st,_⟩ := e.side
  obtain ⟨pre,ph⟩ := Config.at_ready h u st per
  rw [pre,ph,u,v,← f.result,Diamond.leftClass T L V R S,h.eq,T.toTower.cls_pow]
  rfl

theorem Reach.value {s : Finset ℕ} (sel : D.Rel = Selection.nextRel T k)
    (h : Reach T D hn N p O s A) : (setData T D).toTower.cls (k+1) A.w = (setData T D).toTower.cls (k+1) O.w := by
  induction h with
  | base => rfl
  | turn _ _ _ _ e ih =>
    obtain ⟨L,V,R,b,S,X,G,Y,h,f,_,u,v,_⟩ := e.side
    exact (insert_class sel (forget (c:=n)
      ⟨L,V,R,b,S,u,h.root,h.maximal,h.eq,by simp,f.result.trans v.symm⟩)).trans ih

def fromIndex (x : State) (i : ℕ) : State := fun j => if i ≤ j then x j else false

theorem active_after {t : ℕ} (h : t ∈ active N (fromIndex x i)) : i ≤ t := by
  by_contra! lt
  have e := (mem_active.mp h).2
  simp [fromIndex,lt.not_ge] at e

namespace Cube
variable (g : Cube T D hn N p O)

noncomputable def corr (x : State) (i : ℕ) :=
  cv (g.v x).w * (cv (g.v (fromIndex x i)).w)⁻¹

theorem corr_next (x : State) (hi : On N i) :
    (g.corr x i)⁻¹ * g.corr x (i+1) =
      jump (cv (O.pre i)) (cv (O.phase p i)^n) (x i) := by
  have eq : fromIndex x i = Function.update (fromIndex x (i+1)) i (x i) := by
    ext j
    by_cases e : j=i
    · subst j;simp [fromIndex]
    · rw [Function.update_of_ne e]
      simp only [fromIndex,show i+1 ≤ j ↔ i ≤ j by omega]
  have ini : fromIndex x (i+1) i = false := by simp [fromIndex]
  unfold corr
  rw [eq]
  cases st : x i with
  | false =>
    rw [← ini,Function.update_eq_self,inv_mul_cancel,ini]
    rfl
  | true =>
    obtain ⟨pre,ph⟩ := g.past_phase (x:=fromIndex x (i+1)) hi
      (fun _ h => active_after h)
    rw [(g.next hi ini).jump_eq,← pre,← ph]
    group

theorem retained11 (x : State) (hi : On N i) :
    ∃ Q, Pair.Cut (g.v x).w (signedRoot (O.phase p i) (x i)) Q ∧
      ((g.v x).s i).start ≤ Q.length ∧ Q.length+p i ≤ ((g.v x).s i).stop ∧
      cv Q = g.corr x i * cv (O.pre i) * cv (offset (O.phase p i) (x i)) := by
  obtain ⟨P,h,l,r,u⟩ := g.seed (x:=fromIndex x i) hi (fun _ => active_after)
  have back := g.back_left (x:=fromIndex x i) (y:=x) hi
    (fun j _ e => by unfold fromIndex at e; split at e <;> simp_all)
    (fun j _ hj => by simp [fromIndex,hj])
  obtain ⟨Q,cut,ql,qr,_,v⟩ := Back.shift T back ((g.valid _).bar i hi).bound
    ((g.valid x).bar i hi).bound h (by split <;> omega) r
  simp only [fromIndex,le_refl,ite_true] at u cut
  refine ⟨Q,cut,ql,qr,?_⟩
  rw [v,u,← mul_assoc]
  rfl

theorem retained (x : State) (hi : On N i) :
    ∃ Q, Pair.Cut (g.v x).w (signedRoot (O.phase p i) (x i)) Q ∧
      cv Q = g.corr x i * cv (O.pre i) * cv (offset (O.phase p i) (x i)) := by
  obtain ⟨Q,h,_,_,eq⟩ := g.retained11 x hi
  exact ⟨Q,h,eq⟩
end Cube
end Burnside253.Paths.Track
