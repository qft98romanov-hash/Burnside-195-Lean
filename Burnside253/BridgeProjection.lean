-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgePair

/-! Attach a core word to each word in the chart. Any chosen
panel containing the word contains its attachment as well. -/
namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y Z U V : Wd m} {x y : State}

theorem Panel.core_for (P : Panel T D) :
    ∃ X, Core T D X ∧ ∀ (Q : Panel T D) (y : State), Q.w y = P.w zero →
      ∃ z, Q.w z = X := by
  have hn := P.lb
  have st : Strip T D 61 (P.w zero) := by rw [P.start];exact P.initial.1
  obtain ⟨a,b,path⟩ := Sweep.core_keep_width P.sheet.good (by omega) (by decide)
    (P.sheet.reads.width st)
  refine ⟨P.w a,P.sheet.fit _ 41 le_rfl b,?_⟩
  intro Q y ey
  clear b
  induction path with
  | refl => exact ⟨y,ey⟩
  | tail _ e ih =>
    obtain ⟨c,ec⟩ := ih
    obtain ⟨hs,_,i,hi,big,rfl⟩ := e
    obtain ⟨L,U,R,a,S,eq,_,p,u,rt,occ,pow,out⟩ :=
      P.sheet.turn_at (hs.mono (by omega)) hi
    rw [p,u] at big
    exact Q.follow (x:=c) (by rw [ec];exact P.sheet.fit _ 103 (by decide) hs)
      (ec.trans eq) rt occ pow (.inl (by omega)) out

abbrev CoreWord (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  {X : Wd m // Core T D X}

def Direct (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (X Y : CoreWord T D) := Together T D X.val Y.val

abbrev Linked (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  Relation.EqvGen (Direct T D)

abbrev Point (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  Quot (Direct T D)

abbrev tag (U : CoreWord T D) : Point T D := Quot.mk _ U

theorem tag_eq {U V : CoreWord T D} (h : tag U = tag V) : Linked T D U V :=
  Quot.eqvGen_exact h

theorem Together.sound (e : Together T D X Y) :
    (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) Y ∧
    (X = [] ↔ Y = []) := by
  obtain ⟨P,x,y,rfl,rfl⟩ := e
  exact ⟨(P.value x).trans (P.value y).symm, P.empties x y,P.empties y x⟩

theorem tag_sound {U V : CoreWord T D} (h : tag U = tag V) :
    (setData T D).toTower.cls (k+1) U.val = (setData T D).toTower.cls (k+1) V.val ∧
    (U.val = [] ↔ V.val = []) := by
  have p := tag_eq h
  clear h
  induction p with
  | rel _ _ e => exact Together.sound e
  | refl => exact ⟨rfl,Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1,ih.2.trans ih'.2⟩

theorem nil_core (hn : 195 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :
    Core T D [] := by
  constructor
  · have h := T.toTower.can_mem k le_rfl []
    rwa [T.toTower.can_nil (by omega) le_rfl] at h
  · intro a ha u hu _
    have := hu.length_le
    simp at this
    simp [this]

structure Projection (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) where
  lb : 195 ≤ n
  sel : D.Rel = Selection.nextRel T k
  lift : Wd m → CoreWord T D
  common : ∀ X, PanelWord T D X → ∀ (Q : Panel T D) (y : State), Q.w y = X →
    ∃ z, Q.w z = (lift X).val

noncomputable def project (hn : 195 ≤ n) (sel : D.Rel = Selection.nextRel T k) : Projection T D := by
  classical
  have h (X : Wd m) : ∃ U : CoreWord T D, PanelWord T D X →
      ∀ (Q : Panel T D) (y : State), Q.w y = X → ∃ z, Q.w z = U.val := by
    by_cases hx : PanelWord T D X
    · obtain ⟨P,rfl⟩ := Panel.create hn sel hx
      obtain ⟨U,u,e⟩ := P.core_for
      exact ⟨⟨U,u⟩,fun _ => e⟩
    · exact ⟨⟨_,nil_core hn T D⟩,fun a => (hx a).elim⟩
  exact ⟨hn,sel,fun X => (h X).choose,fun X => (h X).choose_spec⟩

namespace Projection
variable (r : Projection T D)

abbrev code (X : Wd m) : Point T D := tag (r.lift X)

theorem attached (h : PanelWord T D X) : Together T D X (r.lift X).val := by
  obtain ⟨P,x⟩ := Panel.create r.lb r.sel h
  obtain ⟨z,e⟩ := r.common _ h P _ x
  exact ⟨P,_,_,x,e⟩

theorem same (a : PanelWord T D X) (b : PanelWord T D Y)
    (e : Together T D X Y) : r.code X = r.code Y := by
  obtain ⟨P,x,y,ex,ey⟩ := e
  obtain ⟨u,eu⟩ := r.common _ a P x ex
  obtain ⟨v,ev⟩ := r.common _ b P y ey
  exact Quot.sound (show Direct T D (r.lift X) (r.lift Y) from ⟨P,u,v,eu,ev⟩)

theorem tag_code (U : CoreWord T D) : tag U = r.code U.val :=
  Quot.sound (show Direct T D U (r.lift U.val) from r.attached (panel_of_core U.property))

theorem onto (q : Point T D) : ∃ U : CoreWord T D, r.code U.val = q := by
  obtain ⟨U,rfl⟩ := Quot.exists_rep q
  exact ⟨U,(r.tag_code U).symm⟩

noncomputable def rep (q : Point T D) : Wd m := (r.onto q).choose.val

theorem spec (q : Point T D) : Core T D (r.rep q) ∧ r.code (r.rep q) = q :=
  ⟨(r.onto q).choose.property,(r.onto q).choose_spec⟩

end Projection
end Burnside253.Paths.Bridge
