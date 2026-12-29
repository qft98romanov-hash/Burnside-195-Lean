-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgeProjection

/-! Prefix and suffix extensions compare only canonicals at their
actual endpoints. Between the endpoints the proof uses core words. -/
namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y Z U V : Wd m} {x y : State}
local notation "Letter" => Fin m × Bool

namespace Projection
variable (r : Projection T D)

include r in
theorem post_core (hx : Core T D X) (z : Letter) :
    PanelWord T D (T.can k (X++[z])) :=
  by
    obtain ⟨P,U,V,he,hout,_,hv⟩ := tails T D (by have := r.lb;omega) r.sel hx.1 z
    exact panel_of_tail (T.toTower.can_mem _ le_rfl _) hout
      (hx.2.infix (show P <+: X from ⟨_,he.symm⟩).isInfix) hv

include r in
theorem reverse (hx : PanelWord T D X) : PanelWord T D (invRev X) :=
  hx.inv (by have := r.lb;omega) r.sel

theorem post_together (z : Letter) (hx : PanelWord T D X) (hy : PanelWord T D Y)
    (e : Together T D X Y) (a : PanelWord T D (T.can k (X++[z])))
    (b : PanelWord T D (T.can k (Y++[z]))) :
    r.code (T.can k (X++[z])) = r.code (T.can k (Y++[z])) := by
  obtain ⟨P,x,y,rfl,rfl⟩ := e
  let v : State := fun i => if live P.A i then y i else x i
  have yv : P.w v = P.w y := P.sheet.same _ _ (fun _ h => by simp [v,h])
  have eq : Sweep.target P.A x = Sweep.target P.A v :=
    Sweep.target_eq_of_out (fun _ h => by simp [v,h])
  obtain ⟨Q,qa⟩ := Panel.create r.lb r.sel a
  obtain ⟨R,rb⟩ := Panel.create r.lb r.sel b
  obtain ⟨u,eu⟩ := P.post_lift Q z hx.1 qa.symm
  obtain ⟨w,ew⟩ := P.post_lift R z (x:=v) (by rw [yv];exact hy.1) (by rw [yv,rb])
  rw [← eq] at ew
  have core := r.post_core (P.target x) z
  exact (r.same a core ⟨Q,zero,u,qa,eu.symm⟩).trans
    (r.same core b ⟨R,w,zero,ew.symm,rb⟩)

theorem on_link {f : Wd m → Point T D}
    (step : ∀ X Y, PanelWord T D X → PanelWord T D Y → Together T D X Y →
      f X = f Y) (eq : r.code X = r.code Y)
    (hx : PanelWord T D X) (hy : PanelWord T D Y) : f X = f Y := by
  have walk : ∀ A B, Linked T D A B → f A.val = f B.val := by
    intro A B path
    induction path with
    | rel a b e =>
      exact step _ _ (panel_of_core a.property)
        (panel_of_core b.property) e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have bridge (A : Wd m) (ha : PanelWord T D A) : f A = f (r.lift A).val :=
    step _ _ ha (panel_of_core (r.lift A).property) (r.attached ha)
  exact (bridge X hx).trans ((walk _ _ (tag_eq eq)).trans (bridge Y hy).symm)

theorem inverse (hx : PanelWord T D X) (hy : PanelWord T D Y) (eq : r.code X = r.code Y) :
    r.code (invRev X) = r.code (invRev Y) := by
  apply r.on_link (f:=fun Z => r.code (invRev Z)) _ eq hx hy
  rintro _ _ a b ⟨P,x,y,rfl,rfl⟩
  exact r.same (r.reverse a) (r.reverse b) (P.mirror x y)

theorem post (z : Letter) (hx : PanelWord T D X) (hy : PanelWord T D Y)
    (e : r.code X = r.code Y) (a : PanelWord T D (T.can k (X++[z])))
    (b : PanelWord T D (T.can k (Y++[z]))) :
    r.code (T.can k (X++[z])) = r.code (T.can k (Y++[z])) := by
  let f : Wd m → Point T D := fun A => r.code (T.can k (A++[z]))
  have walk : ∀ A B, Linked T D A B → f A.val = f B.val := by
    intro A B path
    induction path with
    | rel a b e =>
      exact r.post_together z (panel_of_core a.property)
        (panel_of_core b.property) e
        (r.post_core a.property _) (r.post_core b.property _)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have bridge (A : Wd m) (ha : PanelWord T D A) (c : PanelWord T D (T.can k (A++[z]))) :
      f A = f (r.lift A).val :=
    r.post_together z ha (panel_of_core (r.lift A).property) (r.attached ha)
      c (r.post_core (r.lift A).property _)
  exact (bridge X hx a).trans ((walk _ _ (tag_eq e)).trans (bridge Y hy b).symm)

open First in
theorem pre (z : Letter) (hx : PanelWord T D X) (hy : PanelWord T D Y)
    (e : r.code X = r.code Y) (a : PanelWord T D (T.can k (z::X)))
    (b : PanelWord T D (T.can k (z::Y))) :
    r.code (T.can k (z::X)) = r.code (T.can k (z::Y)) := by
  have eq (A : Wd m) : T.can k (invRev A++[li z]) = invRev (T.can k (z::A)) := by
    rw [← T.ih7 _ le_rfl,show z::A = [z]++A from rfl,FreeGroup.invRev_append]
    rfl
  have aa : PanelWord T D (T.can k (invRev X++[li z])) := by rw [eq];exact r.reverse a
  have bb : PanelWord T D (T.can k (invRev Y++[li z])) := by rw [eq];exact r.reverse b
  have l := r.inverse aa bb (r.post _ (r.reverse hx) (r.reverse hy) (r.inverse hx hy e) aa bb)
  simpa only [eq,FreeGroup.invRev_invRev] using l

theorem anchored (hx : Core T D X) (hy : Core T D Y) (a : Insertion T 41 X Y) :
    r.code X = r.code Y := by
  have x := panel_of_core hx
  have hn := r.lb
  obtain ⟨P,rfl⟩ := Panel.create hn r.sel x
  obtain ⟨L,M,R,b,S,e,rt,occ,pow,w,res⟩ :=
    Paths.realize r.sel (by omega) (by omega) x.1 a
  have big := Nat.mul_le_mul_right b.length (show 106 ≤ n-41 by omega)
  obtain ⟨y,ey⟩ := P.follow (widen x.1 (by decide)) e rt occ pow
    (.inr ⟨rfl,by omega⟩) res
  exact r.same x (panel_of_core hy) ⟨P,zero,y,rfl,ey⟩

end Projection
end Burnside253.Paths.Bridge
