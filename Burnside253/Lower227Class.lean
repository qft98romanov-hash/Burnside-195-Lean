-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lower227Meet
import Burnside253.HubDecided
import Burnside253.CubeCore


/-! # Comparison by class through the core at exponent 227

The projection of each vertex of a path of offset 83 lies in offset 41.
A move is a long turn in at least one orientation. Thus two successive
projections have long paths from one source, and the meeting lemma applies. -/

namespace Burnside253.Paths.Hub.Computed
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

/-- The endpoints of a single panel receive the same ordinary priority
value. The arbitrary-tie solution of the panel gives the intermediate
computation, and both endpoints see all bits needed to reach it. -/
theorem on_panel [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (p : Paths.Bridge.Together T (withRoots T) X Y)
    (c : Computed T X Z) (d : Computed T Y W) : Z = W := by
  obtain ⟨P,u,v,rfl,rfl⟩ := p
  obtain ⟨C,a⟩ := exists_of_band (q:=44) (by omega)
    (P.sheet.fit _ 44 (by decide) (Sweep.output_width P.sheet.good))
  exact (via_lift lb ho hs hk P.h P.sheet.valid c rfl a rfl).trans
    (via_lift lb ho hs hk P.h P.sheet.valid d rfl a rfl).symm

theorem linked_same [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    {U V : Paths.Bridge.CoreWord T (withRoots T)}
    (path : Paths.Bridge.Linked T (withRoots T) U V)
    (c : Computed T U.val Z) (d : Computed T V.val W) : Z = W := by
  induction path generalizing Z W with
  | rel _ _ e => exact on_panel lb ho hs hk e c d
  | refl => exact c.functional d rfl
  | symm _ _ _ ih => exact (ih d c).symm
  | trans _ y _ _ _ ih ih' =>
    obtain ⟨_,b⟩ := exists_of_band (q:=41) (by omega) y.property
    exact (ih c b).trans (ih' b d)

theorem on_core227 [Burnside253.Paths.Hub.Stable T] (c : Computed T X Z) (d : Computed T Y W)
    (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (hx : Core T (withRoots T) X) (hy : Core T (withRoots T) Y)
    (e : nextClass T X = nextClass T Y) : Z = W :=
  linked_same hn ho hs hk
    ((Paths.Bridge.project (T:=T) (D:=withRoots T) (by omega) rfl).linked hs hx hy e) c d

theorem small227 (c : Computed T X Z) (hn : 195 ≤ n) (_hx : Strip T (withRoots T) 83 X)
    (fit : Fits (roots (withRoots T) n) (n-44) X) : Z = X := by
  obtain @⟨N,p,O,one,A,g,ix,h,tg⟩ := c
  have h' : Records227 g.corner A := ⟨h.length,h.period,h.reading,h.tags,h.boost⟩
  have sh := h'.sheet205 (by omega) (by rw [← g.start]; exact (g.valid zero).can) ix.coverage
  have model : Models (roots (withRoots T) n) n (g.corner.v zero).w
      (g.corner.v (Incoming.solve A n)).w := by
    refine ⟨A,sh.valid,?_,fun _ ha _ sub fr lg => sh.covered _ ha sub fr lg,?_⟩
    · intro j hj
      obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := sh.locate zero hj
      exact ⟨a,by rw [← rt_eq T (withRoots T)];exact (at_root sh.selected (by omega)).mpr ra,
        U,⟨L,R,b.symm⟩,fr,p,u⟩
    · intro eq; exact sh.same _ _ (fun j _ => eq j)
  rw [g.corner.start] at model
  exact model.small (by omega) fit

end Burnside253.Paths.Hub.Computed
