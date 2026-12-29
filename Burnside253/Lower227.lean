-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lower227Class

/-! # Priority normalization at 227

Every class admits a unique result. The ordinary computation is defined
exactly on strip n−144, which at n=227 is strip 81. Normalization on
a general word uses any core representative. -/

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

namespace Decided

theorem exists_word227 (hn : 195 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) (X : Wd m) :
    ∃ Z, Decided T X Z := by
  obtain ⟨U,hu,e⟩ := (Paths.Bridge.project (T:=T) (D:=withRoots T) (by omega) rfl).representative X
  obtain ⟨Z,h⟩ := Computed.exists_of_band (q:=41) (by omega) hu
  exact ⟨Z,U,hu,e,h⟩

theorem equal227 [Burnside253.Paths.Hub.Stable T] (c : Decided T X Z) (d : Decided T Y W)
    (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (e : nextClass T X = nextClass T Y) : Z = W := by
  obtain ⟨U,hu,u,a⟩ := c
  obtain ⟨V,hv,v,b⟩ := d
  exact a.on_core227 b hn ho hs hk hu hv (u.trans (e.trans v.symm))

theorem inverse227 [Burnside253.Paths.Hub.Stable T] (c : Decided T X Z) (hn : 195 ≤ n) : Decided T (invRev X) (invRev Z) := by
  obtain ⟨U,hu,u,a⟩ := c
  have h := strip_inv T (withRoots T) (by omega) rfl (q:=41) hu
  obtain ⟨W,b⟩ := Computed.exists_of_band (q:=41) (by omega) h
  refine ⟨invRev U,h,?_,by rw [← a.reflection b rfl];exact b⟩
  unfold nextClass at *
  rw [Tower.cls_invRev,Tower.cls_invRev,u]

theorem result227 (c : Decided T X Z) (hn : 195 ≤ n) :
    Strip T (withRoots T) 44 Z ∧ nextClass T Z = nextClass T X := by
  obtain ⟨U,hu,u,a⟩ := c
  obtain ⟨g,ix,h,tg⟩ := a
  exact ⟨h.solve_strip ix (by omega),((g.reach _).value g.rules.selected).trans u⟩

theorem of_core227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (hx : Core T (withRoots T) X) (c : Decided T X Z)
    (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) : Computed T X Z := by
  obtain ⟨U,hu,u,a⟩ := c
  obtain ⟨_,b⟩ := Computed.exists_of_band (q:=41) (by omega) hx
  rw [a.on_core227 b hn ho hs hk hu hx u]
  exact b

/-- This definition uses choice only to extract the unique output.
An implementation would additionally need an effective old tower. -/
noncomputable def normalize227 (hn : 195 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞))
    (X : Wd m) : Wd m := (exists_word227 hn T X).choose

theorem spec227 (hn : 195 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) (X : Wd m) :
    Decided T X (normalize227 hn T X) := (exists_word227 hn T X).choose_spec


theorem graph227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    Decided T X Z ↔ normalize227 hn T X = Z :=
  ⟨fun c => (spec227 hn T X).equal227 c hn ho hs hk rfl,fun e => e ▸ spec227 hn T X⟩

theorem core_graph227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (hx : Core T (withRoots T) X) : Computed T X Z ↔ normalize227 hn T X = Z :=
  ⟨fun c => (graph227 hn ho hs hk).mp ⟨X,hx,rfl,c⟩,
    fun e => of_core227 hn hx ((graph227 hn ho hs hk).mpr e) ho hs hk⟩

theorem short227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (hx : Short T (withRoots T) X) : normalize227 hn T X = X :=
  (of_core227 hn hx.core (spec227 hn T X) ho hs hk).small227 hn
    (widen (p:=41) hx.core (by decide)) hx.2

theorem invert227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (X : Wd m) : normalize227 hn T (invRev X) = invRev (normalize227 hn T X) :=
  (graph227 hn ho hs hk).mp ((spec227 hn T X).inverse227 hn)

theorem basic227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    Basic T {carrier T (Set.range (normalize227 hn T)) with can := normalize227 hn T} := by
  refine ⟨Paths.Bridge.forms_for (by decide : 44 ≤ 104) (by omega) rfl (normalize227 hn T) (fun X => widen ((spec227 hn T X).result227 hn).1 (by decide))
    (fun X => ((spec227 hn T X).result227 hn).2)
    (fun X Y => (spec227 hn T X).equal227 (spec227 hn T Y) hn ho hs hk)
    (invert227 hn ho hs hk) (fun _ => short227 hn ho hs hk) hs,?_⟩
  exact fun X h => ⟨X,short227 hn ho hs hk h⟩

theorem range_iff227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    Z ∈ Set.range (normalize227 hn T) ↔ ∃ U, Core T (withRoots T) U ∧ Computed T U Z := by
  constructor
  · rintro ⟨X,rfl⟩
    obtain ⟨U,u,_,c⟩ := spec227 hn T X
    exact ⟨U,u,c⟩
  · rintro ⟨U,u,c⟩
    exact ⟨U,(core_graph227 hn ho hs hk u).mp c⟩

end Decided

theorem Computed.decided225 [Burnside253.Paths.Hub.Stable T] (c : Computed T X Z) (hn : 195 ≤ n) (ho : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k) : Decided T X Z := by
  obtain @⟨N,p,O,one,A,g,ix,h,tg⟩ := c
  let x := Sweep.keepTarget A n zero
  have hx : Core T (withRoots T) (g.v x).w := h.keep_core ix (by omega) zero
  have cls := (g.reach x).value g.rules.selected
  refine ⟨_,hx,cls,?_⟩
  have aux (U W : Wd m) (d : Computed T U W) (eq : (g.v x).w = U) :
      Computed T (g.v x).w (g.v (Incoming.solve A n)).w := by
    obtain ⟨f,iy,hf,tf⟩ := d
    rw [h.independent208 Stable.mix hf hn ix iy eq listCode_injective ho hs hk tg tf,eq]
    exact .make f iy hf tf
  obtain ⟨W,d⟩ := Computed.exists_of_band (q:=41) (by omega) hx
  exact aux _ W d rfl

namespace Decided
variable (hn : 195 ≤ n)
    (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)

noncomputable abbrev rule227 (hn : 195 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) :=
  normalize227 hn T

noncomputable abbrev language227 (hn : 195 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) :=
  Set.range (rule227 hn T)

include hn ho hs hk

theorem band227 [Burnside253.Paths.Hub.Stable T] :
    Computed T X Z ↔ Track.Flexible T (by omega) X ∧ rule227 hn T X = Z := by
  constructor
  · intro c
    exact ⟨c.input (by omega),(graph227 (by omega) ho hs hk).mp (c.decided225 (by omega) ho hs hk)⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨W,c⟩ := (Computed.domain (by omega)).mpr s
    have e := (graph227 (by omega) ho hs hk).mp (c.decided225 (by omega) ho hs hk)
    suffices rule227 hn T X = W by rw [this];exact c
    exact e

theorem compare227 [Burnside253.Paths.Hub.Stable T] (c : Computed T X Z) (d : Computed T Y W) :
    nextClass T X = nextClass T Y ↔ Z = W := by
  have a := c.decided225 (by omega) ho hs hk
  have b := d.decided225 (by omega) ho hs hk
  refine ⟨a.equal227 b (by omega) ho hs hk,?_⟩
  rintro rfl
  exact ((a.result227 (by omega)).2.symm.trans (b.result227 (by omega)).2)

theorem fixed227 [Burnside253.Paths.Hub.Stable T] : X ∈ language227 hn T ↔ Computed T X X := by
  rw [band227 hn ho hs hk]
  constructor
  · rintro ⟨Y,rfl⟩
    have a := spec227 (by omega : 195 ≤ n) T Y
    obtain ⟨s,e⟩ := a.result227 (by omega)
    exact ⟨Track.Flexible.of_strip (by omega) (widen s (by omega)),(spec227 (by omega) T _).equal227 a (by omega) ho hs hk e⟩
  · exact fun h => ⟨X,h.2⟩

end Decided
end Burnside253.Paths.Hub
