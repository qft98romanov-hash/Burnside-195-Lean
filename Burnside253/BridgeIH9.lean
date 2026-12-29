-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgeClass

/-! Nontriviality of all nonempty subwords of words in strip 44.
The two end corrections in the old canonical form are absorbed by
the end credits. No global 81- or 101-strip chart is required. -/
namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y U V L R : Wd m}

theorem trim_ends (hn : 195 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : X ∈ T.Can k) (eq : X = L++V++R)
    (fl : Fits (roots D n) 20 L) (fv : Fits (roots D n) (n+44) V)
    (fr : Fits (roots D n) 20 R) (ne : X ≠ []) :
    ∃ Y, Core T D Y ∧ (setData T D).toTower.cls (k+1) X =
      (setData T D).toTower.cls (k+1) Y ∧ Y ≠ [] := by
  obtain ⟨N,p,O,rfl,v,c,ix⟩ := initial_ends hn sel hx eq fl fv fr
  let g := Cube227.make (rules227 sel) v
  obtain ⟨f,h,_⟩ := g.frames ix (fun _ _ _ => false)
  have sh := h.sheet205 hn hx c
  let A := f
  let y := Sweep.target A zero
  have fit := sh.fit y 41 le_rfl (Sweep.target_core sh.good zero)
  refine ⟨_,fit,((g.reach y).value sel).symm,?_⟩
  intro empty
  have off : ∀ i, ¬ On N i := by
    intro i hi
    have a := (g.valid y).bar i hi
    have no := a.bound
    rw [empty,List.length_nil] at no
    have := a.1
    have := a.pos
    unfold Square.Span.stop at no
    omega
  rw [g.agree (y:=zero) (fun i hi => (off i hi).elim),g.start] at empty
  exact ne empty

theorem subword (hn : 195 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hs : Selection.UpTo T k) (hx : Strip T D 44 X) (sub : U <:+: X) (ne : U ≠ []) :
    FreeGroup.mk U ∉ (setData T D).toTower.N (k+1) := by
  have nz : T.can k U ≠ [] := by
    intro e
    apply T.ih9 k le_rfl X U hx.1 sub ne
    have hm := (T.ih8 k le_rfl [] U).mpr
      ((T.toTower.can_nil (by omega) le_rfl).trans e.symm)
    simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using hm
  obtain ⟨L,V,R,b,l,v,t⟩ := subshape T D (by omega) sel hx.1 sub hx.2
  obtain ⟨Z,hz,eq,nze⟩ := trim_ends hn sel (T.toTower.can_mem _ le_rfl _) b l v t nz
  have e : (setData T D).toTower.cls (k+1) U =
      (setData T D).toTower.cls (k+1) (T.can k U) :=
    QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _))
  intro bad
  have eq0 : (setData T D).toTower.cls (k+1) [] = (setData T D).toTower.cls (k+1) U :=
    QuotientGroup.eq.mpr (by
      simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using bad)
  apply (project hn sel).nonempty hs (panel_of_core hz) nze
  have test := QuotientGroup.eq.mp (eq0.trans (e.trans eq))
  simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using test

theorem forms_for {q : ℕ} (hq : q ≤ 104) (hn : 195 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (f : Wd m → Wd m) (out : ∀ X, Strip T D 44 (f X))
    (cls : ∀ X, (setData T D).toTower.cls (k+1) (f X) = (setData T D).toTower.cls (k+1) X)
    (congr : ∀ X Y, (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) Y →
      f X = f Y)
    (symm : ∀ X, f (invRev X) = invRev (f X))
    (small : ∀ X, (X ∈ T.Can k ∧ Fits (roots D n) (n-q) X) → f X = X)
    (hs : Selection.UpTo T k) :
    Step.Canonical T {D with Can := Set.range f, can := f} := by
  have fixes (X : Wd m) : f (f X) = f X := congr _ _ (cls X)
  refine ⟨sel,?_,?_,?_,?_,?_,symm,?_,?_⟩
  · intro X
    exact congr _ _ (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl X)))
  · change Set.range f = f '' T.Can k
    ext A
    constructor
    · rintro ⟨X,rfl⟩
      exact ⟨f X,(out X).1,fixes X⟩
    · rintro ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
  · change Set.range f ⊆ T.Can k
    rintro _ ⟨X,rfl⟩
    exact (out X).1
  · intro X old bound
    refine ⟨X,small X ⟨old,?_⟩⟩
    intro a ha u sub pow
    have len := bound a u ha pow sub
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right a.length hq
    omega
  · rintro _ ⟨X,rfl⟩
    exact fixes X
  · intro X Y
    change (FreeGroup.mk X)⁻¹ * FreeGroup.mk Y ∈ (setData T D).toTower.N (k+1) ↔ f X = f Y
    constructor
    · intro h
      exact congr _ _ (QuotientGroup.eq.mpr h)
    · intro h
      exact QuotientGroup.eq.mp ((cls X).symm.trans (by rw [h];exact cls Y))
  · rintro _ U ⟨X,rfl⟩ sub ne
    exact subword hn sel hs (out X) sub ne

end Burnside253.Paths.Bridge
