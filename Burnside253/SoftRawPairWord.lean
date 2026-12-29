-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawPairBase

/-! The returned prefix and the two adjacent choices. In the fixed
operand the gate itself need not survive, but one letter does. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k N N' i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D D' : RankData m}
    {hn : 1 ≤ n} {p p' : ℕ → ℕ} {O O' : Config m}
    {L U R a S X G Y Z P Q b M : Wd m}
    (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')
local notation "cv" => T.toTower.cls k

private theorem return_mult (hi : On N i)
    (word : O.w = Q++ten b++Z)
    (kept : (g.v (patch i false true false)).w = M++ten b++Z) :
    jump (cv (O.pre i)) (cv (O.phase p i)^n) true = cv M * (cv Q)⁻¹ := by
  have cls := g.single_jump hi true
  rw [word,kept,List.append_assoc Q,List.append_assoc M,T.toTower.cls_append,
    T.toTower.cls_append k Q _,←mul_assoc] at cls
  have key := mul_right_cancel cls
  rw [key,mul_inv_cancel_right]

theorem return_word (hi : On N i) (hi' : On N' i)
    (word : O.w = Q++ten b++Z)
    (kept : (g.v (patch i false true false)).w = M++ten b++Z)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (rt : Selection.Root T k b)
    (h : Ready T D' L U R a S) (corr : Corresponds T D' L R S X G Y)
    (init : O'.w = L++U++R) (gate : Q++ten b <+: X) :
    M++(ten b).take 1 <+: (f.v (patch i false true false)).w := by
  have old : M++ten b++Z ∈ T.Can k := kept ▸ (g.valid _).can
  have out := (h.return_prefix f.rules.selected corr rt gate ⟨Z,old⟩).2.2
  have mult := g.return_mult hi word kept
  rw [phase,pr] at mult
  have run : T.can k (M++invRev Q++(L++U++R)) = (f.v (patch i false true false)).w := by
    apply T.toTower.can_eq_of_cls_mem le_rfl (f.valid _).can
    rw [f.single_jump hi',mult,init,T.toTower.cls_append,T.toTower.cls_append k M _,
      T.toTower.cls_invRev]
  rwa [run] at out

theorem return_both (hi : On N i) (hi' : On N' i)
    (word : O.w = Q++ten b++Z)
    (kept : (g.v (patch i false true false)).w = M++ten b++Z)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (rt : Selection.Root T k b)
    (h : Ready T D' L U R a S) (corr : Corresponds T D' L R S X G Y)
    (init : O'.w = L++U++R) (gate : Q++ten b <+: X)
    (next : On N' (i+1)) (hit : (O'.s (i+1)).start = L.length) :
    M++ten b <+: (f.v (patch i false true true)).w := by
  have old : M++ten b++Z ∈ T.Can k := kept ▸ (g.valid _).can
  have mult := g.return_mult hi word kept
  rw [phase,pr] at mult
  have w := f.return_next next h corr init hit
  obtain ⟨C,hc⟩ := gate
  rw [←hc,List.append_assoc (Q++ten b),List.append_assoc (Q++ten b)] at w
  have old' : Q++ten b++(C++G++Y) ∈ T.Can k := by
    rw [←w]
    exact (f.valid _).can
  have new := T.ih11 k le_rfl b M Z Q (C++G++Y) rt.prim rt.red rt.fresh old old' 10 le_rfl
  change M++ten b++(C++G++Y) ∈ T.Can k at new
  have out : (f.v (patch i false true true)).w = M++ten b++(C++G++Y) := by
    apply Bridge.can_eq (f.valid _).can new
    rw [f.return_jump hi',mult,w]
    simp only [T.toTower.cls_append]
    group
  exact ⟨_,out.symm⟩

end Burnside253.Paths.Track.Cube
