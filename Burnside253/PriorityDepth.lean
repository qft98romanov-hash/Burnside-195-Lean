-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexLocal

/-! For the left cut position, two consecutive prefix classes suffice.
No comparison with the mark to the right is used. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {F : Roots (Fin m × Bool)} {I J : Span} {p q : ℕ}
    {U V A B P Q P' Q' M H K : Wd m}
local notation "cv" => T.toTower.cls k

namespace Bridge
theorem depth_le (a : Bar F (P++M++U) p I) (b : Bar F (P'++M++V) p J)
    (l : P.length < I.start) (r : P'.length < J.start)
    {s : ℕ} (room : s+p ≤ M.length)
    (u : I.start ≤ P.length+s) (_v : J.start ≤ P'.length+s)
    (u' : P.length+s+p ≤ I.stop) (v' : P'.length+s+p ≤ J.stop) :
    I.start-P.length ≤ J.start-P'.length := by
  by_contra! bad
  have pos := a.pos
  obtain ⟨_,x,_,xp,h⟩ := a
  obtain ⟨_,y,_,yp,g⟩ := b
  let t := I.start-P.length-1
  have e : P.length+t+1=I.start := by unfold t;omega
  have le : J.start ≤ P'.length+t := by unfold t;omega
  apply h.left _ e
  calc
    _ = M[t]? := at_middle _ _ _ (by omega)
    _ = (P'++M++V)[P'.length+t]? := (at_middle _ _ _ (by omega)).symm
    _ = some (y.letter (P'.length+t)) := g.at_pos _ le (by omega)
    _ = some (y.letter (P'.length+(t+p))) := by rw [← Nat.add_assoc,← yp,y.periodic]
    _ = (P'++M++V)[P'.length+(t+p)]? := (g.at_pos _ (by omega) (by omega)).symm
    _ = M[t+p]? := at_middle _ _ _ (by omega)
    _ = (P++M++U)[P.length+(t+p)]? := (at_middle _ _ _ (by omega)).symm
    _ = some (x.letter (P.length+(t+p))) := h.at_pos _ (by omega) (by omega)
    _ = _ := by rw [← Nat.add_assoc,← xp,x.periodic]

theorem depth (a : Pair.Gate (T.Can k) A) (b : Pair.Gate (T.Can k) B)
    (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (pu : Pair.Cut U A P) (qu : Pair.Cut U B Q)
    (pv : Pair.Cut V A P') (qv : Pair.Cut V B Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k} (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q)
    (hu : Bar F U p I) (hv : Bar F V p J)
    (lu : P.length < I.start) (lv : P'.length < J.start)
    (cu : I.start ≤ Q.length) (cv' : J.start ≤ Q'.length)
    (du : Q.length+p ≤ I.stop) (dv : Q'.length+p ≤ J.stop)
    (len : p ≤ B.length) : Q.length-I.start = Q'.length-J.start := by
  obtain ⟨H,eq,eq'⟩ := a.interval b u v pu qu pv qv (by omega) pl ql
  obtain ⟨X,xx⟩ := qu
  obtain ⟨Y,yy⟩ := qv
  subst Q Q'
  simp only [List.length_append] at cu cv' du dv ⊢
  rw [xx,List.append_assoc P H] at hu
  rw [yy,List.append_assoc P' H] at hv
  have room := Nat.add_le_add_left len H.length
  rw [← List.length_append] at room
  have l := depth_le hu hv lu lv room cu cv' du dv
  have r := depth_le hv hu lv lu room cv' cu dv du
  omega
end Bridge
end Burnside253.Paths.Track
