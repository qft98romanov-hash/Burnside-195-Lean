-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurnLiteral
import Burnside253.Trim

/-! Rigidity of the old tail in types 3 and 4. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q K Y V : Wd m}

theorem tail_split249 {Z : Wd m} (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (res : T.can k (P++V++Q) = K++Z) (tail : TurnTail n 10 a U Q Z) :
    (Z <:+ Q ∨ ∃ Y, Z = Y++Q ∧ Y <:+ U ∧ Fits (roots D n) 20 Y) ∨
    (∃ R, U = (List.replicate n a).flatten ++ R ∧ K++Z = P++R++Q) := by
  obtain ⟨s,hs,_,hz⟩ := tail
  rcases le_total Z.length Q.length with l|l
  · exact .inl (.inl (List.suffix_of_suffix_length_le hz (List.suffix_append _ _) l))
  obtain ⟨Y,rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append s Q) hz l
  have sy : Y <:+ U := by
    obtain ⟨J,ej⟩ := hz
    rw [← List.append_assoc] at ej
    exact (show Y <:+ s from ⟨J,List.append_cancel_right ej⟩).trans hs
  by_cases bad : Sec72.Free (roots D n) 10 Y
  · refine .inl (.inr ⟨Y,rfl,sy,?_⟩)
    rw [← nextRoots_eq T D hn sel] at bad ⊢
    intro b hb M sub fr
    have := Sec72.Free.bnd (nextRoots T hn).rotate hb bad M sub fr
    omega
  rw [← List.append_assoc] at res ⊢
  obtain ⟨R,eq,he,_⟩ := literal hn sel rt can occ pre large hv res sy bad
  exact .inr ⟨R,eq,by rw [he]⟩

end Burnside253.Paths.WindowTurn
