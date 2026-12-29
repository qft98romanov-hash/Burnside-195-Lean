-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapShift
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem fresh_overlap (hn : 1 ≤ n) (hc : Selection.Root T k c) (ha : NewFree T a)
    (gx : FracPower c X) (fx : FracPower a X) : X.length < a.length+c.length := by
  by_contra! big
  obtain ⟨u,hit⟩ := fx
  obtain ⟨t,d,eq⟩ := S72.fw_power hc.prim (List.length_pos_iff.mp ha.1.length_pos) gx hit (by omega)
  have one := ha.1 _ _ eq
  rw [one,S41.pow_one] at eq
  apply ha.2.2 (k+1) le_rfl
  rw [setData_rel_succ]
  exact (Selection.root_iff hn).mpr (eq.symm ▸ hc.rotate hn le_rfl t)

theorem fresh_clip (hn : 1 ≤ n) (hc : Selection.Root T k c) (ha : NewFree T a)
    (word : D=P++M++Q) (fa : FracPower a M)
    (read : Reads D (lineOf c hc.prim q) i j)
    (meet : max i P.length ≤ min j (P.length+M.length)) :
    min j (P.length+M.length) - max i P.length < a.length+c.length := by
  obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame word (le_max_right ..) meet (min_le_right ..)
  rw [←sx]
  apply fresh_overlap hn hc ha _ (Sec72.fracPower_infix fa sub)
  apply (frac_iff hc.prim L X R).mpr
  refine ⟨q,?_⟩
  rw [←e]
  refine ⟨by omega,by have := read.bound;omega,?_⟩
  intro x lx ux
  exact read.at_pos x (by omega) (by omega)


#print axioms fresh_clip
end Burnside253.Paths.WindowTurn
