-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapRank

namespace Burnside253
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Paths Paths.Hub Paths.Track Paths.WindowTurn

def NarrowStep195 : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 195 10 0 ((j+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (j+1) → Mix T → Splice6 T → NearPay T → NoHush T (by decide)

theorem reduced_of_narrow (last : NarrowStep195) : ReducedStep 195 := by
  intro j T T' sel mix six near can rels
  have lb : 195 ≤ 195 := le_rfl
  have odd : 195%2=1 := by decide
  have pos := Nat.succ_pos j
  letI : Stable T := ⟨mix,lb,odd,sel,pos⟩
  letI : Splice6 T := six
  have product : PreviousProduct T lb := previous_product lb odd sel pos mix six near
  have quiet : QuietClear T lb := quiet_clear lb odd sel pos mix six near
  intro F H R a S X Y U b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q
    r cut hp hq hm sub large hb lt fr recov sh wide cap ss be g bad rest
  have bounds : 92*a.length ≤ H.length ∧ H.length ≤ 94*a.length := by
    rcases rest with ⟨_,_,_,_,lo,hi,_⟩|⟨_,_,_,lo,hi,_⟩ <;> omega
  exact narrow_rank mix lb odd sel pos can rels quiet product (last j T sel mix six near)
    r sub large hb lt recov bounds.1 bounds.2 (by omega)

theorem at195_of_narrow (last : NarrowStep195) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 195}) := by
  exact at195_of_step (reduced_of_narrow last)

#print axioms reduced_of_narrow
#print axioms at195_of_narrow
end Burnside253
