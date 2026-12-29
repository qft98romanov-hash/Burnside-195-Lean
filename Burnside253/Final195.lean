-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Advance.Ball
import Burnside253.HushEnd

namespace Burnside253
open BurnsideOdd Paths Paths.Hub Paths.WindowTurn
universe u

theorem narrow_195 : NarrowStep195 := by
  intro j T sel mix six near
  letI : Stable T := ⟨mix,by decide,by decide,sel,Nat.succ_pos j⟩
  letI : Splice6 T := six
  intro L E R U M V D X Z P F G a Q prep left right pre suf ml mr structured win ha word late early room calm
  exact hush_impossible prep le_rfl left right pre suf ml mr structured win ha word late early room calm

theorem reduced_195 : ReducedStep 195 := reduced_of_narrow narrow_195

theorem infinite195 :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
       {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 195}) :=
  at195_of_narrow narrow_195

theorem Binary.direct195 : Infinite (Burnside 2 195) :=
  Binary.infinite_binary 195 le_rfl (by decide) rfl reduced_195

theorem Binary.ball195 (r : ℕ) :
    ∃ f : (Fin r → Bool) → Wd 2, (∀ x, (f x).length = 2*r ∧ FreeGroup.IsReduced (f x)) ∧
      Function.Injective (fun x => Binary.image 195 (f x)) :=
  Binary.binary_ball 195 le_rfl (by decide) rfl reduced_195 r

theorem Direct.power75 :
    Set.InjOn (Binary.image 195) {w : Wd 2 | FreeGroup.IsReduced w ∧ Direct.Avoids 75 w} :=
  Direct.separation75 reduced_195

theorem Direct.normal195 :
    Set.InjOn (Binary.image 195) {w : Wd 2 | First.NF 195 w ∧ w.length ≤ 151} :=
  Direct.normal_ball 195 le_rfl (by decide) rfl reduced_195

theorem Direct.reduced195 :
    Set.InjOn (Binary.image 195) {w : Wd 2 | FreeGroup.IsReduced w ∧ w.length ≤ 97} := by
  apply (Direct.reduced_ball 195 le_rfl (by decide) rfl reduced_195).mono
  rintro w ⟨red,le⟩
  exact ⟨red,by omega⟩

theorem infinite_multiples195 (ι : Type u) [Nontrivial ι] (n : ℕ)
    (dv : 195 ∣ n) : Infinite (FreeGroup ι ⧸ powersOn ι n) := by
  classical
  obtain ⟨x,y,h⟩ := exists_pair_ne ι
  let f (i : ι) : Fin 2 := if i=x then 0 else 1
  have onto : Function.Surjective f := by
    intro j
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact ⟨x,by simp [f]⟩
    · exact ⟨y,by simp [f,h.symm]⟩
  exact infinite_of_basis_map onto dv infinite195

theorem infinite_all_bases195 (ι : Type u) [Nontrivial ι] :
    Infinite (FreeGroup ι ⧸ Subgroup.normalClosure {g : FreeGroup ι | ∃ x, g = x ^ 195}) :=
  infinite_multiples195 ι 195 (dvd_refl _)

#print axioms infinite195
#print axioms Binary.direct195
#print axioms Direct.power75
#print axioms infinite_all_bases195
end Burnside253

