-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/- SPDX-License-Identifier: GPL-3.0-only -/
import Burnside253.First.One

namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d Burnside253.Stage
variable {m n τ : ℕ}

/-- No assumption on the later ranks or the canonical algorithm at those ranks. -/
theorem initial (hn : 3 ≤ n) (ho : n % 2 = 1) (hτ : 5 ≤ τ)
    (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (ht : DecTriv T) :
    ∃ U : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞), U.toTower.RelSpecUpTo 1 ∧ SidesFree U ∧
      U.ExtendsBelow T 1 ∧ (∀ W, U.can 1 W = can1 n W) ∧ (∀ W, W ∈ U.Can 1 ↔ NF n W) := by
  have hT : T.toTower.RelSpecUpTo 0 := relSpecUpTo_zero _
  let D := base T
  have c := canon T hτ hn ho hT
  have sub : ∀ u v, Fr1 T D u → v <:+: u → Fr1 T D v :=
    fun _ _ hu h => ⟨FreeGroup.IsReduced.infix hu.1 h,
      fun a ha ha' hs => hu.2 a ha ha' (hs.trans h)⟩
  have inc : ∀ u, Fr1 T D u → Fr T D u :=
    fun _ hu => ⟨hu.1, fun a ha ha' hs =>
      hu.2 a ha ha' ((TowerFull.pow_prefix_le (show τ - 1 ≤ τ by omega)).isInfix.trans hs)⟩
  have sides : SidesQ T D (Fr1 T D) := by
    intro A B _ _
    rw [(ht A B).1, (ht A B).2.1]
    exact ⟨freeMod_nil' _ (by omega), freeMod_nil' _ (by omega)⟩
  have letters : ExtraLetterWith T D (Fr1 T D) := by
    intro A B _ _
    rw [(ht A B).1, (ht A B).2.1]
    exact ⟨fun _ x _ => fr_run T D rfl (show 1 ≤ τ - 1 by omega) 1 x,
      fun x _ _ => fr_run T D rfl (show 1 ≤ τ - 1 by omega) 1 x⟩
  have mid := dec719_of_nil T D ht c.can_ext c.ih2 (prop719Nil_rank1 T hτ hn ho hT)
  obtain ⟨j, side⟩ := throughQ T D (Fr1 T D) sub inc hT c.relSpec c.can_ext c.ih1 c.ih2
    c.ih4 c.ih6 c.ih7 c.ih8 c.ih9 (ih11_rank1 T hτ hn ho hT)
    (tailFree_rank1 T hτ hn ho hT) mid sides letters
  have st : RankStep T (withDecQ T D (Fr1 T D)) :=
    ⟨j.relSpec, j.can_ext, j.ih1, j.ih2, j.ih4, j.ih6, j.ih7, j.ih8, j.ih9,
      j.ih10, j.ih10_succ, j.ih11, j.ih12, ih13_rank1 T hτ hn ho hT⟩
  have hn1 : 1 ≤ n := by omega
  have h2 : 2 ≤ τ := by omega
  refine ⟨assemble hn1 h2 T hT _ st, assemble_relSpecUpTo hn1 h2 T hT _ st,
    sidesFree_assemble hn1 h2 T hT _ st side, assemble_extends hn1 h2 T hT _ st, ?_, ?_⟩
  · intro W
    change (setData T (withDecQ T D (Fr1 T D))).can (0+1) W = _
    rw [setData_can_succ]
    rfl
  · intro W
    change W ∈ (setData T (withDecQ T D (Fr1 T D))).Can (0+1) ↔ _
    rw [setData_Can_succ]
    exact Iff.rfl

/-- The rank-one seed works for every odd exponent at least three, including
251 and 253. No rank-two construction is assumed here. -/
theorem exists_one (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), U.toTower.RelSpecUpTo 1 := by
  obtain ⟨U,hs,_⟩ := initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  exact ⟨U,hs⟩

end Burnside253.First
