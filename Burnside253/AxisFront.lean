-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportChangeOne

/-! Independence from the part of the bit vector strictly to the
right. This also treats the first site, where there is no previous gate. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State swap)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {x y : State}
    (g : Cube T D hn N p O)

theorem corr_first (x : State) : g.corr x 1 = 1 := by
  have e : g.v (fromIndex x 1) = g.v x :=
    g.agree (fun _ h => ite_eq_left h.1)
  rw [corr,e,mul_inv_cancel]

theorem corr_before (hi : On N i) (agree : ∀ j, On N j → j < i → x j = y j) :
    g.corr x i = g.corr y i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.1.ne'
  induction i with
  | zero => rw [g.corr_first,g.corr_first]
  | succ i ih =>
    have h : On N (i+1) := ⟨by omega,by have := hi.2;omega⟩
    have prev := ih h (fun j hj lt => agree j hj (by omega))
    have a := g.corr_next x h
    rw [prev,agree _ h (by omega),← g.corr_next y h] at a
    exact mul_left_cancel a

theorem corr_initial (_hi : On N i) (clean : ∀ j, On N j → j < i → x j = false) :
    g.corr x i = 1 := by
  have e : g.v (fromIndex x i) = g.v x := by
    apply g.agree
    intro j hj
    by_cases h : i ≤ j
    · exact ite_eq_left h
    · rw [fromIndex,ite_eq_right h,clean j hj (by omega)]
  rw [corr,e,mul_inv_cancel]

theorem pre_first (hi : On N 1) (x : State) :
    (g.v x).pre 1 = (g.v (patch 1 false (x 1) false)).pre 1 := by
  by_cases h : ∃ j ∈ active N x, 1 < j
  · obtain ⟨j,mj,lt⟩ := h
    obtain ⟨hj,b⟩ := mem_active.mp mj
    have z := g.next (x:=Function.update x j false) hj (Function.update_self ..)
    rw [Function.update_idem,← b,Function.update_eq_self] at z
    have keep := z.left _ hi lt
    have room := (g.valid (Function.update x j false)).leftRoom hi (j:=j)
      (by rw [active_minus];simp) lt
    have val := keep.take11 room
    rw [keep.same] at val
    have init := congrArg (List.take ((g.v x).s 1).start) val
    simp only [List.take_take,Nat.min_eq_left (Nat.le_add_right ..)] at init
    have same : (g.v x).pre 1 = (g.v (Function.update x j false)).pre 1 := by
      rw [Config.pre,Config.pre,keep.same];exact init.symm
    rw [same,pre_first hi (Function.update x j false),Function.update_of_ne (by omega : 1 ≠ j)]
  · have e : g.v x = g.v (patch 1 false (x 1) false) := by
      apply g.agree
      intro j hj
      by_cases eq : j = 1
      · simp [eq,patch]
      have bit : x j = false := by
        by_contra! k
        have := hj.1
        exact h ⟨j,mem_active.mpr ⟨hj,by cases a : x j <;> simp_all⟩,by omega⟩
      simp [patch,eq,bit]
    rw [e]
termination_by (active N x).card
decreasing_by
  rw [active_minus];exact Finset.card_erase_lt_of_mem mj

end Burnside253.Paths.Track.Cube

