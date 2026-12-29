-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgeFront

/-! The post-image of the common target belongs to each of the newly
indexed cubes. Only the three endpoint bounds are used. -/
namespace Burnside253.Paths.Bridge.Panel
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {x y : State}
variable (P Q : Panel T D)

theorem post_lift (z : Fin m × Bool) (hx : Strip T D 61 (P.w x))
    (eq : T.can k (P.w x ++ [z]) = Q.w zero) :
    ∃ y, T.can k (P.w (Sweep.target P.A x) ++ [z]) = Q.w y := by
  let t := Sweep.target P.A x
  have aux : ∀ i, i ≤ P.A.length → ∃ y,
      T.can k (P.w (mix x t i) ++ [z]) = Q.w y ∧
      ∀ a, live P.A a → a ≤ i → ∀ b, live Q.A b → Q.s zero b ≤ P.s x a → y b = false := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      refine ⟨zero,?_,fun _ _ _ _ _ _ => rfl⟩
      rw [Sweep.mix_last (Sweep.target_out P.A x)]
      exact eq
    | of_succ i hi ih =>
      obtain ⟨y,e,prior⟩ := ih
      have l : live P.A (i+1) := ⟨Nat.succ_pos _,hi⟩
      have update : mix x t i = Function.update (mix x t (i+1)) (i+1) (t (i+1)) :=
        Sweep.mix_update (Nat.succ_pos _)
      have v : mix x t (i+1) (i+1) = x (i+1) := by simp [mix]
      by_cases ne : x (i+1) = t (i+1)
      · refine ⟨y,?_,fun a ha h => prior a ha (by omega)⟩
        rw [update,← ne,← v,Function.update_eq_self];exact e
      obtain ⟨j,hj,b,per,st,pre⟩ := P.post_find Q z eq l ne
      have le : ∀ a, a ≤ j → live Q.A a → Q.s zero a ≤ Q.s zero j := by
        intro a h ha
        rcases lt_or_eq_of_le h with lt|rfl
        · exact ((Q.g.valid zero).lt _ _ (Q.h.isOn.mp ha) (Q.h.isOn.mp hj) lt).le
        · exact le_rfl
      have hz (a) (h : a ≤ j) (ha : live Q.A a) : y a = false :=
        prior _ l le_rfl _ ha ((le _ h ha).trans st.ge)
      -- The exterior bit is irrelevant. The construction below keeps it false.
      have same : P.key (mix x t (i+1)) (i+1) = Q.key y j := by
        have old := (P.support l ne).1
        have first := P.front (x:=x) (y:=mix x t (i+1)) l (by omega) (by
          intro a h; simp [mix,h])
        have eqv : Q.g.v (Function.update y 0 false) = Q.g.v y := by
          apply Q.g.agree
          intro a ha
          exact Function.update_of_ne (show a ≠ 0 by have := ha.1;omega) _ _
        have last := Q.front (x:=zero) (y:=Function.update y 0 false) hj b (by
          intro a h
          by_cases e : a = 0
          · rw [e,Function.update_self];rfl
          rw [Function.update_of_ne e,hz a h ⟨by omega,h.trans hj.2⟩];rfl)
        simp only [key,s,Panel.b,w,eqv] at last
        exact first.symm.trans ((Prod.ext st pre).trans last)
      refine ⟨Function.update y j true,?_,?_⟩
      · have diff : t (i+1) = !(mix x t (i+1) (i+1)) := by
          rw [v]
          cases a : x (i+1) <;> cases b : t (i+1) <;> simp_all
        rw [update,diff]
        exact P.act_at Q z (P.wide hx _) l hj (hz j le_rfl hj) e per same
      · intro a ha low b hb sb
        have left : P.s x a < P.s x (i+1) :=
          (P.g.valid x).lt _ _ (P.h.isOn.mp ha) (P.h.isOn.mp l) (by omega)
        rw [Function.update_of_ne (show b ≠ j by rintro rfl;omega)]
        exact prior _ ha (by omega) _ hb sb
  obtain ⟨y,eq,_⟩ := aux 0 (Nat.zero_le _)
  rw [Sweep.mix_zero (Sweep.target_out P.A x)] at eq
  exact ⟨y,eq⟩

end Burnside253.Paths.Bridge.Panel
