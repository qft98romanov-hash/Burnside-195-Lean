-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgeSupport

/-! Based insertions during the right-to-left sweep. For an initial
mark the first eleven periods are unaffected until the sweep reaches
the mark. We work with actual starting positions in the two words. -/
namespace Burnside253.Paths.Bridge.Panel
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
open Square (Bar Span)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {i j q : ℕ} {x y : State}
variable (P : Panel T D)

def key (x : State) (i : ℕ) :=
  (P.s x i,(P.w x).take (P.s x i + 10*P.p i))

theorem margin (hi : live P.A i) (big : 52*P.p i ≤ (P.b x i).width)
    (same : ∀ a, a ≤ i → x a = y a) : 31*P.p i ≤ (P.b y i).width := by
  have l := P.h.length_at hi x
  have r := P.h.length_at hi y
  unfold len at l r
  rw [← same _ (Nat.sub_le _ _),← same _ le_rfl] at r
  have b := (P.sheet.good.table i hi true).col (x (i-1)) (x i) (x (i+1)) (y (i+1))
  rw [show (site P.A i true).p = P.p i from P.h.period i hi] at b
  unfold Panel.b at big ⊢
  omega

theorem switch (hi : live P.A i) (hj : live P.A j) (lt : i < j)
    (big : 52*P.p i ≤ (P.b x i).width)
    (same : ∀ a, a ≤ i → x a = y a) (d : Bool) :
    P.key y i = P.key (Function.update y j d) i := by
  have b := P.margin (y:=Function.update y j false) hi big (by
    intro a ha;rw [Function.update_of_ne (show a ≠ j by omega),same _ ha])
  have f := (P.g.pair (P.h.isOn.mp hj) y).left i (P.h.isOn.mp hi) lt
  have e : P.key (Function.update y j false) i = P.key (Function.update y j true) i := by
    exact Prod.ext f.same (f.take11 (by
      unfold Panel.b at b
      unfold cost;split <;> omega))
  have aux (a : Bool) :
      P.key (Function.update y j a) i = P.key (Function.update y j true) i := by
    cases a
    · exact e
    · rfl
  exact (by simpa only [Function.update_eq_self] using aux (y j) :
    P.key y i = P.key (Function.update y j true) i).trans (aux d).symm

theorem front (hi : live P.A i) (big : 52*P.p i ≤ (P.b x i).width)
    (same : ∀ a, a ≤ i → x a = y a) : P.key x i = P.key y i := by
  have aux : ∀ t, t ≤ P.A.length → i ≤ t → P.key x i = P.key (mix x y t) i := by
    intro t ht
    induction ht using Nat.decreasingInduction with
    | self =>
      intro _
      have e : P.g.v (mix x y P.A.length) = P.g.v x :=
        P.g.agree (fun j hj => by simp [mix,(P.h.isOn.mpr hj).2])
      simp only [key,s,b,w,e]
    | of_succ t ht ih =>
      intro h
      have live' : live P.A (t+1) := ⟨Nat.succ_pos _,ht⟩
      have eq : mix x y t = Function.update (mix x y (t+1)) (t+1) (y (t+1)) :=
        Sweep.mix_update (Nat.succ_pos _)
      rw [eq]
      exact (ih (by omega)).trans (P.switch hi live' (by omega) big
        (fun a ha => by simp [mix,show a ≤ t+1 by omega]) _)
  have e : mix x y i = y := by
    funext a
    by_cases h : a ≤ i
    · simp [mix,h,same _ h]
    · simp [mix,h]
  exact e ▸ aux i hi.2 le_rfl

theorem wide (hx : Strip T D 61 (P.w x)) (i : ℕ) :
    Width P.A n n (mix x (Sweep.target P.A x) i) := by
  intro j hj
  have lb := P.lb
  rcases le_or_gt j i with h|h
  · have a := P.sheet.reads.width hx j hj
    unfold bound len at a
    unfold bound
    rw [Sweep.mixed_left h,add_mul]
    rw [add_mul] at a
    have := (P.sheet.good.table _ hj true).col (x (j-1)) (x j)
      (mix x (Sweep.target P.A x) i (j+1)) (x (j+1))
    have := mul_le_mul_of_nonneg_right (show (103:ℤ) ≤ n by omega)
      (Int.natCast_nonneg (site P.A j true).p)
    omega
  · exact (Sweep.mix_target_bound P.sheet.good hj h x).mono (by omega)

theorem act_at (Q : Panel T D) (z : Fin m × Bool)
    (hx : Width P.A n n x) (hi : live P.A i) (hj : live Q.A j) (hy : y j = false)
    (eq : T.can k (P.w x ++ [z]) = Q.w y) (per : P.p i = Q.p j)
    (same : P.key x i = Q.key y j) :
    T.can k (P.w (Function.update x i (!(x i))) ++ [z]) =
      Q.w (Function.update y j true) := by
  obtain ⟨L,U,R,a,S,e,l,p,wd,root,_,whole,out⟩ := P.sheet.turn_at hx hi
  have side := (Q.g.next (Q.h.isOn.mp hj) hy).side
  obtain ⟨L',U',R',a',S',_,_,_,r,g,p',e',e'',l',_,_,_⟩ := side
  change Q.w y = _ at e'
  change Q.w (Function.update y j true) = _ at e''
  change Q.s y j = _ at l'
  have sz := (P.mark x hi).1
  have per' : P.p i = a.length := (P.h.period i hi).symm.trans p
  have width := P.h.length_at hi x
  change _ = ((P.b x i).width:ℤ) at width
  rw [wd] at width
  rw [per'] at sz
  have ub : 10*a.length ≤ U.length := by omega
  have ub' := r.large
  have st := congrArg Prod.fst same
  have pre := congrArg Prod.snd same
  simp only [key,l,l',e,e',per',p',List.append_assoc,List.take_length_add_append,
    List.take_append_of_le_length ub,List.take_append_of_le_length ub'] at st pre
  obtain ⟨rfl,copy⟩ := List.append_inj pre st
  have pl : a.length = a'.length := per'.symm.trans (per.trans p')
  rw [← pl] at copy
  have agreeP := Square.same_period_prefix r.pos whole r.eq rfl pl.symm ub copy
  have agree := whole.trans ((congrArg (fun z => (List.replicate n z).flatten) agreeP).trans r.eq.symm)
  have rel := congrArg (T.toTower.cls k) eq
  rw [T.toTower.cls_can le_rfl,T.toTower.cls_append,e,e'] at rel
  have result : T.toTower.cls k (P.w (Function.update x i (!(x i))) ++ [z]) =
      T.toTower.cls k (Q.w (Function.update y j true)) := by
    rw [T.toTower.cls_append,← out,e'',← g.result,Diamond.leftClass T L U R S,
      Diamond.leftClass T L U' R' S',agree,mul_assoc,rel]
  exact ((T.toTower.cls_eq_iff le_rfl).mp result).trans
    (T.ih6 _ le_rfl _ (Q.sheet.can _))

end Burnside253.Paths.Bridge.Panel
