-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexGates

/-! Compare the full maximal readings, including the letters that block
both ends, in two words without requiring the two words to coincide. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {F : Roots (Fin m × Bool)} {I J : Span} {p q : ℕ}
    {U V A B C P Q R P' Q' R' M H K : Wd m}
local notation "cv" => T.toTower.cls k

namespace Bridge

theorem ends (a : Bar F U p I) (b : Bar F U q J) (ord : I.start < J.start) :
    I.stop < J.start+11*p ∧ I.stop < J.start+11*q := by
  have en := a.order b ord
  obtain ⟨_,_,ca,rfl,ha⟩ := a
  obtain ⟨_,_,cb,rfl,hb⟩ := b
  have e := ha.ordered_overlap hb ca cb ord en
  exact ⟨e.1,e.2.1⟩

/-- Restrict a mark to a common word. Retain each of its two blockers. -/
theorem interior (a : Bar F (P++M++R) p I)
    (l : P.length < I.start) (r : I.stop < P.length+M.length) :
    Bar F M p ⟨I.start-P.length,I.width⟩ := by
  obtain ⟨big,x,cx,px,h⟩ := a
  obtain ⟨y,cy,py,tr⟩ := F.translate cx P.length 0
  simp only [Nat.zero_add] at tr
  have cl : Closed F M (I.start-P.length) (I.start-P.length+I.width) := by
    intro z i j cz rd le ge
    obtain ⟨u,cu,_,tr'⟩ := F.translate cz 0 P.length
    simp only [Nat.zero_add] at tr'
    have lift : Reads (P++M++R) u (P.length+i) (P.length+j) := by
      have := rd.order
      have := rd.bound
      refine ⟨by omega,by simp only [List.length_append];omega,?_⟩
      intro b low high
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ b by omega)
      rw [at_middle _ _ _ (by omega), tr']
      exact rd.at_pos _ (by omega) (by omega)
    have := big.2 cu lift (by omega) (by unfold Span.stop;omega)
    unfold Span.stop at this
    omega
  refine ⟨⟨big.1,cl⟩,y,cy,py.trans px,?_⟩
  simp only [Span.stop] at r ⊢
  refine ⟨⟨by omega,by omega,?_⟩,?_,?_⟩
  · intro i il ir
    rw [← at_middle P M R (by omega : i < M.length),tr]
    exact h.at_pos _ (by omega) (by unfold Span.stop;omega)
  · intro i hi
    rw [← at_middle P M R (by omega : i < M.length),tr]
    exact h.left _ (by omega)
  · rw [← at_middle P M R (by omega : I.start-P.length+I.width < M.length),tr,
      show P.length+(I.start-P.length+I.width) = I.stop by unfold Span.stop;omega]
    exact h.right

/-- The entire middle block, its offset and its width are forced by
three cut classes. There is no lower bound on the gaps between the cuts
apart from the two strict margins and one full period in the centre. -/
theorem three (a : Pair.Gate (T.Can k) A) (b : Pair.Gate (T.Can k) B)
    (c : Pair.Gate (T.Can k) C) (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (pu : Pair.Cut U A P) (qu : Pair.Cut U B Q) (ru : Pair.Cut U C R)
    (pv : Pair.Cut V A P') (qv : Pair.Cut V B Q') (rv : Pair.Cut V C R')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q) (rl : cv R' = z*cv R)
    (hu : Bar F U p I) (hv : Bar F V p J)
    (lu : P.length < I.start) (lv : P'.length < J.start)
    (cu : I.start ≤ Q.length) (cv' : J.start ≤ Q'.length)
    (du : Q.length+p ≤ I.stop) (dv : Q'.length+p ≤ J.stop)
    (eu : I.stop < R.length+C.length) (ev : J.stop < R'.length+C.length)
    (ord : Q'.length ≤ R'.length) :
    I.start-P.length = J.start-P'.length ∧ I.width = J.width := by
  obtain ⟨H,eq,eq'⟩ := a.interval b u v pu qu pv qv (by omega) pl ql
  obtain ⟨K,er,er'⟩ := b.interval c u v qu ru qv rv ord ql rl
  obtain ⟨X,xx⟩ := ru
  obtain ⟨Y,yy⟩ := rv
  subst Q Q' R R'
  simp only [List.length_append] at cu cv' du dv eu ev
  let M := H++K++C
  have ux : U = P++M++X := by simpa only [M,List.append_assoc] using xx
  have vy : V = P'++M++Y := by simpa only [M,List.append_assoc] using yy
  rw [ux] at hu
  rw [vy] at hv
  have iu := interior hu lu (by simp only [M,List.length_append];omega)
  have iv := interior hv lv (by simp only [M,List.length_append];omega)
  have id := common iu iv (a:=H.length) (by simp only;omega)
    (by simp only [Span.stop] at du ⊢; omega)
    (by simp only;omega) (by simp only [Span.stop] at dv ⊢; omega)
  have hs := congrArg Span.start id
  have hw := congrArg Span.width id
  exact ⟨hs,hw⟩

end Bridge
end Burnside253.Paths.Track
