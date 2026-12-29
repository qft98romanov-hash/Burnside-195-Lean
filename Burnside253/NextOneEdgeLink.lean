-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TagLink
import Burnside253.ReflectCoord
import Burnside253.VertexSeed
import Burnside253.VertexCorrection
import Burnside253.TransportChange
import Burnside253.NextOneRange

/-! A left-hand gate may be aligned at its right endpoint. Reflection
turns a transported suffix into a transported prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k K t i j u a b d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {v v' : ℕ → ℕ} {A B A' B' Y Y' : Config m} {C : Chain}
    {F G W : Wd m}
local notation "cv" => T.toTower.cls k
local notation "GroupK" => FreeGroup (Fin m) ⧸ T.toTower.N k

theorem Linked.reverse {z : GroupK} (base : Reflected K v v' A A')
    (base' : Reflected K v v' B B') (hi : On K i) (hj : On K j)
    (fit : (A.s i).stop ≤ A.w.length) (fit' : (B.s j).stop ≤ B.w.length)
    (h : Linked T A' B' (K+1-i) (K+1-j) d z) :
    Linked T A B i j d (cv B.w * z * (cv A.w)⁻¹) := by
  obtain ⟨D,P,Q,gate,len,⟨U,ex⟩,⟨V,ey⟩,eq,lo,hi',lo',hj'⟩ := h
  rw [base.start hi] at lo
  rw [base'.start hj] at lo'
  rw [base.span i hi] at hi'
  rw [base'.span j hj] at hj'
  have e : A.w = invRev U ++ invRev D ++ invRev P := by
    rw [base.word] at ex
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append,List.append_assoc] using
      congrArg invRev ex
  have e' : B.w = invRev V ++ invRev D ++ invRev Q := by
    rw [base'.word] at ey
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append,List.append_assoc] using
      congrArg invRev ey
  refine ⟨invRev D,invRev U,invRev V,gate.inverse le_rfl,by rw [FreeGroup.invRev_length,len],
    ⟨_,e⟩,⟨_,e'⟩,?_,?_⟩
  · simp only [e,e',Tower.cls_append,Tower.cls_invRev,eq]
    group
  · simp only [e,e',Span.stop,Span.reflect,List.length_append,FreeGroup.invRev_length] at lo hi' lo' hj' fit fit' ⊢
    omega

/-- The second gate knows the entire phase at the beginning of its bar,
since its distance to the left endpoint is fixed by the first gate. -/
private theorem Linked.second_phase {i' j' : ℕ} {z : GroupK}
    (u : Ordered (nextRoots T one) K v A) (w : Ordered (nextRoots T one) K v B)
    (can : A.w ∈ T.Can k) (can' : B.w ∈ T.Can k)
    (li : On K i) (lj : On K j) (il : i < j)
    (li' : On K i') (lj' : On K j') (il' : i' < j')
    (pi : v i = v i') (pj : v j = v j')
    (lc : Linked T A B i i' (v i) z) (mc : Linked T A B j j' (v j) z) :
    A.phase v j = B.phase v j' := by
  have vl := w.bar i' li'
  have vs := w.bar j' lj'
  have us := u.bar j lj
  rw [← pi] at vl
  rw [← pj] at vs
  obtain ⟨L,P,P',a,ha,pu,pv,pl,sp,ep,sp',ep'⟩ := lc
  obtain ⟨M,Q,Q',d,hd,qu,qv,ql,sq,eq,sq',eq'⟩ := mc
  have first := (Bridge.one_align can can' a d pu pv qu qv pl ql (u.bar _ li) vl us vs
    (u.lt _ _ li lj il) (w.lt _ _ li' lj' il')
    sp (by omega) sp' (by omega) sq (by omega) sq' (by omega) (by omega) (by omega)).2
  have anchor := Bridge.anchor qu qv hd.ge
  unfold Config.phase
  rw [←pj]
  apply List.ext_getElem?
  intro h
  by_cases lt : h < v j
  · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_drop]
    exact anchor.inside us vs sq eq sq' eq' (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

namespace Cube
variable (l : Cube T (withRoots T) one K v Y) (f : Cube T (withRoots T) one K v' Y')

/-- The prefix and reversed suffix corrections meet on opposite sides
of a mark. -/
theorem reflected_corr (base : Reflected K v v' Y Y') (hi : On K i) (hi' : On K (i+1))
    {x y : State} (bits : ∀ j, On K j → y (K+1-j) = x j) :
    cv (l.v x).w * f.corr y (K+1-i) = l.corr x (i+1) * cv Y.w := by
  let a : State := fun j => if j ≤ i then x j else false
  have trunc : fromIndex a (i+1) = zero := by
    funext j
    simp only [fromIndex,a,zero]
    split_ifs <;> first | rfl | omega
  have rev := (l.reflect_from f base bits).word
  have rev' := (l.reflect_from f base (x:=a) (y:=fromIndex y (K+1-i)) (by
    intro j hj
    have bound := hj.2
    have lim := hi.2
    simp only [fromIndex,a,bits _ hj,show K+1-i ≤ K+1-j ↔ j ≤ i by omega])).word
  rw [l.corr_before hi' (y:=a) (by intro j _ lt; simp [a,show j ≤ i by omega])]
  rw [corr,corr,trunc,l.start,rev,rev',Tower.cls_invRev,Tower.cls_invRev]
  group


include f in
theorem link_reverse (base : Reflected K v v' Y Y')
    (hi : On K i) (hi' : On K (i+1)) (hj : On K j) (hj' : On K (j+1))
    {x y : State} (bit : x i = y j) {z : GroupK}
    (phase : Y'.phase v' (K+1-i) = Y'.phase v' (K+1-j))
    (val : cv (Y'.pre (K+1-j)) = (cv Y.w)⁻¹*z*cv Y.w*cv (Y'.pre (K+1-i))) :
    Linked T (l.v x) (l.v y) i j (v i) (l.corr y (j+1)*z*(l.corr x (i+1))⁻¹) := by
  let rev := fun (x : State) => fun a => x (K+1-a)
  have bits (x : State) (a : ℕ) (ha : On K a) : rev x (K+1-a) = x a := by
    unfold rev
    rw [show K+1-(K+1-a)=a by have := ha.2;omega]
  have cut := f.link f (x:=rev x) (y:=rev y) hi.reverse hj.reverse phase
    (by rw [bits _ _ hi,bits _ _ hj,bit]) val
  have b := cut.reverse (l.reflect_from f base (bits x)) (l.reflect_from f base (bits y)) hi hj
    ((l.valid x).bar _ hi).bound ((l.valid y).bar _ hj).bound
  have c := l.reflected_corr f base hi hi' (bits x)
  have c' := l.reflected_corr f base hj hj' (bits y)
  rw [base.period _ hi] at b
  have repl : cv (l.v y).w * (f.corr (rev y) (K+1-j) * ((cv Y.w)⁻¹*z*cv Y.w) *
      (f.corr (rev x) (K+1-i))⁻¹) * (cv (l.v x).w)⁻¹ =
      l.corr y (j+1)*z*(l.corr x (i+1))⁻¹ := by
    rw [← mul_assoc,← mul_assoc,c',mul_assoc _ _ (cv (l.v x).w)⁻¹,
      ← mul_inv_rev,c]
    group
  rwa [repl] at b


include f in
theorem edge_width (base : Reflected K v v' Y Y') {z : GroupK}
    (hi : On K i) (hj : On K (i+1)) (hk : On K (i+2)) (hu : On K (i+3))
    (h₀ : Y'.phase v' (K+1-i) = Y'.phase v' (K+1-(i+1)))
    (e₀ : cv (Y'.pre (K+1-(i+1))) = (cv Y.w)⁻¹*z*cv Y.w*cv (Y'.pre (K+1-i)))
    (h₁ : Y.phase v (i+1) = Y.phase v (i+2))
    (e₁ : cv (Y.pre (i+2)) = z*cv (Y.pre (i+1)))
    (h₂ : Y.phase v (i+2) = Y.phase v (i+3))
    (e₂ : cv (Y.pre (i+3)) = z*cv (Y.pre (i+2)))
    (per : v i = v (i+1)) {x y : State} (a : x i = y (i+1)) (b : x (i+1) = y (i+2))
    (c : x (i+2) = y (i+3)) :
    l.w x (i+1) = l.w y (i+2) ∧ (l.mark x (i+1) 87 ↔ l.mark y (i+2) 87) := by
  have left := l.link_reverse f base hi hj hj hk a h₀ e₀
  have mid := l.link l hj hk h₁ b e₁
  have right := l.link l hk hu h₂ c e₂
  have step := l.link_step l hj hk h₁ b e₁
  rw [step] at right
  have width := eq_middle (l.valid x).toOrdered (l.valid y).toOrdered (l.valid x).can (l.valid y).can
    hi hj hk (by omega) (by omega) hj hk hu (by omega) (by omega) per
    (by rw [← l.phase_length hj,← l.phase_length hk,h₁])
    (by rw [← l.phase_length hk,← l.phase_length hu,h₂]) left mid right
  refine ⟨width,?_⟩
  have pv : v (i+1) = v (i+2) := by rw [← l.phase_length hj,← l.phase_length hk,h₁]
  have ph := Linked.second_phase (l.valid x).toOrdered (l.valid y).toOrdered
    (l.valid x).can (l.valid y).can hi hj (by omega) hj hk (by omega) per pv left mid
  have a := (l.valid x).bar _ hj
  have b := (l.valid y).bar _ hk
  unfold Config.phase at ph
  unfold Cube.mark
  rw [pv] at a ph ⊢
  exact ⟨fun h => h.of_phase b ph width,fun h => h.of_phase a ph.symm width.symm⟩

end Cube
end Burnside253.Paths.Track
