-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GlueIndex

/-! In a common internal block both blocking letters must be shared.
Absolute positions can shift in either direction. Within the block the
difference of index numbers stays constant. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry
open Square (Span Label span)

namespace Index
variable {m N M i j t u : ℕ} {F : Roots (Fin m × Bool)}
    {X Y : Config m} {p q : ℕ → ℕ} {L R P Q V : Wd m}
    (ix : Index F N p X) (iy : Index F M q Y)
def ReadyBand (_ix : Index F N p X) (l r : ℕ) : Prop :=
  ∀ a I, Square.Rich F X.w a I → l ≤ I.start → I.stop < r →
    ∃ i, On N i ∧ X.s i = I ∧ p i = a

theorem ReadyBand.mono {ix : Index F N p X} {b c d e : ℕ}
    (reg : ix.ReadyBand b c) (le : b ≤ d) (ge : e ≤ c) : ix.ReadyBand d e :=
  fun a I hit l r => reg a I hit (le.trans l) (r.trans_le ge)

include ix iy

theorem internal_site {b c : ℕ} (ex : X.w = L++V++R) (ey : Y.w = P++V++Q)
    (hi : On N i) (left : L.length < (X.s i).start)
    (right : (X.s i).stop < L.length+V.length)
    (reg : iy.ReadyBand b c) (hl : b+L.length ≤ (X.s i).start+P.length)
    (hr : (X.s i).stop+P.length < c+L.length) :
    ∃ j, On M j ∧ (X.s i).start+P.length = (Y.s j).start+L.length ∧
      (X.s i).width = (Y.s j).width ∧ p i = q j := by
  have block : LetterBlock X.w Y.w L.length P.length V.length := by
    refine ⟨by rw [ex,List.length_append,List.length_append];omega,
      by rw [ey,List.length_append,List.length_append];omega,?_⟩
    intro i t li ri e
    have pos : i-L.length < V.length := by omega
    rw [ex,ey,show t = P.length+(i-L.length) by omega,
      show i = L.length+(i-L.length) by omega]
    simp only [Nat.add_sub_cancel_left,at_middle _ _ _ pos]
  let I : Span := ⟨(X.s i).start+P.length-L.length,(X.s i).width⟩
  have eq : (X.s i).start+P.length = I.start+L.length := by simp only [I];omega
  have w : (X.s i).width = I.width := rfl
  have rich := block.rich (ix.rich hi) left right eq w
  obtain ⟨j,hj,s,d⟩ := reg _ _ rich (by omega) (by unfold Span.stop at hr ⊢;omega)
  rw [←s] at eq w
  exact ⟨j,hj,eq,w,d.symm⟩

private theorem interior_lower {b c : ℕ}
    (ex : X.w = L++V++R) (ey : Y.w = P++V++Q)
    (hb : On N b) (hc : On M c) (hi : On N i) (hj : On M j) (le : b ≤ i)
    (left : L.length < (X.s b).start) (right : (X.s i).stop < L.length+V.length)
    (anchor : (X.s b).start+P.length = (Y.s c).start+L.length)
    (last : (X.s i).start+P.length = (Y.s j).start+L.length)
    (w : (X.s i).width = (Y.s j).width)
    (reg : iy.ReadyBand (Y.s c).start ((Y.s j).stop+1)) :
    c+i ≤ b+j := by
  apply ix.interval_lower iy hb.1 le hi hj last
  intro t h₁ h₂
  have ht : On N t := ⟨hb.1.trans_le h₁,h₂.trans hi.2⟩
  have st := (ix.le_start hb ht).mp h₁
  have bnd := ix.le_stop ht hi h₂
  obtain ⟨u,hu,eq,_⟩ := ix.internal_site iy ex ey ht (left.trans_le st)
    (bnd.trans_lt right) reg (by omega) (by unfold Span.stop at bnd ⊢;omega)
  exact ⟨u,hu,(iy.le_start hc hu).mpr (by omega),eq⟩

theorem internal_at (ex : X.w = L++V++R) (ey : Y.w = P++V++Q)
    (hi : On N i) (hj : On M j)
    (left : L.length < (X.s i).start)
    (anchor : (X.s i).start+P.length = (Y.s j).start+L.length)
    (ht : On N t) (le : i ≤ t) (right : (X.s t).stop < L.length+V.length)
    (rx : ix.ReadyBand (X.s i).start ((X.s t).stop+1))
    (ry : iy.ReadyBand (Y.s j).start ((X.s t).stop+P.length-L.length+1)) :
    On M (j+(t-i)) ∧ (X.s t).start+P.length = (Y.s (j+(t-i))).start+L.length ∧
      (X.s t).width = (Y.s (j+(t-i))).width ∧ p t = q (j+(t-i)) := by
  have st := (ix.le_start hi ht).mp le
  obtain ⟨u,hu,eq,w,per⟩ := ix.internal_site iy ex ey ht (left.trans_le st) right ry (by omega) (by omega)
  have lower := ix.interior_lower iy ex ey hi hj ht hu le left right anchor eq w
    (ry.mono le_rfl (by unfold Span.stop;omega))
  have upper := iy.interior_lower ix ey ex hj hi hu ht ((iy.le_start hj hu).mpr (by omega))
    (by omega) (by unfold Span.stop at right ⊢;omega) anchor.symm eq.symm w.symm rx
  rw [show j+(t-i) = u by omega]
  exact ⟨hu,eq,w,per⟩

omit iy
variable {a : Wd m} {d s : ℕ}
/-- The same word contains two overlapping copies of the block of
d−1 periods. The first copied mark fixes a positive index shift, and
the comparison of internal intervals determines every remaining index. -/
theorem shift_sites (ex : X.w = L++(List.replicate d a).flatten++R)
    (head : On N t) (left : L.length < (X.s t).start)
    (room : (X.s t).stop+s*a.length < L.length+d*a.length)
    (reg : ix.ReadyBand (X.s t).start ((X.s t).stop+s*a.length+1))
    (pos : 0 < s) (pa : 0 < a.length) :
    ∃ r, 0 < r ∧ On N (t+s*r) ∧ (X.s (t+s*r)).stop = (X.s t).stop+s*a.length ∧
      ∀ j, t ≤ j → j+r ≤ t+s*r →
        (X.s (j+r)).start = (X.s j).start+a.length ∧
        (X.s (j+r)).width = (X.s j).width ∧ p (j+r) = p j := by
  have grow : a.length ≤ s*a.length := Nat.le_mul_of_pos_left _ pos
  have dp : d ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mul] at room
    unfold Span.stop at room
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp
  have ex₁ : X.w = L++(List.replicate d a).flatten++(a++R) := by
    rw [ex,S71d.pow_succ_eq']
    simp only [List.append_assoc]
  have ex₂ : X.w = (L++a)++(List.replicate d a).flatten++R := by
    rw [ex,S71d.pow_succ_eq]
    simp only [List.append_assoc]
  have al : d.succ*a.length = d*a.length+a.length := Nat.succ_mul _ _
  obtain ⟨u,hu,anchor,_,_⟩ := ix.internal_site ix ex₁ ex₂ head left
    (by rw [length_flatten_replicate];omega) reg
    (by rw [List.length_append];omega) (by rw [List.length_append];omega)
  rw [List.length_append] at anchor
  have tu : t < u := lt_of_not_ge (by
    intro bad
    have := (ix.le_start hu head).mp bad
    omega)
  let r := u-t
  have tr : t+r = u := Nat.add_sub_of_le tu.le
  have step (j : ℕ) (hj : On N j) (lo : t ≤ j)
      (ok : (X.s j).stop+a.length < L.length+d.succ*a.length)
      (cap : (X.s j).stop+a.length ≤ (X.s t).stop+s*a.length) :
      On N (j+r) ∧ (X.s (j+r)).start = (X.s j).start+a.length ∧
        (X.s (j+r)).width = (X.s j).width ∧ p (j+r) = p j := by
    obtain ⟨next,st,w,per⟩ := ix.internal_at ix ex₁ ex₂ head hu left
      (by rw [List.length_append,anchor]) hj lo
      (by rw [length_flatten_replicate];rw [Nat.succ_mul] at ok;omega)
      (reg.mono le_rfl (by omega)) (reg.mono (by omega) (by rw [List.length_append];omega))
    rw [List.length_append] at st
    rw [show j+r = u+(j-t) by omega]
    exact ⟨next,by omega,w.symm,per.symm⟩
  have walk (v : ℕ) (hv : v ≤ s) :
      On N (t+v*r) ∧ (X.s (t+v*r)).stop = (X.s t).stop+v*a.length := by
    induction v with
    | zero => simpa using head
    | succ v ih =>
      obtain ⟨on,st⟩ := ih (by omega)
      have below := Nat.mul_le_mul_right a.length hv
      rw [Nat.succ_mul] at below
      obtain ⟨next,eq,w,_⟩ := step _ on (by omega) (by omega) (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc]
      refine ⟨next,?_⟩
      unfold Span.stop at st ⊢
      omega
  obtain ⟨last,en⟩ := walk s le_rfl
  refine ⟨r,by omega,last,en,?_⟩
  intro j lo hi
  have on : On N j := ⟨head.1.trans_le lo,by have := last.2;omega⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_mul] at hi room
  obtain ⟨prev,stop⟩ := walk s (by omega)
  have := ix.le_stop on prev (by omega)
  exact (step j on lo (by omega) (by rw [Nat.succ_mul];omega)).2

end Index
end Burnside253.Paths.Track
