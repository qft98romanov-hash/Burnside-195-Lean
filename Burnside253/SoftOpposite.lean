-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ChooseRotate
import BurnsideOdd.Section44b

/-! Two portions of the same periodic seam have a common factor
of length d as soon as their available starting positions together
outnumber the phases of the seam. The two factors cannot then
carry opposite orientations of a primitive cyclically reduced word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a b x y : Wd m}

private theorem align_circle (a : Wd m) (ha : 0 < a.length) (r s : ℕ) :
    ∃ u, u < a.length ∧ ∀ i, pw a (r+(u+i)) = pw a (s+i) := by
  let v := a.length-r%a.length+s
  refine ⟨v%a.length,Nat.mod_lt _ ha,fun i => ?_⟩
  have lt := Nat.mod_lt r ha
  have e : r%a.length+v = s+a.length := by unfold v; omega
  unfold pw
  have ee : (r+v%a.length)%a.length = s%a.length := by
    rw [Nat.add_mod_mod,← Nat.mod_add_mod r a.length v,e,Nat.add_mod_right]
  rw [← Nat.add_assoc,← Nat.mod_add_mod (r+v%a.length) a.length i,ee,Nat.mod_add_mod]

theorem seam_factor {d : ℕ} (ha : Primitive a) (fx : FracPower a x) (fy : FracPower a y)
    (lx : d ≤ x.length) (ly : d ≤ y.length)
    (room : a.length+2*d ≤ x.length+y.length+1) :
    ∃ z, z <:+: x ∧ z <:+: y ∧ z.length=d := by
  obtain ⟨r,rx⟩ := fx.letters
  obtain ⟨s,ry⟩ := fy.letters
  obtain ⟨u,lt,eq⟩ := align_circle a ha.length_pos r s
  have pos : ∃ i j, i+d ≤ x.length ∧ j+d ≤ y.length ∧
      ∀ t, pw a (r+(i+t)) = pw a (s+(j+t)) := by
    by_cases h : u+d ≤ x.length
    · exact ⟨u,0,h,by omega,by simpa only [Nat.zero_add] using eq⟩
    refine ⟨0,a.length-u,by omega,by omega,fun t => ?_⟩
    rw [←eq,show r+(u+(a.length-u+t)) = r+(0+t)+a.length by omega,pw_add_length]
  obtain ⟨i,j,li,lj,same⟩ := pos
  have e : (x.drop i).take d = (y.drop j).take d := by
    apply List.ext_getElem?
    intro t
    by_cases h : t < d
    · rw [List.getElem?_take_of_lt h,List.getElem?_take_of_lt h,
        List.getElem?_drop,List.getElem?_drop,rx _ (by omega),ry _ (by omega),same]
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
      List.getElem?_eq_none (by rw [List.length_take]; omega)]
  refine ⟨(x.drop i).take d,(List.take_prefix _ _).isInfix.trans
    (List.drop_suffix _ _).isInfix,?_,by rw [List.length_take,List.length_drop]; omega⟩
  rw [e]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem opposite (ha : Primitive a) (hb : Primitive b) (red : CycRed b)
    (lt : a.length < 10*b.length)
    (fx : FracPower a x) (fy : FracPower a y)
    (rx : FracPower b x) (ry : FracPower b (invRev y))
    (lx : 9*b.length ≤ x.length) (ly : 9*b.length ≤ y.length) : False := by
  obtain ⟨z,zx,zy,len⟩ := seam_factor (d:=b.length) ha fx fy (by omega) (by omega) (by omega)
  obtain ⟨i,e⟩ := Sec72.eq_rotate_pow_of_frac (k:=1) (Sec72.fracPower_infix rx zx) (by omega)
  obtain ⟨j,f⟩ := Sec72.eq_rotate_pow_of_frac (k:=1)
    (Sec72.fracPower_infix ry (S41.infix_invRev zy)) (by rw [FreeGroup.invRev_length]; omega)
  simp only [List.replicate_one,List.flatten_singleton] at e f
  apply Hub.rotate_ne_invRev hb red i j
  rw [←e,←f,FreeGroup.invRev_invRev]

theorem two_orientations {X Y : Wd m}
    (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (ax : FracPower a X) (bx : FracPower b X)
    (ay : FracPower (invRev a) Y) (by' : FracPower b Y)
    (longX : 9*b.length ≤ X.length) (longY : 9*b.length ≤ Y.length)
    (sum : 20*b.length ≤ X.length+Y.length) : False := by
  have hn : 1 ≤ n := by
    by_contra! z
    have e : n = 0 := by omega
    subst n
    apply ha.fresh 0 (Nat.zero_le _)
    rw [T.ih3_zero];exact Set.mem_singleton _
  have upper {a X : Wd m} (ha : Selection.Root T k a)
      (ax : FracPower a X) (bx : FracPower b X) (longX : 10*b.length ≤ X.length) :
      a.length < 10*b.length := by
    by_contra! wide
    let Z := X.take (10*b.length)
    have len : Z.length = 10*b.length := by unfold Z; rw [List.length_take]; omega
    have inf : Z <:+: X := (List.take_prefix _ _).isInfix
    obtain ⟨i,e⟩ := Sec72.eq_rotate_pow_of_frac (Sec72.fracPower_infix bx inf) len
    obtain ⟨j,pref⟩ := S41.fracPower_cycle (Sec72.fracPower_infix ax inf) (by omega)
    rw [e] at pref
    exact (hb.rotate hn le_rfl i).excludes ha ⟨j,pref.isInfix⟩
  have lt : a.length < 10*b.length := by
    by_cases big : 10*b.length ≤ X.length
    · exact upper ha ax bx big
    simpa using upper (ha.inverse le_rfl) ay by' (by omega)
  have fa := fracPower_invRev ay
  rw [FreeGroup.invRev_invRev] at fa
  exact opposite ha.prim hb.prim hb.red lt ax fa bx
    (by rwa [FreeGroup.invRev_invRev]) longX (by rwa [FreeGroup.invRev_length])

end Burnside253.Paths.Track
