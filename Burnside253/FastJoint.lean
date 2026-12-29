-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerChain
import Burnside253.ChooseForceCube

namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {S : Family α}
  {l r a b s t u v d e j : ℕ}

theorem Match.one_shift (h : Match x y s u) (j : ℕ) (hd : y.p+d = x.p) :
    ∀ i, s+j*x.p+y.p ≤ i → i < s+j*x.p+u → x.letter (i+d) = x.letter i := by
  intro i lo hi
  let k := i-j*x.p-y.p
  have eq : i = k+y.p+j*x.p := by unfold k; omega
  rw [eq,Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic,
    Nat.add_assoc,hd,x.periodic]
  rw [h k (by omega) (by omega),h (k+y.p) (by omega) (by omega),y.periodic]

theorem two_small (hx : S.current x) (hy : S.current y) (hz : S.current z)
    (xy : x ≠ y) (xz : x ≠ z) (h : Match x y s u) (g : Match x z t v)
    (yl : y.p ≤ x.p) (zr : z.p ≤ x.p) (wide : s+j*x.p+x.p ≤ t+v) :
    s+j*x.p+u < t+2*x.p := by
  by_contra! bad
  obtain ⟨_,u₂,eu⟩ := overlap hx hy xy h
  obtain ⟨_,v₂,ev⟩ := overlap hx hz xz g
  have ly : y.p < x.p := lt_of_le_of_ne yl (fun eq => by have := eu eq.symm;omega)
  have lz : z.p < x.p := lt_of_le_of_ne zr (fun eq => by have := ev eq.symm;omega)
  let d := x.p-y.p
  let e := x.p-z.p
  have hd : y.p+d = x.p := Nat.add_sub_of_le ly.le
  have he : z.p+e = x.p := Nat.add_sub_of_le lz.le
  have first := h.one_shift j hd
  have second := g.one_shift 0 he
  rw [zero_mul,Nat.add_zero] at second
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e) first second
    (by omega) (by omega) (by omega)
  have := y.pos
  omega
end Burnside253.Geometry

namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m p q r j : ℕ} {F : Roots (Fin m × Bool)} {A : Wd m} {I J K : Span}

theorem Bar.smaller_contact (old : Bar F A p I) (next : Bar F A q J)
    (lt : I.start < J.start) : I.contact J < p+q := by
  have early := old.order next lt
  obtain ⟨_,x,cx,rfl,rx⟩ := old
  obtain ⟨_,y,cy,rfl,ry⟩ := next
  have := rx.ordered_overlap ry cx cy lt early
  have := x.pos
  have := y.pos
  unfold Span.contact
  omega

theorem Bar.small_contacts (left : Bar F A q I) (middle : Bar F A p J) (right : Bar F A r K)
    (lt : I.start < J.start) (gt : J.start < K.start) (ql : q ≤ p) (rr : r ≤ p)
    (wide : j*p+p ≤ J.width) :
    j*p + I.contact J + J.contact K < J.width+2*p := by
  have lu := left.smaller_contact middle lt
  have rv := middle.smaller_contact right gt
  by_cases lo : J.start ≤ I.stop
  swap
  · have : I.contact J = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  by_cases ro : K.start ≤ J.stop
  swap
  · have : J.contact K = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  have lstop := left.order middle lt
  have rstop := middle.order right gt
  obtain ⟨_,y,cy,rfl,ry⟩ := left
  obtain ⟨_,x,cx,rfl,rx⟩ := middle
  obtain ⟨_,z,cz,rfl,rz⟩ := right
  have h : Match x y J.start (I.contact J) :=
    rx.common ry.toReads le_rfl lt.le lstop.le le_rfl
  have g : Match x z K.start (J.contact K) :=
    rx.common rz.toReads gt.le le_rfl le_rfl rstop.le
  have w : J.start+j*x.p+x.p ≤ K.start+J.contact K := by
    rw [Span.contact,Nat.add_sub_of_le ro,Span.stop]
    omega
  have bound := two_small cx cy cz (ry.distinct rx lt lstop lo).symm
    (rx.distinct rz gt rstop ro) h g ql rr w
  unfold Span.contact Span.stop at ro bound ⊢
  omega

end Burnside253.Paths.Square
