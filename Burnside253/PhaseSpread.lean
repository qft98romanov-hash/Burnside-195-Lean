-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PhasePrice
import Burnside253.CornerReserve

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m N i j : ℕ} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {X : Config m}

theorem Ordered.marked_sum (o : Ordered F N p X) (hi : On N i)
    (h : Marked F X.w (p i) (X.s i) j) :
    j*p i + touch N X (i-1) + touch N X i < (X.s i).width + 20*p i := by
  have bar := o.bar _ hi
  obtain ⟨x,cx,px,rx,a,lo,up,clean⟩ := h
  have pos := bar.pos
  have left : (X.s i).start + touch N X (i-1) < a + 10*p i := by
    by_cases hl : On N (i-1)
    swap
    · simp only [touch,hl,false_and,ite_false];omega
    rw [touch_left hi hl]
    have old := o.bar _ hl
    have lt := o.lt _ _ hl hi (by have := hi.1;omega)
    have ends := old.order bar lt
    obtain ⟨_,z,cz,_,rz⟩ := old
    by_cases inter : (X.s i).start ≤ (X.s (i-1)).stop
    · have mt : Match x z (X.s i).start ((X.s (i-1)).contact (X.s i)) :=
        rx.common rz.toReads le_rfl lt.le ends.le le_rfl
      rw [←px]
      exact mt.clean_left cx cz (Ne.symm (rz.distinct rx lt ends inter)) lo clean
    unfold Span.contact;omega
  have right : a+j*p i+touch N X i < (X.s i).stop + 10*p i := by
    by_cases hr : On N (i+1)
    swap
    · simp only [touch,hr,and_false,ite_false];omega
    rw [touch_right hi hr]
    have next := o.bar _ hr
    have lt := o.lt _ _ hi hr (by omega)
    have ends := bar.order next lt
    obtain ⟨_,z,cz,_,rz⟩ := next
    by_cases inter : (X.s (i+1)).start ≤ (X.s i).stop
    · have mt : Match x z (X.s (i+1)).start ((X.s i).contact (X.s (i+1))) :=
        rx.common rz.toReads lt.le le_rfl le_rfl ends.le
      have ck : x.clean (a+j*p i) := by rw [←px];exact (x.clean_mul _ _).mpr clean
      have u := mt.clean_right cx cz (rx.distinct rz lt ends inter)
        (by rw [Span.contact,Nat.add_sub_of_le inter];exact up) ck
      rw [px] at u
      unfold Span.contact;omega
    unfold Span.contact;omega
  unfold Span.stop at right
  omega

end Burnside253.Paths.Track
