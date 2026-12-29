-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WordCosts

/-! Endpoint cost in letters with an explicit overlap allowance.
In addition to the overlap, at most 10p - 1 letters can be lost or
gained inside a side of the old triangle. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {p q c : ℕ} {X Y : ℤ}

def OverlapCap (S : Family α) (p q c : ℕ) : Prop :=
  ∀ {x y : Line α} {s u : ℕ}, S.current x → S.current y →
    x.p = p → y.p = q → x ≠ y → Match x y s u → u ≤ c

theorem Edit.exact_cost (hp : 0 < p) (cap : OverlapCap S p q c)
    (ed : Edit S p q X Y) : X < Y+10*(p:ℤ)+c ∧ Y < X+10*(p:ℤ)+c := by
  rcases ed with eq|⟨w,v,x,y,z,s,e,a,b,l,c',d,f,rfl,rfl,h,g,hx,hs,he,hl,g',eq⟩
  · omega
  obtain ⟨u,gu,stop,stay,keep,_,_,same⟩ :=
    one_end_paid h g hx hs he hl
  have ef : f = u := by
    rcases lt_trichotomy f u with less|eq|more
    · exact (g'.right (gu.at_pos f g'.order less)).elim
    · exact eq
    · exact (gu.right (g'.at_pos u gu.order more)).elim
  subst u
  by_cases early : e < l
  · have := same early;omega
  have left := h.oldCut
  have right := h.newCut
  have short := h.oldSide.bound hx
    (g.restrict (a := l) (b := min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  have short' := h.newSide.bound hx
    (g'.restrict (a := l) (b := min f c') (by omega) (by omega) (by omega))
    (by omega) (by omega)
  have before : e ≤ a+c := by
    by_cases le : a ≤ e
    · have m : Match x y a (e-a) := g.common h.old.toReads (by omega) (by omega)
        (by omega) (by omega)
      have := cap hx h.oldCurrent rfl rfl (g.distinct h.old hs he le) m
      omega
    · omega
  have after : f ≤ c'+c := by
    by_cases le : c' ≤ f
    · have ne : x ≠ z := by
        rintro rfl
        exact (g'.right (h.newRead.at_pos f le stop)).elim
      have m : Match x z c' (f-c') := g'.common h.newRead (by omega)
        (by omega) (by omega) (by omega)
      have := cap hx h.newCurrent rfl h.lengthEq.symm ne m
      omega
    · omega
  omega

theorem OverlapCap.large (h : 10*p ≤ q) : OverlapCap S p q (10*p-1) := by
  intro x y s u hx hy px py ne hxy
  subst p q
  by_contra! bad
  exact S.exclude hx hy h s s (fun j hj => hxy _ (by omega) (by omega))

end Burnside253.Geometry
