-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Transfer49

/-! A common block carries all clean lengths unchanged, including the
clean phase and both blocking letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m j a b d u r : ℕ} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I J K : Span}

namespace LetterBlock
variable (h : LetterBlock X Y a b d)
include h

theorem low_left
    (l : a < I.start) (r : I.stop < a+d)
    (s : I.start+b = J.start+a) (w : I.width = J.width)
    (old : Square.Rich F X u I)
    (low : ∀ v S, Bar F X v S → Square.Rich F X v S →
      S.start < I.start → S.contact I < 2*u)
    (pad : ∃ v S, Square.Rich F Y v S ∧ b < S.start ∧ S.start < J.start)
    (v : ℕ) (S : Span) (g : Bar F Y v S) (large : Square.Rich F Y v S)
    (lt : S.start < J.start) : S.contact J < 2*u := by
  have target := bar (h.rich old l r s w)
  have inside {z : ℕ} {L : Span} (rich : Square.Rich F Y z L)
      (first : b < L.start) (last : L.start < J.start) : L.contact J < 2*u := by
    let D : Span := ⟨L.start+a-b,L.width⟩
    have right := (bar rich).order target last
    have tr := h.symm.rich (J:=D) rich first
      (by unfold Span.stop at r right ⊢;omega) (by unfold D;dsimp;omega) rfl
    have bound := low z D (bar tr) tr (by unfold D;dsimp;omega)
    unfold Span.contact Span.stop at bound ⊢
    simp only [D] at bound
    omega
  by_cases first : b < S.start
  · exact inside large first lt
  obtain ⟨z,L,rich,first',last⟩ := pad
  have bound := inside rich first' last
  have := g.order (bar rich) (by omega)
  unfold Span.contact at *
  omega

theorem low_right
    (l : a < I.start) (r : I.stop < a+d)
    (s : I.start+b = J.start+a) (w : I.width = J.width)
    (old : Square.Rich F X u I)
    (low : ∀ v S, Bar F X v S → Square.Rich F X v S →
      I.start < S.start → I.contact S < 2*u)
    (pad : ∃ v S, Square.Rich F Y v S ∧ J.start < S.start ∧ S.stop < b+d)
    (v : ℕ) (S : Span) (g : Bar F Y v S) (large : Square.Rich F Y v S)
    (lt : J.start < S.start) : J.contact S < 2*u := by
  have inside {z : ℕ} {L : Span} (rich : Square.Rich F Y z L)
      (first : J.start < L.start) (last : L.stop < b+d) : J.contact L < 2*u := by
    let D : Span := ⟨L.start+a-b,L.width⟩
    have tr := h.symm.rich (J:=D) rich (by omega) last (by unfold D;dsimp;omega) rfl
    have bound := low z D (bar tr) tr (by unfold D;dsimp;omega)
    unfold Span.contact Span.stop at bound ⊢
    simp only [D] at bound
    omega
  by_cases last : S.stop < b+d
  · exact inside large lt last
  obtain ⟨z,L,rich,first,last'⟩ := pad
  have bound := inside rich first last'
  have : L.start ≤ S.start := by
    by_contra! bad
    have := g.order (bar rich) bad
    omega
  unfold Span.contact at *
  omega
end LetterBlock
end Burnside253.Paths.Track
