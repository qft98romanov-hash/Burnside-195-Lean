-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BlockLow
import Burnside253.Locate51

/-! When a shared interval has a marked occurrence at each end,
the decision to retain an interior mark is independent of the context. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m N M i t a b d u : ℕ} {F : Roots (Fin m × Bool)}
    {X Y : Config m} {p q : ℕ → ℕ} {I J : Span}

namespace Index
def Core (_ix : Index F N p X) : Prop :=
  ∀ i, On N i → Essential F X.w (p i) (X.s i)

theorem Chosen.core {ix : Index F N p X}
    (canon : ix.Chosen (Anchors.Required F X.w)) : ix.Core := by
  intro i hi
  obtain ⟨v,hv,eq,per,full|⟨l,r⟩⟩ := canon.picked i hi
  · rw [eq,per]
    exact .inl full
  rw [eq,per]
  right
  intro q J bar rich
  obtain ⟨z,mem,rfl,rfl⟩ := rich.hit
  exact ⟨fun lt => lt_of_not_ge (fun ge => l ⟨z,mem,lt,ge⟩),
    fun lt => lt_of_not_ge (fun ge => r ⟨z,mem,lt,ge⟩)⟩

variable (ix : Index F N p X) (iy : Index F M q Y)
include ix iy

theorem bounded_transfer (canon : ix.Core)
    (bl : LetterBlock X.w Y.w a b d) (hi : On N i)
    (l : a < (X.s i).start) (r : (X.s i).stop < a+d)
    (s : (X.s i).start+b = J.start+a) (w : (X.s i).width = J.width)
    (guard : 51*p i ≤ (X.s i).width ∨
      (∃ v S, Square.Rich F Y.w v S ∧ b < S.start ∧ S.start < J.start) ∧
      (∃ v S, Square.Rich F Y.w v S ∧ J.start < S.start ∧ S.stop < b+d)) :
    ∃ j, On M j ∧ Y.s j = J ∧ q j = p i := by
  have old := ix.rich hi
  apply iy.essential (bl.rich old l r s w)
  rcases guard with wide|⟨left,right⟩
  · exact .inl (bl.marked (Marked.of_long (ix.bar hi) wide) l r s w)
  rcases canon _ hi with full|low
  · exact .inl (bl.marked full l r s w)
  right
  intro v S bar hit
  exact ⟨bl.low_left l r s w old (fun _ _ g h => (low _ _ g h).1) left _ _ bar hit,
         bl.low_right l r s w old (fun _ _ g h => (low _ _ g h).2) right _ _ bar hit⟩

end Index
#print axioms Index.bounded_transfer
end Burnside253.Paths.Track
