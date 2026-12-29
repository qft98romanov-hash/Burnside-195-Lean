-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Geometry

/-! Carrying a left-hand run through a turn on the right, on the same
absolute phased line. The reverse direction reads long occurrences back
across the cut without assuming that a reverse turn has been constructed. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {w v : List α} {x y z : Line α}
  {s e f a b l c d A B : Nat}

namespace LeftChange

/-- Transfer to the left of the new residual, with a literal common part. -/
theorem carry (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (h31 : s+31*x.p ≤ e) :
    ∃ f, Run v x s f ∧ s < c ∧ f < d ∧ s+10*x.p < min e f ∧
      e < f+21*x.p ∧ f < e+21*x.p ∧ min e l = min f l := by
  obtain ⟨f,g',stop,stay,keep,old,new,early⟩ :=
    one_end_aux (r:=10) (by decide) h g hx hs he (by omega)
  have := h.newCut
  exact ⟨f,g',by omega,stop,by omega,by omega,by omega,by omega⟩

/-- For an input of at least 32 periods the retained part is longer
than eleven periods, forcing strict order with the full new image. -/
theorem carry_order (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (h32 : s+32*x.p ≤ e) (gz : Run v z A B) (hA : A ≤ c) (hB : d ≤ B) :
    ∃ f, Run v x s f ∧ s < A ∧ f < B ∧ s+11*x.p < f ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨f,g',stop,stay,keep,old,new,_⟩ := one_end h g hx hs he h32
  refine ⟨f,g',?_,by omega,by omega,by omega,by omega⟩
  apply Nat.lt_of_not_ge
  intro cover
  have r := h.residual
  have := no_cover hx h.newCurrent g' gz.toReads (by omega) (by omega)
    cover (by omega) (by intro; omega)
  omega

/-- The part removable on either side of a cut has fewer than
21 periods, assuming only the order of the runs. -/
private theorem left_loss {W : List α} {t : Line α} {i j k : Nat}
    (ht : S.current t) (gt : Run W t i j) (cut : l ≤ k)
    (left : i ≤ k) (side : Side S W l k)
    (g : Run W x s f) (hx : S.current x) (hs : s < i) (hf : f < j) :
    f < max s l + 21*x.p := by
  have hp := x.pos
  have ov := (g.ordered_overlap gt hx ht hs hf).1
  have := g.order
  by_cases early : f ≤ l
  · omega
  have bound := side.bound hx
    (g.restrict (a := max s l) (b := min f k) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

/-- A new left run at the 31-period threshold must come from a run
at the same position. Both losses are measured from the same cut. -/
theorem pull_strict {r : Nat} (hr : 10 ≤ r) (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (hlen : s+r*x.p+21*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (hold : a+11*y.p ≤ b ∨ (∀ {i j}, Reads w x i j → i ≤ a → b ≤ j → i = a)) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+r*x.p < min e l ∧
      min e l = min f l ∧ e < min e l + 21*x.p ∧ f < min f l + 21*x.p := by
  have loss := left_loss h.newCurrent gz h.newCut hA h.newSide g hx hs hf
  have hp := x.pos
  have low := Nat.mul_le_mul_right x.p hr
  have cut := h.oldCut
  have total := h.old.bound
  have orig := h.old.order
  have same : SamePrefix v w l := fun i hi => (h.same i hi).symm
  by_cases early : f < l
  · exact ⟨f,g.copy same early (by omega),by omega,by omega,by omega,rfl,by omega,by omega⟩
  have pre : Reads w x s l :=
    (g.restrict (by omega) (by omega) (by omega)).copy same (Nat.le_refl _) (by omega)
  obtain ⟨e,le,old⟩ := extend_right pre (by
    intro i hi
    rw [h.same i (by omega)]
    exact g.left i hi)
  have stop : e < b := by
    apply Nat.lt_of_not_ge
    intro bad
    rcases hold with hold|hold
    · have := no_cover h.oldCurrent hx h.old old.toReads (by omega) (by omega)
        (by omega) bad (by intro; omega)
      omega
    · have := hold old.toReads (by omega) bad;omega
  have cost := left_loss h.oldCurrent h.old h.oldCut (Nat.le_refl _) h.oldSide old hx (by omega) stop
  exact ⟨e,old,by omega,stop,by omega,by omega,by omega,by omega⟩

theorem pull_aux {r : Nat} (hr : 10 ≤ r) (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (hlen : s+r*x.p+21*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (hold : a+11*y.p ≤ b) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+r*x.p < min e l ∧
      min e l = min f l ∧ e < min e l + 21*x.p ∧ f < min f l + 21*x.p := by
  exact h.pull_strict hr g hx hs hf hlen gz hA (.inl hold)

theorem pull31 (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (h31 : s+31*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (_hB : d ≤ B) (hold : a+11*y.p ≤ b) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+10*x.p < e ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨e,old,lo,hi,stay,same,cost,loss⟩ :=
    h.pull_aux (r := 10) (by decide) g hx hs hf (by omega) gz hA hold
  exact ⟨e,old,lo,hi,by omega,by omega,by omega⟩

/-- The inverse to carry for a full new mark. In particular, pulling a
new 52-mark yields an old run long enough to apply carry_order. -/
theorem pull_closed (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (h53 : s+52*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (_hB : d ≤ B) (hold : ∀ {i j}, Reads w x i j → i ≤ a → b ≤ j → i = a) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+31*x.p < e ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨e,old,lo,hi,stay,same,cost,loss⟩ :=
    h.pull_strict (r := 31) (by decide) g hx hs hf (by omega) gz hA (.inr hold)
  exact ⟨e,old,lo,hi,by omega,by omega,by omega⟩

theorem pull (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (h53 : s+52*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (_hB : d ≤ B) (hold : a+11*y.p ≤ b) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+31*x.p < e ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨e,old,lo,hi,stay,same,cost,loss⟩ :=
    h.pull_aux (r := 31) (by decide) g hx hs hf (by omega) gz hA hold
  exact ⟨e,old,lo,hi,by omega,by omega,by omega⟩

end LeftChange
end Burnside253.Geometry
