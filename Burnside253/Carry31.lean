-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Carry

/-! At the 31-period input threshold the surviving reading might have
only between 10 and 11 periods. A shift by 20 periods transports the
old left blocker into the common interval and still forces order. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {w v : List α} {x y z : Line α}
  {s e f a b l c d A B : Nat}

private theorem shift20 (x : Line α) (j : Nat) :
    x.letter (j+20*x.p) = x.letter j := by
  suffices aux : ∀ k : Nat, x.letter (j+k*x.p) = x.letter j from aux 20
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,x.periodic,ih]

namespace LeftChange

/-- The threshold 31 suffices for left-to-right order as well.
If the new central line covered the transported run, it would have
period q strictly less than 10p. At a−1 and a−1+q we can compare x
using z after shifting left by 20p. This violates the old blocker. -/
theorem carry_order31 (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (h31 : s+31*x.p ≤ e) (gz : Run v z A B) (_hA : A ≤ c) (hB : d ≤ B) :
    ∃ f, Run v x s f ∧ s < A ∧ f < B ∧ s+10*x.p < f ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨f,gn,_,stop,stay,loss,add,same⟩ := h.carry g hx hs he h31
  refine ⟨f,gn,?_,by omega,by omega,loss,add⟩
  apply Nat.lt_of_not_ge
  intro cover
  have hp := x.pos
  have hq := y.pos
  have period := h.lengthEq
  have ne : x ≠ z := by
    intro eq
    have atEnd := gz.at_pos f (by omega) (by omega)
    rw [← eq] at atEnd
    exact gn.right atEnd
  have mt : Match x z s (f-s) :=
    gn.common gz.toReads (Nat.le_refl _) cover (Nat.le_refl _) (by omega)
  have short := (Geometry.overlap hx h.newCurrent ne mt).1
  have pq := (special_period hx h.newCurrent ne
    (mt.inside (a := s) (by omega) (by omega))).2.1
  have ov := (g.ordered_overlap h.old hx h.oldCurrent hs he).1
  have cut := h.oldCut
  have part := (h.old_cost_aux (r:=10) g hx hs he (by omega)).1
  have side := h.oldSide.bound hx
    (g.restrict (a:=l) (b:=min e a) (by omega) (by omega) (by omega))
    (Nat.le_refl _) (by omega)
  let j := a-1-20*x.p
  have lo : s ≤ j := by unfold j;omega
  have pos : j+20*x.p+1 = a := by unfold j;omega
  have agree : x.letter (j+20*x.p) = x.letter (j+20*x.p+y.p) := by
    rw [shift20,show j+20*x.p+y.p = j+y.p+20*x.p by omega,shift20,
      mt j lo (by omega),mt (j+y.p) (by omega) (by omega),period,z.periodic]
  have sameOld := g.common (h.old.toReads) (l := a) (r := e)
    (by omega) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt he)
  apply h.old.left _ pos
  rw [g.at_pos _ (by omega) (by omega),agree,sameOld _ (by omega) (by omega),y.periodic]

/-- Split the loss at the cut into the short side and the overlap.
The preceding or following period may be much smaller. -/
private theorem loss_bounds {W : List α} {t : Line α} {i j k : Nat}
    (ht : S.current t) (gt : Run W t i j) (cut : l ≤ k)
    (left : i ≤ k) (side : Side S W l k)
    (g : Run W x s f) (hx : S.current x) (hs : s < i) (hf : f < j)
    (before : s < l) :
    f < l+21*x.p ∧ f < l+11*x.p+t.p ∧ (t.p = x.p → f < l+11*x.p) := by
  have hp := x.pos
  obtain ⟨ov,_,sum,eq⟩ := g.ordered_overlap gt hx ht hs hf
  by_cases early : f ≤ l
  · omega
  have bound := side.bound hx
    (g.restrict (a := l) (b := min f k) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

/-- A long run not covered by an old run of length r has a one-sided
budget of less than r+21, improved to r+12 or r+11 on the small side.
For r = 52 this gives 74, 65, 64. With r = 74 the first bound is 95. -/
theorem fresh_short {r : Nat} (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (gz : Run v z A B) (hA : A ≤ c) (hold : a+11*y.p ≤ b)
    (hr : 20 ≤ r) (fresh : ∀ e, Run w x s e → s < a → e < b → e < s+r*x.p) :
    f < s+(r+21)*x.p ∧ (y.p ≤ x.p → f < s+(r+12)*x.p) ∧
      (y.p = x.p → f < s+(r+11)*x.p) := by
  have hp := x.pos
  have thresh := Nat.mul_le_mul_right x.p hr
  rw [Nat.add_mul,Nat.add_mul r 12,Nat.add_mul r 11]
  by_cases small : f < s+31*x.p
  · omega
  obtain ⟨e,old,lo,hi,stay,same,_,_⟩ :=
    h.pull_aux (r := 10) (by decide) g hx hs hf (by omega) gz hA hold
  have prev := fresh e old lo hi
  have eq := h.lengthEq
  have bounds := loss_bounds h.newCurrent gz h.newCut hA h.newSide g hx hs hf (by omega)
  omega

/-- Symmetric exclusion of a disappearing old long reading. -/
theorem lost_short {r : Nat} (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (gz : Run v z A B) (hA : A ≤ c) (hB : d ≤ B)
    (hr : 20 ≤ r) (lost : ∀ f, Run v x s f → s < A → f < B → f < s+r*x.p) :
    e < s+(r+21)*x.p ∧ (y.p ≤ x.p → e < s+(r+12)*x.p) ∧
      (y.p = x.p → e < s+(r+11)*x.p) := by
  have hp := x.pos
  have thresh := Nat.mul_le_mul_right x.p hr
  rw [Nat.add_mul,Nat.add_mul r 12,Nat.add_mul r 11]
  by_cases small : e < s+31*x.p
  · omega
  obtain ⟨f,gn,lo,hi,keep,_,_⟩ := h.carry_order31 g hx hs he (by omega) gz hA hB
  have new := lost f gn lo hi
  obtain ⟨f',gn',_,_,_,_,_,same⟩ := h.carry g hx hs he (by omega)
  have equal := (gn'.coincide gn (by omega) (by omega)).2
  have before := (h.old_cost_aux (r:=10) g hx hs he (by omega)).1
  have bounds := loss_bounds h.oldCurrent h.old h.oldCut (Nat.le_refl _) h.oldSide
    g hx hs he (by omega)
  omega

end LeftChange
end Burnside253.Geometry
