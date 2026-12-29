-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingChoice

/-! Interior periodicity of the descending choice.

Three copies in a direction shield a request from every possible
continuation, by Incoming.independent. A dependency on a larger
period cannot reach a translate of the original site. Thus four
copies on each side of a comparison suffice. -/
namespace Burnside253.Incoming
open Descending

variable {A : Chain} {n : ℤ} {i j e r : ℕ}

/-- The sites i,...,e agree with their translates. Both windows are
live and the equality includes the rule for breaking ties. -/
structure Repetition (A : Chain) (i e r : ℕ) : Prop where
  pos : 0 < r
  first : live A i
  last : live A (e+r)
  same : ∀ t, i ≤ t → t ≤ e → entry A t = entry A (t+r)

namespace Repetition

private theorem living (p : Repetition A i e r) (lo : i ≤ j) (hi : j ≤ e+r) :
    live A j := ⟨p.first.1.trans_le lo,hi.trans p.last.2⟩

private theorem next_add (pos : 0 < j) (r : ℕ) (d : Bool) :
    next (j+r) d = next j d + r := by
  cases d <;> simp only [next,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem next_back (pos : 1 < j) (d : Bool) :
    next (next j d) (!d) = j := by
  cases d <;> simp only [next,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem next_bounds (j : ℕ) (d : Bool) :
    next j d ≤ j+1 ∧ j ≤ next j d + 1 := by
  cases d <;> simp only [next,Bool.false_eq_true,↓reduceIte] <;> omega

theorem site_eq (p : Repetition A i e r) (lo : i < j) (hi : j < e) (d : Bool) :
    site A j d = site A (j+r) d := by
  have := next_bounds j d
  unfold site
  rw [next_add (by omega : 0 < j),
    ← p.same j (by omega) (by omega),← p.same (next j d) (by omega) (by omega)]

theorem pay_eq (p : Repetition A i e r) (lo : i < j) (hi : j < e) (d : Bool) :
    paySite A j d = paySite A (j+r) d := by
  have ge (d) : next (j+r) d = next j d + r := next_add (by omega) r d
  have nb (d) : entry A (next (j+r) d) = entry A (next j d) := by
    have := next_bounds j d
    rw [ge,←p.same (next j d) (by omega) (by omega)]
  have same : eligible A j ↔ eligible A (j+r) := by
    simp only [eligible,proposed,p.site_eq lo hi,orientedTag,p.same j lo.le hi.le]
  by_cases ok : eligible A j
  · unfold paySite
    simp only [ite_eq_left ok,ite_eq_left (same.mp ok),proposed,p.site_eq lo hi,orientedTag,
      p.same j lo.le hi.le,nb]
  rw [pay_plain ok,pay_plain (mt same.mpr ok),p.site_eq lo hi]

theorem cell_eq (p : Repetition A i e r) (lo : i < j) (hi : j < e) (d : Bool) :
    atSite A j d = atSite A (j+r) d := by
  have := next_bounds j (!d)
  unfold atSite
  rw [p.pay_eq lo hi,next_add (by omega : 0 < j),
    ← p.same (next j (!d)) (by omega) (by omega)]

theorem silent_iff (p : Repetition A i e r) (lo : i+1 < j) (hi : j+1 < e) (d : Bool) :
    silent A j d ↔ silent A (j+r) d := by
  have := next_bounds j d
  have left : live A (next j d) := p.living (by omega) (by omega)
  have right : live A (next j d+r) := p.living (by omega) (by omega)
  unfold silent
  rw [next_add (by omega : 0 < j),p.site_eq (by omega : i < j) (by omega),
    p.site_eq (by omega : i < next j d) (by omega)]
  simp only [left,right]

/-- Read the first m cells of a walk in the order in which the request
sees them. Nothing about the remaining walk is needed. -/
private theorem walk_segment (d : Bool) (z : ℕ → ℕ) (F : ℕ → Cell)
    (successor : ∀ t, z (t+1) = next (z t) d)
    (a m : ℕ) (good : ∀ t, a ≤ t → t < a+m → live A (z t) ∧ atSite A (z t) d = F t) :
    ∃ tail, walk A (z a) d = seg F a m ++ tail := by
  induction m generalizing a with
  | zero => exact ⟨_,by rw [seg,List.nil_append]⟩
  | succ m ih =>
    obtain ⟨ha,eq⟩ := good a le_rfl (by omega)
    obtain ⟨tail,h⟩ := ih (a+1) (fun t l u => good t (by omega) (by omega))
    exact ⟨tail,by rw [walk_eq ha,eq,← successor,h,seg,List.cons_append]⟩

private def along (j : ℕ) (d : Bool) (t : ℕ) : ℕ :=
  if d then j+(t+1) else j-(t+1)

private theorem along_start (j : ℕ) (d : Bool) : along j d 0 = next j d := rfl

private theorem along_next (j : ℕ) (d : Bool) (t : ℕ) :
    along j d (t+1) = next (along j d t) d := by
  cases d <;> simp only [along,next,Bool.false_eq_true,↓reduceIte] <;> omega

/-- Every request starting at a neighbour gets the same answer on
the translated walk, for an arbitrary counter and requested bit. -/
theorem request_eq (p : Repetition A i e r) (h : Valid A n)
    (lo : i+3*r < j) (hi : j+3*r < e) (d : Bool) (idx : ℕ) (s : Bool) :
    request n (walk A (next j d) d) idx s =
      request n (walk A (next (j+r) d) d) idx s := by
  let z := along j d
  let F := fun t => atSite A (z t) d
  have interior (t : ℕ) (ht : t < 3*r) : i < z t ∧ z t < e := by
    unfold z along
    split <;> omega
  have shifted (t : ℕ) (ht : t < 3*r) : along (j+r) d t = z t + r := by
    unfold z along
    split <;> omega
  have same (t : ℕ) (ht : t < 2*r) : F (t+r) = F t := by
    have a := interior t (by omega)
    have b := interior (t+r) (by omega)
    unfold F
    cases d
    · have eq : z (t+r)+r = z t := by
        simp only [z,along,Bool.false_eq_true,↓reduceIte] at *;omega
      exact (p.cell_eq b.1 b.2 false).trans (by rw [eq])
    · have eq : z (t+r) = z t+r := by
        simp only [z,along,↓reduceIte];omega
      rw [eq]
      exact (p.cell_eq a.1 a.2 true).symm
  have linked : Linked F r := by
    intro t ht
    have a := interior t (by omega)
    have ip := p.first.1
    have back : next (z (t+1)) (!d) = z t := by
      rw [show z (t+1) = next (z t) d from along_next _ _ _,next_back (by omega)]
    change (entry A (next (z t) d)).p = (entry A (z (t+1))).p ∧
      (entry A (next (z (t+1)) (!d))).p = (entry A (z t)).p
    rw [back,show z (t+1) = next (z t) d from along_next _ _ _]
    exact ⟨rfl,rfl⟩
  have good (t : ℕ) (ht : t < 2*r) : (F t).t.Good n := by
    have a := interior t (by omega)
    exact pay_good h.toGood (p.living a.1.le (by omega)) d
  obtain ⟨left,l⟩ := walk_segment (A:=A) d z F (along_next j d) 0 (3*r) (by
    intro t _ u
    have a := interior t (by omega)
    exact ⟨p.living a.1.le (by omega),rfl⟩)
  obtain ⟨right,b⟩ := walk_segment (A:=A) d (along (j+r) d) F (along_next _ _) 0 (3*r) (by
    intro t _ u
    have a := interior t (by omega)
    rw [shifted t (by omega)]
    exact ⟨p.living (by omega) (by omega),(p.cell_eq a.1 a.2 d).symm⟩)
  rw [← along_start,← along_start (j+r),l,b]
  exact independent p.pos same linked good left right idx s


/-- If the only possible direct dependencies (strictly larger neighbours)
agree, the translated admissible sets agree. -/
theorem allow_eq (p : Repetition A i e r) (h : Valid A n)
    (lo : i+3*r < j) (hi : j+3*r < e)
    (larger : ∀ d, (entry A j).p < (entry A (next j d)).p →
      solve A n (next j d) = solve A n (next j d+r)) (d : Bool) :
    allow A n (solve A n) j d = allow A n (solve A n) (j+r) d := by
  funext b
  have := p.pos
  have bounds := next_bounds j d
  have quiet := p.silent_iff (by omega : i+1 < j) (by omega) d
  have query := p.request_eq h lo hi d 0 b
  have shift := next_add (by omega : 0 < j) r d
  rw [shift] at query
  unfold allow
  rw [shift,← p.same j (by omega) (by omega),← p.same (next j d) (by omega) (by omega)]
  by_cases silent : Descending.silent A j d
  · rw [ite_eq_left silent,ite_eq_left (quiet.mp silent)]
  rw [ite_eq_right silent,ite_eq_right (mt quiet.mpr silent),query]
  by_cases bigger : (entry A j).p < (entry A (next j d)).p
  · rw [larger d bigger]
  rw [ite_eq_right bigger,ite_eq_right bigger]

theorem solve_step (p : Repetition A i e r) (h : Valid A n)
    (lo : i+3*r < j) (hi : j+3*r < e)
    (larger : ∀ d, (entry A j).p < (entry A (next j d)).p →
      solve A n (next j d) = solve A n (next j d+r)) :
    solve A n j = solve A n (j+r) := by
  have hj : live A j := p.living (by omega) (by omega)
  have hj' : live A (j+r) := p.living (by omega) (by omega)
  rw [solve_eq A n j,solve_eq A n (j+r)]
  simp only [step,basis,hj,hj',↓reduceIte]
  rw [p.allow_eq h lo hi larger false,p.allow_eq h lo hi larger true,
    p.site_eq (by omega : i < j) (by omega),p.pay_eq (by omega : i < j) (by omega),p.same j (by omega) (by omega)]

/-- An induction on the heights of entries stays in the open interval
(j-r,j+r). Either boundary has the same period as j, so neither can
be a strictly larger successor of a site of period at least p(j). -/
theorem solve_shift (p : Repetition A i e r) (h : Valid A n)
    (lo : i+4*r ≤ j) (hi : j+4*r ≤ e) :
    solve A n j = solve A n (j+r) := by
  have pos := p.pos
  let P : ℕ → Prop := fun t =>
    j < t+r → t < j+r → (entry A j).p ≤ (entry A t).p →
    solve A n t = solve A n (t+r)
  have aux : ∀ t, live A t → P t := by
    apply descending
    intro t _ ih left right ge
    apply p.solve_step h (by omega) (by omega)
    intro d tall
    have sides := next_bounds t d
    have above := lt_of_le_of_lt ge tall
    have active : live A (next t d) := p.living (by omega) (by omega)
    apply ih (next t d) active tall _ _ above.le
    · by_contra! bad
      have eq : next t d+r = j := by omega
      have per := p.same (next t d) (by omega) (by omega)
      rw [eq] at per
      rw [per] at above
      exact (lt_irrefl _ above)
    · by_contra! bad
      have eq : next t d = j+r := by omega
      rw [eq,← p.same j (by omega) (by omega)] at above
      exact (lt_irrefl _ above)
  exact aux j (p.living (by omega) (by omega)) (by omega) (by omega) le_rfl

end Repetition

/-- Pointwise periodicity with four full copies guarding each side.
The hypothesis covers the indices i,...,e and the translated indices
i+r,...,e+r. There are no assumptions on the exterior of that window. -/
theorem Valid.solve_periodic (h : Valid A n) (hr : 0 < r)
    (li : live A i) (le : live A (e+r))
    (same : ∀ t, i ≤ t → t ≤ e → entry A t = entry A (t+r))
    (lo : i+4*r ≤ j) (hi : j+4*r ≤ e) :
    solve A n j = solve A n (j+r) :=
  (show Repetition A i e r from ⟨hr,li,le,same⟩).solve_shift h lo hi

/-- Eighteen shifts of room suffice for nine shifts of comparisons,
including both endpoints, hence ten identical successive blocks. -/
theorem Valid.solve_ten (h : Valid A n) (hr : 0 < r)
    (li : live A i) (le : live A (i+18*r))
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r)) :
    ∀ j, i+4*r ≤ j → j ≤ i+13*r → solve A n j = solve A n (j+r) := by
  intro t lo hi
  exact h.solve_periodic (e:=i+17*r) hr li (by rw [show i+17*r+r = i+18*r by omega];exact le)
    (fun u l b => same u l (by omega)) lo (by omega)

/-- The slightly wider window used when one additional site or copy
must be reserved at a cut. -/
theorem Valid.solve21 (h : Valid A n) (hr : 0 < r)
    (li : live A i) (le : live A (i+21*r))
    (same : ∀ t, i ≤ t → t+r ≤ i+21*r → entry A t = entry A (t+r)) :
    ∀ j, i+5*r ≤ j → j ≤ i+14*r → solve A n j = solve A n (j+r) := by
  intro t lo hi
  exact h.solve_periodic (e:=i+20*r) hr li (by rw [show i+20*r+r = i+21*r by omega];exact le)
    (fun u l b => same u l (by omega)) (by omega) (by omega)

end Burnside253.Incoming
