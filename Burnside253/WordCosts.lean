-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Query
import Burnside253.Geometry

/-! A word-level sufficient condition for the directed table bounds. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {w v : List α} {x y z : Line α}
  {s e a b l c d : ℕ}

/-- On a non-increasing period edge the surviving endpoint costs less
than 12 periods, for both deletion and addition. -/
theorem cheap_end (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : (s+31*x.p ≤ e ∨ s+20*x.p+(e-a) ≤ e)) :
    ∃ f, Run v x s f ∧ e < f+21*x.p ∧ f < e+21*x.p ∧
      (y.p ≤ x.p → e < f+12*x.p ∧ f < e+12*x.p) := by
  obtain ⟨f,g',stop,stay,keep,old,new,same⟩ := one_end_paid h g hx hs he hlen
  refine ⟨f,g',by omega,by omega,?_⟩
  intro cost
  have px := x.pos
  have eq := h.lengthEq
  by_cases early : e < l
  · have := same early; omega
  have ov := (g.ordered_overlap h.old hx h.oldCurrent hs he).2.2.1
  have left := h.oldCut
  have right := h.newCut
  have short := h.oldSide.bound hx
    (g.restrict (a := l) (b := min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  have short' := h.newSide.bound hx
    (g'.restrict (a := l) (b := min f c) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  by_cases done : f ≤ c
  · omega
  by_cases hn : x = z
  · subst z
    exact (g'.right (h.newRead.at_pos f (by omega) stop)).elim
  have hm : Match x z c (f-c) :=
    g'.common h.newRead (by omega) (by omega) (by omega) (by omega)
  have := (overlap hx h.newCurrent hn hm).2.1
  omega

/-- A column switch, allowing equal lengths and the reverse orientation
of a turn. Orientation here refers to the before/after pair of words. -/
def Edit (S : Family α) (p q : ℕ) (X Y : ℤ) : Prop :=
  X = Y ∨ ∃ (w v : List α) (x y z : Line α) (s e a b l c d f : ℕ),
    x.p = p ∧ y.p = q ∧ LeftChange S w v y z a b l c d ∧
    Run w x s e ∧ S.current x ∧ s < a ∧ e < b ∧ (s+31*x.p ≤ e ∨ s+20*x.p+(e-a) ≤ e) ∧ Run v x s f ∧
    ((X = (e:ℤ)-s ∧ Y = (f:ℤ)-s) ∨ (Y = (e:ℤ)-s ∧ X = (f:ℤ)-s))

theorem Edit.bounds {p q : ℕ} {X Y : ℤ} (hp : 0 < p) (h : Edit S p q X Y) :
    X < Y+21*p ∧ (q ≤ p → X < Y+12*p) := by
  rcases h with eq|⟨w,v,x,y,z,s,e,a,b,l,c,d,f,rfl,rfl,h,g,hx,hs,he,hl,g',eq⟩
  · omega
  obtain ⟨u,gu,b₁,b₂,b₃⟩ := cheap_end h g hx hs he hl
  have ef : f = u := by
    rcases lt_trichotomy f u with less|eq|more
    · exact (g'.right (gu.at_pos f g'.order less)).elim
    · exact eq
    · exact (gu.right (g'.at_pos u gu.order more)).elim
  omega

theorem of_edits {t : Adaptive.Site} {n : ℤ} {pLeft : ℕ}
    (hp : 0 < t.p)
    (sum : ∀ l s b, t.H n - 20*t.p < t.F l s b + t.F l (!s) b ∧
      t.F l s b + t.F l (!s) b < t.H n + 20*t.p)
    (row : ∀ l l' s b, Edit S t.p pLeft (t.F l s b) (t.F l' s b))
    (col : ∀ l s b b', Edit S t.p t.q (t.F l s b) (t.F l s b')) : t.Good n :=
  ⟨hp,sum,fun l l' s b => ((row l l' s b).bounds hp).1,
    fun l s b b' => ((col l s b b').bounds hp).1,
    fun le l s b b' => ((col l s b b').bounds hp).2 le⟩

end Burnside253.Geometry

namespace Burnside253.Adaptive
open Geometry

/-- Pick a triple over the two admitted neighbour sets. A tie may be
resolved by either bit for this bound. Equivariance of a tie rule is separate. -/
structure Minimum (t : Site) (L R : Bool → Prop) (l s b : Bool) : Prop where
  left : L l
  right : R b
  low : ∀ i, L i → ∀ j, R j → ∀ x, t.F l s b ≤ t.F i x j

private theorem choose_bit (L : Bool → Prop) (ne : ∃ i, L i) (f : Bool → ℤ) :
    ∃ i, L i ∧ ∀ j, L j → f i ≤ f j := by
  by_cases h : L false
  · by_cases h' : L true
    · rcases le_total (f false) (f true) with le|le
      · exact ⟨false,h,by intro j hj; cases j <;> omega⟩
      · exact ⟨true,h',by intro j hj; cases j <;> omega⟩
    · exact ⟨false,h,by intro j hj; cases j; exact le_rfl; contradiction⟩
  · have hh : L true := by obtain ⟨i,hi⟩ := ne; cases i <;> tauto
    exact ⟨true,hh,by intro j hj; cases j; contradiction; exact le_rfl⟩

theorem minimum_exists (t : Site) {L R : Bool → Prop} (hl : ∃ i, L i) (hr : ∃ b, R b) :
    ∃ l s b, Minimum t L R l s b := by
  classical
  have bits : ∀ i j, ∃ x, ∀ y, t.F i x j ≤ t.F i y j := by
    intro i j
    obtain ⟨x,_,h⟩ := choose_bit (fun _ => True) ⟨false,trivial⟩ (fun s => t.F i s j)
    exact ⟨x,fun y => h y trivial⟩
  let s i j := (bits i j).choose
  have cols (i : Bool) := choose_bit R hr (fun j => t.F i (s i j) j)
  let b i := (cols i).choose
  obtain ⟨l,el,minl⟩ := choose_bit L hl (fun i => t.F i (s i (b i)) (b i))
  refine ⟨l,s l (b l),b l,el,(cols l).choose_spec.1,?_⟩
  intro i hi j hj x
  exact (minl i hi).trans (((cols i).choose_spec.2 j hj).trans ((bits i j).choose_spec x))

variable {t : Site} {n : ℤ} {L R : Bool → Prop} {l b s : Bool}

theorem accepted (good : t.Good n) (w : Minimum t L R l s b) {tail : List Site}
    (hr : ∀ j, R j → ask n tail 0 j = true) : ask n (t :: tail) 0 s = true :=
  winner good (w.low l w.left b w.right (!s)) (hr b w.right)

theorem sharp_output (good : t.Good n) (w : Minimum t L R l s b)
    (pL : ℕ) (row : pL ≤ t.p → ∀ i j x y, t.F i x y < t.F j x y + 12*t.p)
    {a c : Bool} (ha : L a) (hc : R c) :
    2*t.F a s c < t.H n + 62*t.p ∧
    ((pL ≤ t.p ∨ t.q ≤ t.p) → 2*t.F a s c < t.H n + 53*t.p) ∧
    (pL ≤ t.p → t.q ≤ t.p → 2*t.F a s c < t.H n + 44*t.p) := by
  have := w.low a ha c hc (!s)
  have := (good.sum a s c).2
  have := good.row a l s c
  have := good.col l s c b
  by_cases hl : pL ≤ t.p
  · have := row hl a l s c
    by_cases hr : t.q ≤ t.p
    · have := good.small hr l s c b
      omega
    · omega
  · by_cases hr : t.q ≤ t.p
    · have := good.small hr l s c b
      omega
    · omega

end Burnside253.Adaptive
