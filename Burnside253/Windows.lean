import Std

/-!
# Cuts of a periodic window

The cuts are absolute positions. A cell is a half-open interval. Cutting at
its boundary does not split it. In particular, two cuts through one cell
must only use one unit in the count of split cells. No group-theoretic
hypotheses enter this geometric part of the proof.
-/
namespace Burnside253.Windows

/-- The first `size` translates of a nonempty mark of width at most one turn. -/
structure Grid where
  first : Nat
  step : Nat
  width : Nat
  size : Nat
  pos : 0 < width
  fits : width ≤ step

namespace Grid
variable (G : Grid)

def lo (i : Nat) : Nat := G.first + i * G.step
def hi (i : Nat) : Nat := G.lo i + G.width

/-- Number of cells whose left endpoint lies strictly before the cut. -/
def starts (a : Nat) : Nat := min G.size ((a + G.step - 1 - G.first) / G.step)
/-- Number of cells whose right endpoint lies at or before the cut. -/
def ends (b : Nat) : Nat := min G.size ((b + G.step - G.width - G.first) / G.step)

theorem starts_spec {i a : Nat} : i < G.starts a ↔ i < G.size ∧ G.lo i < a := by
  have p := G.pos
  have f := G.fits
  rw [starts, Nat.lt_min, Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (show 0 < G.step by omega),
    Nat.add_mul, Nat.one_mul, lo]
  omega

theorem ends_spec {i b : Nat} : i < G.ends b ↔ i < G.size ∧ G.hi i ≤ b := by
  have p := G.pos
  have f := G.fits
  rw [ends, Nat.lt_min, Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (show 0 < G.step by omega),
    Nat.add_mul, Nat.one_mul, hi, lo]
  omega

theorem ends_le_starts (a : Nat) : G.ends a ≤ G.starts a := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨hi,hb⟩ := G.ends_spec.mp z
  have := G.starts_spec.mpr ⟨hi,show G.lo (G.starts a) < a by
    unfold Grid.hi at hb
    have := G.pos
    omega⟩
  omega

theorem starts_le_ends_add_one (a : Nat) : G.starts a ≤ G.ends a + 1 := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨hi,ha⟩ := G.starts_spec.mp z
  rw [lo, Nat.add_mul, Nat.one_mul] at ha
  have := G.ends_spec.mpr
    ⟨show G.ends a < G.size by omega,show G.hi (G.ends a) ≤ a by
      rw [Grid.hi, lo]
      have := G.fits
      omega⟩
  omega

/-- Cell indices in [a,b) form one consecutive segment, even when b<a. -/
theorem contains_iff {a b i : Nat} :
    (i < G.size ∧ a ≤ G.lo i ∧ G.hi i ≤ b) ↔
    G.starts a ≤ i ∧ i < G.ends b := by
  have H := G.starts_spec (a:=a) (i:=i)
  have K := G.ends_spec (b:=b) (i:=i)
  omega

def whole (a b : Nat) : Nat := G.ends b - G.starts a

@[simp] theorem empty (a : Nat) : G.whole a a = 0 :=
  Nat.sub_eq_zero_of_le (G.ends_le_starts a)

theorem one_cut (a b c : Nat) :
    G.whole a c ≤ G.whole a b + G.whole b c + 1 := by
  unfold whole
  have := G.starts_le_ends_add_one b
  omega

theorem starts_mono {a b : Nat} (h : a ≤ b) : G.starts a ≤ G.starts b := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨hi,ha⟩ := G.starts_spec.mp z
  exact Nat.lt_irrefl _ (G.starts_spec.mpr ⟨hi, Nat.lt_of_lt_of_le ha h⟩)

theorem ends_mono {a b : Nat} (h : a ≤ b) : G.ends a ≤ G.ends b := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨hi,ha⟩ := G.ends_spec.mp z
  exact Nat.lt_irrefl _ (G.ends_spec.mpr ⟨hi, Nat.le_trans ha h⟩)


/-- A cell wholly in [a,c) split strictly by b. -/
def Split (a b c : Nat) : Prop :=
  ∃ i, i < G.size ∧ a ≤ G.lo i ∧ G.lo i < b ∧ b < G.hi i ∧ G.hi i ≤ c

theorem split_iff {a b c : Nat} :
    G.Split a b c ↔
    G.starts a ≤ G.ends b ∧ G.ends b < G.starts b ∧ G.starts b ≤ G.ends c := by
  have h := G.starts_le_ends_add_one b
  constructor
  · rintro ⟨i,hi,ha,hb,hb',hc⟩
    have h₁ := G.contains_iff.mp ⟨hi,ha,hc⟩
    have h₂ := G.starts_spec.mpr ⟨hi,hb⟩
    have h₃ := G.ends_spec (b:=b) (i:=i)
    omega
  · rintro ⟨ha,hb,hc⟩
    obtain ⟨hi,hl,hr⟩ := (G.contains_iff (i:=G.ends b) (a:=a) (b:=c)).mpr ⟨ha,by omega⟩
    have h₁ := (G.starts_spec.mp hb).2
    have h₂ := G.ends_spec (b:=b) (i:=G.ends b)
    exact ⟨_,hi,hl,h₁,by omega,hr⟩

theorem cut_eq {a b c : Nat} (ha : a ≤ b) (hc : b ≤ c) :
    G.whole a c = G.whole a b + G.whole b c + 1 ↔ G.Split a b c := by
  rw [split_iff]
  have h₁ := G.starts_le_ends_add_one b
  have h₂ := G.ends_le_starts b
  have h₃ := G.starts_mono ha
  have h₄ := G.ends_mono hc
  unfold whole
  omega

theorem cut_le {a b c : Nat} (ha : a ≤ b) (hc : b ≤ c) :
    G.whole a b + G.whole b c ≤ G.whole a c := by
  have h₂ := G.ends_le_starts b
  have h₃ := G.starts_mono ha
  have h₄ := G.ends_mono hc
  unfold whole
  omega

/-- Empty pieces and repeated cuts are allowed. -/
def Ordered (a : Nat) (cuts : List Nat) (c : Nat) : Prop :=
  match cuts with
  | [] => a ≤ c
  | b :: bs => a ≤ b ∧ Ordered b bs c

theorem Ordered.bounds {a c : Nat} {cuts : List Nat} (o : Ordered a cuts c) : a ≤ c := by
  induction cuts generalizing a with
  | nil => exact o
  | cons b bs ih =>
    rw [Ordered] at o
    exact Nat.le_trans o.1 (ih o.2)

/-- Number of cells untouched by all the cuts. -/
def intact (a : Nat) (cuts : List Nat) (c : Nat) : Nat :=
  match cuts with
  | [] => G.whole a c
  | b :: bs => G.whole a b + intact b bs c

/-- Read cuts from left to right. An already split mark starts before
the new left endpoint, so it cannot be counted a second time. -/
def broken (a : Nat) (cuts : List Nat) (c : Nat) : Nat :=
  match cuts with
  | [] => 0
  | b :: bs => (G.whole a c - (G.whole a b + G.whole b c)) + broken b bs c

/-- Equality case. Each cut splits a cell entirely to the right of the
previous cut. This explicitly rules out two cuts in the same cell. -/
def Fresh (a : Nat) (cuts : List Nat) (c : Nat) : Prop :=
  match cuts with
  | [] => True
  | b :: bs => G.Split a b c ∧ Fresh b bs c

theorem count {a c : Nat} {cuts : List Nat} (o : Ordered a cuts c) :
    G.whole a c = G.intact a cuts c + G.broken a cuts c ∧
    G.broken a cuts c ≤ cuts.length ∧
    (G.broken a cuts c = cuts.length ↔ G.Fresh a cuts c) := by
  induction cuts generalizing a with
  | nil => simp [intact, broken, Fresh]
  | cons b bs ih =>
    rw [Ordered] at o
    obtain ⟨sum,bd,eq⟩ := ih o.2
    have lower := G.cut_le o.1 o.2.bounds
    have upper := G.one_cut a b c
    rw [intact, broken, Fresh, List.length_cons, ← G.cut_eq o.1 o.2.bounds, ← eq]
    omega

/-- The first nine shifts of a whole turn are visible in a tenfold
window, even when the first start is at the end of its first turn. -/
theorem nine {q : Nat} (hq : q ≤ G.first) (hh : G.first ≤ q + G.step)
    (hs : 9 ≤ G.size) : 9 ≤ G.whole q (q + 10 * G.step) := by
  have h₀ := G.starts_spec (a:=q) (i:=0)
  have h₈ := G.ends_spec (b:=q + 10*G.step) (i:=8)
  simp only [hi, lo, Nat.zero_mul, Nat.add_zero] at h₀ h₈
  have := G.fits
  unfold whole
  omega

/-- At least four entire consecutive marks survive in the copy. Under
rigidity the flanks contain no whole cell and this increases to five. -/
theorem copy {a b c d e f δ τ : Nat}
    (h : 9 + δ ≤ G.whole a f)
    (flanks : G.whole a b + G.whole e f ≤ τ + δ)
    (side₁ : G.whole b c = 0) (side₂ : G.whole d e = 0) :
    5 ≤ G.whole c d + τ := by
  have t₁ := G.one_cut a b f
  have t₂ := G.one_cut b c f
  have t₃ := G.one_cut c d f
  have t₄ := G.one_cut d e f
  omega

/-- The 10-free or periodic pieces of a rigid middle contain no
cell. Each of its two optional cuts can split at most one. -/
theorem middle {a b c d gL gR : Nat}
    (z₁ : G.whole a b = 0) (z₂ : G.whole b c = 0) (z₃ : G.whole c d = 0)
    (left : a ≠ b → 1 ≤ gL) (right : c ≠ d → 1 ≤ gR) :
    G.whole a d ≤ gL + gR := by
  have h₁ := G.one_cut a b d
  have h₂ := G.one_cut b c d
  by_cases l : a = b
  · subst b
    by_cases r : c = d
    · subst d; omega
    · have := right r; omega
  · have := left l
    by_cases r : c = d
    · subst d; omega
    · have := right r; omega

/-- Upper bound on whole marks between a flank, an outgoing side, and
a left arm. When the arm is empty and not clipped, a cut is redundant. -/
theorem left_zone {a b c d eL : Nat}
    (flank : G.whole a b = 0) (side : G.whole b c = 0)
    (clipped : 0 < eL → a = c) (e : eL ≤ 1) :
    G.whole a d + 2*eL ≤ G.whole c d + 2 ∧
    (c = d → G.whole a d ≤ 1) := by
  have h := G.one_cut a b c
  have k := G.one_cut a c d
  constructor
  · by_cases z : 0 < eL
    · rw [clipped z]; omega
    · omega
  · intro hcd; subst d; omega

theorem right_zone {d e f g eR : Nat}
    (side : G.whole e f = 0) (flank : G.whole f g = 0)
    (clipped : 0 < eR → e = g) (er : eR ≤ 1) :
    G.whole d g + 2*eR ≤ G.whole d e + 2 ∧
    (d = e → G.whole d g ≤ 1) := by
  have h := G.one_cut e f g
  have k := G.one_cut d e g
  constructor
  · by_cases z : 0 < eR
    · rw [clipped z]; omega
    · omega
  · intro hde; subst d; omega

/-- Final rigid-cell count. The two arm estimates are the hypotheses
of the capacity lemma. The conclusion is independent of the exponent
and, in particular, also applies with the 52-period marking threshold.

The single nonempty arm case uses the count in the entire middle:
with two unused cuts it is impossible to reach nine cells. -/
theorem hard {a b c d e f g h i j eL eR gL gR : Nat}
    (ab : G.whole a b = 0) (bc : G.whole b c = 0)
    (de : G.whole d e = 0) (ef : G.whole e f = 0) (fg : G.whole f g = 0)
    (hi' : G.whole h i = 0) (ij : G.whole i j = 0)
    (e₁ : eL ≤ 1) (e₂ : eR ≤ 1) (g₁ : gL ≤ 1) (g₂ : gR ≤ 1)
    (cl : 0 < eL → a = c) (cr : 0 < eR → h = j)
    (gl : d ≠ e → 1 ≤ gL) (gr : f ≠ g → 1 ≤ gR)
    (l : G.whole c d ≤ 1 + 2*eL) (r : G.whole g h ≤ 1 + 2*eR)
    (ll : 0 < G.whole c d → g ≠ h → 0 < G.whole d g + G.whole g h →
      0 < gL → G.whole c d ≤ 2*eL)
    (rr : 0 < G.whole g h → c ≠ d → 0 < G.whole d g + G.whole c d →
      0 < gR → G.whole g h ≤ 2*eR) :
    G.whole a j ≤ 8 := by
  have m := G.middle de ef fg gl gr
  obtain ⟨hl,hl'⟩ := G.left_zone (d:=d) ab bc cl e₁
  obtain ⟨hr,hr'⟩ := G.right_zone (d:=g) hi' ij cr e₂
  have z := G.one_cut a d j
  have y := G.one_cut d g j
  have lzero : c = d → G.whole c d = 0 := by intro H; rw [H, empty]
  have rzero : g = h → G.whole g h = 0 := by intro H; rw [H, empty]
  clear ab bc de ef fg hi' ij cl cr gl gr
  by_cases L : c = d
  · have := hl' L; omega
  by_cases R : g = h
  · have := hr' R; omega
  have sl : G.whole c d + gL ≤ 1 + 2*eL ∨ G.whole d g + G.whole g h = 0 := by
    by_cases H : 0 < G.whole c d ∧ 0 < G.whole d g + G.whole g h ∧ 0 < gL
    · have := ll H.1 R H.2.1 H.2.2; omega
    · omega
  have sr : G.whole g h + gR ≤ 1 + 2*eR ∨ G.whole d g + G.whole c d = 0 := by
    by_cases H : 0 < G.whole g h ∧ 0 < G.whole d g + G.whole c d ∧ 0 < gR
    · have := rr H.1 L H.2.1 H.2.2; omega
    · omega
  omega

/-- Equation (5) of the window section, at actual cuts. In the equality
case there are exactly B cuts, each splitting a different whole mark. -/
theorem tight {a b δ Ω t jh f k s j e : Nat} {cuts : List Nat}
    (order : Ordered a cuts b) (total : G.whole a b = 9 + δ)
    (assign : G.intact a cuts b = Ω + t + jh)
    (terminal : t ≤ min 1 (f+e) + δ) (frac : jh ≤ j)
    (parts : cuts.length + e ≤ f+1+k+s+j) :
    9+δ = Ω + t + jh + G.broken a cuts b ∧
    G.broken a cuts b + e ≤ f+1+k+s+j ∧
    8+e ≤ Ω+f+k+s+2*j+min 1 (f+e) ∧
    (8+e = Ω+f+k+s+2*j+min 1 (f+e) →
      G.Fresh a cuts b ∧ cuts.length + e = f+1+k+s+j ∧ jh = j ∧ t = min 1 (f+e) + δ) := by
  obtain ⟨sum,upper,eq⟩ := G.count order
  rw [← eq]
  omega

/-- The one-side case with at most one reader forces equality throughout. -/
theorem joint {a b δ Ω t jh f s e : Nat} {cuts : List Nat}
    (order : Ordered a cuts b) (total : G.whole a b = 9 + δ)
    (assign : G.intact a cuts b = Ω + t + jh)
    (terminal : t ≤ min 1 (f+e) + δ) (frac : jh ≤ 0)
    (parts : cuts.length + e ≤ f+1+2+s+0)
    (flanks : f+e ≤ 2) (sides : s ≤ 1) (capacity : Ω ≤ 2+2*e) :
    f+e = 2 ∧ s = 1 ∧ Ω = 2 + 2*e ∧ G.Fresh a cuts b ∧
      cuts.length + e = f+1+2+s ∧ t = 1+δ := by
  obtain ⟨_,_,lower,sharp⟩ := G.tight order total assign terminal frac parts
  obtain ⟨fresh,eq,_,teq⟩ := sharp (by omega)
  exact ⟨by omega,by omega,by omega,fresh,eq,by omega⟩

end Grid

/-- A run of length B and period d translated by v, with first start a.
A free side cannot contain a 10th power in any such translate. -/
def FreeSide (a v B d l r : Nat) : Prop :=
  ∀ j x : Nat, l ≤ x → x + 10*d ≤ r → a + j*v ≤ x →
    x + 10*d ≤ a + j*v + B → False

/-- A periodic flank cannot cover the first eleven periods of a run
together with the left blocker. -/
def Flank (a v d l r : Nat) : Prop :=
  ∀ j : Nat, l < a + j*v → a + j*v + 11*d ≤ r → False

/-- Assumptions on actual long marks in an arm [l,r). Use the union of
the marks of the two words after identifying their common interval.
The blocker clauses only concern portions of the run visible in the arm. -/
structure Arm (a v B d l r : Nat) (mark : Nat → Nat → Prop) : Prop where
  inside : ∀ L R, mark L R → l < L → R < r → False
  leftBlock : ∀ L R j, mark L R →
    l < a+j*v → a+j*v+11*d ≤ r → L < a+j*v → a+j*v+11*d ≤ R → False
  rightBlock : ∀ L R j, mark L R →
    l+11*d ≤ a+j*v+B → a+j*v+B < r →
    L+11*d ≤ a+j*v+B → a+j*v+B < R → False
  /-- Two adjacent disjoint separators cannot both be clear. -/
  meet : ∀ j z, l ≤ z → z+20*d ≤ r → a+j*v ≤ z → z+20*d ≤ a+j*v+B →
    ∃ L R, mark L R ∧ L < z+20*d ∧ z < R

section Run
variable {a v B d l r : Nat} {mark : Nat → Nat → Prop}

theorem Arm.bound (h : Arm a v B d l r mark) (j : Nat)
    (hd : 0 < d) (hv : 21*d ≤ v) (hB : 21*d ≤ B) (fit : B < v+d)
    (left : l ≤ a+j*v) : r < a+(j+2)*v+11*d := by
  apply Nat.lt_of_not_ge
  intro endpt
  let z := max (a+(j+1)*v) (a+j*v+B)
  have zl : a+(j+1)*v ≤ z := Nat.le_max_left _ _
  have zb : a+j*v+B ≤ z := Nat.le_max_right _ _
  have zr : z+20*d ≤ a+(j+2)*v := by
    unfold z
    rw [Nat.add_mul j 2, Nat.add_mul j 1, Nat.one_mul]
    omega
  have zm : z+20*d ≤ a+(j+1)*v+B := by
    unfold z
    rw [Nat.add_mul j 1, Nat.one_mul]
    omega
  obtain ⟨L,R,m,hL,hR⟩ := h.meet (j+1) z (by omega) (by omega) zl zm
  apply h.inside L R m
  · apply Nat.lt_of_not_ge
    intro u
    exact h.rightBlock L R j m (by omega) (by omega) (by omega) (by omega)
  · apply Nat.lt_of_not_ge
    intro u
    exact h.leftBlock L R (j+2) m (by omega) (by omega) (by omega) (by omega)

theorem FreeSide.bound (h : FreeSide a v B d l r) (j : Nat)
    (hB : 21*d ≤ B) (left : l ≤ a+j*v+11*d) : r < a+j*v+21*d := by
  apply Nat.lt_of_not_ge
  intro endpt
  exact h j (a+j*v+11*d) left (by omega) (by omega) (by omega)

theorem Flank.bound (h : Flank a v d l r) (j : Nat)
    (left : l < a+j*v) : r < a+j*v+11*d := by
  exact Nat.lt_of_not_ge (h j left)

theorem mixed_bound (h : Flank a v d l r ∨ FreeSide a v B d l r) (j : Nat)
    (hB : 21*d ≤ B) (left : l < a+j*v) : r < a+j*v+11*d := by
  rcases h with hl|hf
  · exact hl.bound j left
  · apply Nat.lt_of_not_ge
    intro endpt
    exact hf j (a+j*v) (by omega) (by omega) (by omega) (by omega)

/-- Nine pieces of the rigid window; empty pieces are permitted.
For a prefix one can set the missing pieces to the empty interval. -/
structure NinePieces (q a v B d : Nat) where
  x₁ : Nat
  x₂ : Nat
  x₃ : Nat
  x₄ : Nat
  x₅ : Nat
  x₆ : Nat
  x₇ : Nat
  x₈ : Nat
  markL : Nat → Nat → Prop
  markR : Nat → Nat → Prop
  order : q ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ ≤ x₄ ∧ x₄ ≤ x₅ ∧ x₅ ≤ x₆ ∧
    x₆ ≤ x₇ ∧ x₇ ≤ x₈ ∧ x₈ ≤ q+10*v
  left : Flank a v d q x₁
  outL : FreeSide a v B d x₁ x₂
  armL : Arm a v B d x₂ x₃ markL
  U : FreeSide a v B d x₃ x₄
  P : Flank a v d x₄ x₅ ∨ FreeSide a v B d x₄ x₅
  W : FreeSide a v B d x₅ x₆
  armR : Arm a v B d x₆ x₇ markR
  outR : FreeSide a v B d x₇ x₈
  right : Flank a v d x₈ (q+10*v)

variable {q : Nat}

/-- Improvement of the nine-cut computation: 21 suffices if the
length of one turn v is at least 21d. The equality v=21d is allowed,
since the cut after each free side is strictly before its test endpoint. -/
theorem rigid_run_21 (w : NinePieces q a v B d)
    (ha : q < a) (phase : a ≤ q+v) (hd : 0 < d)
    (fit : B < v+d) (hv : 21*d ≤ v) : B < 21*d := by
  apply Nat.lt_of_not_ge
  intro hB
  have h₁ := w.left.bound 0 (by omega)
  have h₂ := w.outL.bound 0 hB (by omega)
  have h₃ := w.armL.bound 1 hd hv hB fit (by omega)
  have h₄ := w.U.bound 3 hB (by omega)
  have h₅ := mixed_bound w.P 4 hB (by omega)
  have h₆ := w.W.bound 4 hB (by omega)
  have h₇ := w.armR.bound 5 hd hv hB fit (by omega)
  have h₈ := w.outR.bound 7 hB (by omega)
  have h₉ := w.right.bound 8 (by omega)
  omega

/-- The uniform 22-period bound of the 251 variant. -/
theorem rigid_run_22 (w : NinePieces q a v B d)
    (ha : q < a) (phase : a ≤ q+v) (hd : 0 < d)
    (fit : B < v+d) : B < 22*d := by
  by_cases h : 21*d ≤ v
  · have := rigid_run_21 w ha phase hd fit h; omega
  · omega

end Run
end Burnside253.Windows
