-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WordCosts

/-!
# Simultaneous descending-period choice in a finite chain

An entry carries a table in letters and a *local* tie rule, which
may inspect the two admissible sets. Query indices are zero based.
The empty list is allowed. Entry numbers run from 1 to length.
-/
namespace Burnside253.Descending
open Adaptive

abbrev SetB := Bool → Bool
abbrev State := ℕ → Bool

structure Entry where
  p : ℕ
  F : Bool → Bool → Bool → ℤ
  tie : SetB → SetB → Bool := fun _ _ => false
  tag : Bool → Bool → Bool → Bool := fun _ _ _ => false

  bonus : Bool := false
abbrev Chain := List Entry

def blank : Entry := ⟨0, fun _ _ _ => 0, fun _ _ => false,fun _ _ _ => false,false⟩

def live (A : Chain) (i : ℕ) := 0 < i ∧ i ≤ A.length

instance (A : Chain) (i : ℕ) : Decidable (live A i) := by unfold live; infer_instance

def entry (A : Chain) (i : ℕ) : Entry :=
  if hi : live A i then A[i-1]'(by unfold live at hi; omega) else blank

def next (i : ℕ) (d : Bool) : ℕ := if d then i+1 else i-1

def site (A : Chain) (i : ℕ) (d : Bool) : Site :=
  ⟨(entry A i).p, (entry A (next i d)).p,
    if d then (entry A i).F else fun l s b => (entry A i).F b s l⟩

def orientedTag (A : Chain) (i : ℕ) (d : Bool) :=
  if d then (entry A i).tag else fun l s b => (entry A i).tag b s l

def trace (A : Chain) (d : Bool) : ℕ → ℕ → List Site
  | _, 0 => []
  | i, k+1 => if live A i then site A i d :: trace A d (next i d) k else []

def room (A : Chain) (i : ℕ) (d : Bool) : ℕ :=
  if d then A.length+1-i else i

def ray (A : Chain) (i : ℕ) (d : Bool) := trace A d i (room A i d)

/-- A silent edge is either absent or has no effect in either table. -/
def flat (t : Site) : Prop := ∀ l s, t.F l s false = t.F l s true

instance (t : Site) : Decidable (flat t) := by unfold flat; infer_instance

def silent (A : Chain) (i : ℕ) (d : Bool) : Prop :=
  ¬live A (next i d) ∨ (flat (site A i d) ∧ flat (site A (next i d) (!d)))

instance (A : Chain) (i : ℕ) (d : Bool) : Decidable (silent A i d) := by
  unfold silent; infer_instance

def allow (A : Chain) (n : ℤ) (x : State) (i : ℕ) (d b : Bool) : Bool :=
  if silent A i d then !b
  else if (entry A i).p < (entry A (next i d)).p then b == x (next i d)
  else ask n (ray A (next i d) d) 0 b

def optimal (t : Site) (L R : SetB) (s : Bool) : Prop :=
  ∃ l b, L l = true ∧ R b = true ∧
    ∀ i, L i = true → ∀ j, R j = true → ∀ y, t.F l s b ≤ t.F i y j

instance (t : Site) (L R : SetB) (s : Bool) : Decidable (optimal t L R s) := by
  unfold optimal; infer_instance

def pick (t : Site) (L R : SetB) (fav : Bool) : Bool :=
  if optimal t L R fav then fav else !fav

/-- One simultaneous update, reading the state only at larger periods. -/
def step (A : Chain) (n : ℤ) (x : State) (i : ℕ) : Bool :=
  if live A i then
    let L := allow A n x i false
    let R := allow A n x i true
    pick (site A i true) L R ((entry A i).tie L R)
  else false

/-- A good chain has the directed 12-period estimate on both sides.
At a physically missing neighbour duplicate the outgoing column. -/
structure Good (A : Chain) (n : ℤ) : Prop where
  table : ∀ i, live A i → ∀ d, (site A i d).Good n
  endpoint : ∀ i, live A i → ∀ d, ¬live A (next i d) → flat (site A i d)

  boost : ∀ i, live A i → (entry A i).bonus = true → n ≤ 195

variable {A : Chain} {n : ℤ} {i j k : ℕ} {d s l b : Bool} {x y : State}

theorem ray_eq (hi : live A i) (d : Bool) :
    ray A i d = site A i d :: ray A (next i d) d := by
  have len : room A i d = room A (next i d) d + 1 := by
    unfold live at hi
    cases d <;> simp [room,next] <;> omega
  unfold ray
  rw [len,trace]; simp only [hi,↓reduceIte]

theorem Good.ray_good (h : Good A n) (i : ℕ) (d : Bool) :
    ∀ t ∈ ray A i d, t.Good n := by
  suffices aux : ∀ k i, ∀ t ∈ trace A d i k, t.Good n from aux _ _
  intro k
  induction k with
  | zero => simp [trace]
  | succ k ih =>
    intro a t ht
    rw [trace] at ht
    split at ht
    · next ha =>
      rcases List.mem_cons.mp ht with rfl|ht'
      · exact h.table _ ha _
      · exact ih _ _ ht'
    · contradiction

theorem Good.nonempty (h : Good A n) (x : State) (i : ℕ) (d : Bool) :
    ∃ b, allow A n x i d b = true := by
  unfold allow
  by_cases hs : silent A i d
  · exact ⟨false,by simp [hs]⟩
  by_cases he : (entry A i).p < (entry A (next i d)).p
  · exact ⟨x (next i d),by simp [hs,he]⟩
  obtain ⟨z,hz⟩ := admitted (h.ray_good (next i d) d)
  exact ⟨z,by simp [hs,he,hz]⟩

theorem pick_minimum (t : Site) {L R : SetB}
    (hl : ∃ i, L i = true) (hr : ∃ i, R i = true) (fav : Bool) :
    ∃ i j, Minimum t (fun b => L b = true) (fun b => R b = true) i (pick t L R fav) j := by
  unfold pick
  split
  · next h =>
    obtain ⟨i,j,li,rj,low⟩ := h
    exact ⟨i,j,li,rj,low⟩
  · next no =>
    obtain ⟨i,z,j,m⟩ := minimum_exists t hl hr
    have ne : z ≠ fav := by
      intro e
      subst z
      exact no ⟨i,j,m.left,m.right,m.low⟩
    have zz : z = !fav := by cases z <;> cases fav <;> simp_all
    exact ⟨i,j,zz ▸ m⟩


def largest : Chain → ℕ
  | [] => 0
  | a::as => max a.p (largest as)

theorem le_largest (A : Chain) (i : ℕ) : (entry A i).p ≤ largest A := by
  have bound : ∀ a ∈ A, Entry.p a ≤ largest A := by
    induction A with
    | nil => simp
    | cons a as ih =>
      intro b hb
      rw [largest]
      rcases List.mem_cons.mp hb with rfl|h
      · exact le_max_left _ _
      · exact le_trans (ih b h) (le_max_right _ _)
  unfold entry
  split
  · apply bound; exact List.getElem_mem _
  · exact Nat.zero_le _

/-- The actual induction order for equal-period batches. -/
theorem descending {P : ℕ → Prop}
    (f : ∀ i, live A i → (∀ j, live A j → (entry A i).p < (entry A j).p → P j) → P i)
    (i : ℕ) (hi : live A i) : P i := by
  suffices aux : ∀ k i, live A i → largest A < (entry A i).p+k → P i from
    aux (largest A+1) i hi (by omega)
  intro k
  induction k with
  | zero =>
    intro j _ h
    have := le_largest A j
    omega
  | succ k ih =>
    intro j hj h
    apply f j hj
    intro u hu larger
    exact ih u hu (by omega)

/-- Step only depends on bits already fixed at strictly greater periods.
Equal-period neighbours are queried rather than read from the state. -/
theorem step_congr (n : ℤ)
    (eq : ∀ j, live A j → (entry A i).p < (entry A j).p → x j = y j) :
    step A n x i = step A n y i := by
  have same (d : Bool) : allow A n x i d = allow A n y i d := by
    funext b
    unfold allow
    split
    · rfl
    · next h =>
      split
      · next lt =>
        have hv : live A (next i d) := by
          by_contra no; exact h (Or.inl no)
        rw [eq _ hv lt]
      · rfl
  unfold step
  rw [same,same]

def round (A : Chain) (n : ℤ) : ℕ → State
  | 0 => fun _ => false
  | k+1 => step A n (round A n k)

/-- Executable descending sweep. After k rounds all p > maxPeriod-k
are final. The +1 handles arbitrary input with period zero. -/
def solve (A : Chain) (n : ℤ) : State := round A n (largest A+1)

theorem stable (A : Chain) (n : ℤ) (k i : ℕ)
    (enough : largest A < (entry A i).p+k) :
    step A n (round A n k) i = round A n k i := by
  induction k generalizing i with
  | zero => have := le_largest A i; omega
  | succ k ih =>
    rw [round]
    apply step_congr
    intro j _ higher
    apply ih
    omega

theorem solve_eq (A : Chain) (n : ℤ) (i : ℕ) :
    solve A n i = step A n (solve A n) i :=
  (stable A n (largest A+1) i (by omega)).symm

theorem unique (eq : ∀ i, x i = step A n x i) : x = solve A n := by
  funext i
  by_cases hi : live A i
  · refine descending (A:=A) (P:=fun j => x j = solve A n j) ?_ i hi
    intro j _ ih
    exact (eq j).trans ((step_congr n ih).trans (solve_eq A n j).symm)
  · rw [eq i,solve_eq A n i]
    simp [step,hi]

theorem outside (h : ¬live A i) (n : ℤ) : solve A n i = false := by
  rw [solve_eq]
  simp [step,h]

/-- The witness in the admissible rectangle, with the winner as its
middle coordinate. We use the same order of arguments in either ray. -/
def Best (A : Chain) (n : ℤ) (i : ℕ) (l b : Bool) : Prop :=
  Minimum (site A i true)
    (fun z => allow A n (solve A n) i false z = true)
    (fun z => allow A n (solve A n) i true z = true)
    l (solve A n i) b

theorem Good.best (h : Good A n) (hi : live A i) : ∃ l b, Best A n i l b := by
  let x := solve A n
  let L := allow A n x i false
  let R := allow A n x i true
  have choose : solve A n i = pick (site A i true) L R ((entry A i).tie L R) := by
    rw [solve_eq A n i]
    unfold step
    simp only [hi,↓reduceIte]
    rfl
  obtain ⟨l,b,hb⟩ := pick_minimum (site A i true) (L:=L) (R:=R)
    (h.nonempty _ _ _) (h.nonempty _ _ _) ((entry A i).tie L R)
  exact ⟨l,b,show Minimum (site A i true) (fun z => L z = true) (fun z => R z = true)
    l (solve A n i) b by rw [choose]; exact hb⟩


def Accepted (A : Chain) (n : ℤ) (i : ℕ) : Prop :=
  ∀ d, ask n (ray A i d) 0 (solve A n i) = true

theorem Good.quiet (h : Good A n) (hi : live A i) (hs : silent A i d) (a s b c : Bool) :
    (site A i d).F a s b = (site A i d).F a s c := by
  have f : flat (site A i d) := hs.elim (h.endpoint _ hi d) And.left
  cases b <;> cases c
  · rfl
  · exact f a s
  · exact (f a s).symm
  · rfl

private theorem Good.first (h : Good A n) (hi : live A i)
    (ih : ∀ j, live A j → (entry A i).p < (entry A j).p → Accepted A n j)
    (d : Bool) (l b : Bool)
    (ok : allow A n (solve A n) i d b = true)
    (cell : (site A i d).F l (solve A n i) b ≤ (site A i d).F l (!(solve A n i)) b) :
    ask n (ray A i d) 0 (solve A n i) = true := by
  rw [ray_eq hi d]
  by_cases hs : silent A i d
  · obtain ⟨z,hz⟩ := admitted (h.ray_good (next i d) d)
    rw [h.quiet hi hs _ _ b z,h.quiet hi hs _ _ b z] at cell
    exact winner (h.table _ hi d) cell hz
  · apply winner (h.table _ hi d) cell
    have live' : live A (next i d) := by
      by_contra no; exact hs (Or.inl no)
    by_cases lt : (entry A i).p < (entry A (next i d)).p
    · have eq : b = solve A n (next i d) := by simpa [allow,hs,lt] using ok
      rw [eq]
      exact ih _ live' lt d
    · simpa [allow,hs,lt] using ok

/-- Every chosen bit passes from either direction at the initial index.
Only previously frozen *larger* neighbours enter the induction hypothesis. -/
theorem Good.accepted (h : Good A n) (hi : live A i) : Accepted A n i := by
  refine descending (A:=A) (P:=Accepted A n) ?_ i hi
  intro j hj ih
  obtain ⟨a,b,w⟩ := h.best hj
  unfold Best at w
  have cell := w.low a w.left b w.right (!(solve A n j))
  intro d
  cases d
  · exact h.first hj ih false b a w.left cell
  · exact h.first hj ih true a b w.right cell

/-- For measuring a length the two bits of a silent neighbour are
interchangeable, even though the construction uses the dummy zero. -/
def Usable (A : Chain) (n : ℤ) (i : ℕ) (d b : Bool) : Prop :=
  silent A i d ∨ allow A n (solve A n) i d b = true

theorem Good.actual (h : Good A n) (i : ℕ) (d : Bool) :
    Usable A n i d (solve A n (next i d)) := by
  by_cases hs : silent A i d
  · exact .inl hs
  · have hv : live A (next i d) := by
      by_contra no; exact hs (Or.inl no)
    right
    have accept := h.accepted hv d
    simp [allow,hs,accept]

theorem Good.replace (h : Good A n) (hi : live A i) (hd : Usable A n i d b) :
    ∃ b', allow A n (solve A n) i d b' = true ∧
      ∀ a s, (site A i d).F a s b' = (site A i d).F a s b := by
  rcases hd with quiet|yes
  · exact ⟨false,by simp [allow,quiet],fun a s => h.quiet hi quiet a s _ _⟩
  · exact ⟨b,yes,fun _ _ => rfl⟩

theorem Good.cheap (h : Good A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i d a) (hc : Usable A n i d c) (l s : Bool) :
    (site A i d).F l s a < (site A i d).F l s c + 12*(site A i d).p := by
  have ht := h.table i hi d
  have pos := ht.pos
  by_cases hs : silent A i d
  · rw [h.quiet hi hs l s a c]; omega
  · by_cases ht' : (entry A i).p < (entry A (next i d)).p
    · have eq : a = c := by
        simp only [Usable,hs,false_or,allow,↓reduceIte,ht',beq_iff_eq] at ha hc
        exact ha.trans hc.symm
      rw [eq]; omega
    · exact ht.small (le_of_not_gt ht') l s a c

/-- The estimate is uniform on the entire admissible rectangle. In
particular the sharp bound remains valid after replacing both queried
bits by their eventual winners. -/
theorem Good.rectangle (h : Good A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i false a) (hc : Usable A n i true c) (w : Best A n i l b) :
    let t := site A i true
    let z := solve A n i
    t.F a z c < t.F l z b + 24*t.p ∧
    (∀ s, t.F l z b ≤ t.F a s c) ∧
    2*t.F a z c < t.H n + 44*t.p ∧
    t.H n - 44*t.p < 2*t.F a (!z) c := by
  dsimp only
  unfold Best at w
  obtain ⟨a',la,ea⟩ := h.replace hi ha
  obtain ⟨c',rc,ec⟩ := h.replace hi hc
  have lb (s) : (site A i true).F l (solve A n i) b ≤ (site A i true).F a s c := by
    have w' := w.low a' la c' rc s
    have e : (site A i true).F a' s c' = (site A i true).F a s c' := ea c' s
    exact w'.trans_eq (e.trans (ec a s))
  have lcost : (site A i true).F a (solve A n i) c <
      (site A i true).F l (solve A n i) c + 12*(site A i true).p :=
    h.cheap hi ha (Or.inr w.left) c _
  have rcost := h.cheap hi hc (Or.inr w.right) l (solve A n i)
  have sum := (h.table i hi true).sum a (solve A n i) c
  have := lb (!(solve A n i))
  exact ⟨by omega,lb,by omega,by omega⟩

theorem Good.output (h : Good A n) (hi : live A i) :
    let t := site A i true
    let z := solve A n i
    let a := solve A n (i-1)
    let c := solve A n (i+1)
    2*t.F a z c < t.H n + 44*t.p ∧ t.H n - 44*t.p < 2*t.F a (!z) c := by
  obtain ⟨_,_,w⟩ := h.best hi
  exact (h.rectangle hi (h.actual _ false) (h.actual _ true) w).2.2


/-- Bounds on the minimum, winner in all cells, and loser in all cells.
The doubled lengths use n*p for twice the half-exponent. -/
theorem Good.uniform (h : Good A n) (hi : live A i) (w : Best A n i l b)
    (a c : Bool) :
    let t := site A i true
    let z := solve A n i
    2*t.F l z b < t.H n + 20*t.p ∧
    2*t.F a z c < t.H n + 104*t.p ∧ t.H n - 104*t.p < 2*t.F a (!z) c := by
  dsimp only
  unfold Best at w
  have win := w.low l w.left b w.right (!(solve A n i))
  have ht := h.table i hi true
  have sum := ht.sum l (solve A n i) b
  have l₁ := ht.row a l (solve A n i) c
  have r₁ := ht.col l (solve A n i) c b
  have l₂ := ht.row l a (!(solve A n i)) c
  have r₂ := ht.col l (!(solve A n i)) b c
  omega

/-- Changing just one neighbour in the final configuration costs <21p. -/
theorem Good.single (h : Good A n) (hi : live A i) (a c : Bool)
    (same : a = solve A n (i-1) ∨ c = solve A n (i+1)) :
    let t := site A i true
    let z := solve A n i
    2*t.F a z c < t.H n + 86*t.p ∧ t.H n - 86*t.p < 2*t.F a (!z) c := by
  have hb := h.output hi
  dsimp only at *
  have ht := h.table _ hi true
  rcases same with rfl|rfl
  · have := ht.col (solve A n (i-1)) (solve A n i) c (solve A n (i+1))
    have := ht.col (solve A n (i-1)) (!(solve A n i)) (solve A n (i+1)) c
    omega
  · have := ht.row a (solve A n (i-1)) (solve A n i) (solve A n (i+1))
    have := ht.row (solve A n (i-1)) a (!(solve A n i)) (solve A n (i+1))
    omega

/-- Any bit which is shorter than or equal to H−22 in just one cell
is admitted at the first query, in either orientation. -/
theorem initial {t : Site} (ht : t.Good n) (tail : List Site)
    (small : 2*t.F l s b ≤ t.H n - 44*t.p) : ask n (t::tail) 0 s = true := by
  have yes (z : Bool) : t.pass n false s z = true := by
    apply (Site.pass_iff _).mpr
    refine ⟨l,?_⟩
    have := ht.col l s z b
    have := (ht.sum l s z).1
    simp only [Site.R,Site.level, Bool.false_eq_true, ↓reduceIte]
    omega
  rw [ask,BurnsideOdd.tm_zero]
  simp only [yes,↓reduceIte]

/-- A selected profile is the unique possible answer at every head if
all its own readings have length ≤ (H−22)p. No consistency of tie
rules across different chains is needed for this local conclusion. -/
theorem Good.agree (h : Good A n) (x : State)
    (small : ∀ i, live A i →
      let t := site A i true
      2*t.F (x (i-1)) (x i) (x (i+1)) ≤ t.H n - 44*t.p) :
    ∀ i, live A i → solve A n i = x i := by
  have yes (j : ℕ) (hj : live A j) (d : Bool) :
      ask n (ray A j d) 0 (x j) = true := by
    rw [ray_eq hj d]
    cases d
    · exact initial (l:=x (j+1)) (b:=x (j-1)) (h.table j hj false) _ (small j hj)
    · exact initial (l:=x (j-1)) (b:=x (j+1)) (h.table j hj true) _ (small j hj)
  apply descending (A:=A) (P:=fun i => solve A n i = x i)
  intro j hj ih
  have usable (d : Bool) : Usable A n j d (x (next j d)) := by
    by_cases hs : silent A j d
    · exact Or.inl hs
    · right
      have hv : live A (next j d) := by
        by_contra no; exact hs (Or.inl no)
      by_cases bigger : (entry A j).p < (entry A (next j d)).p
      · simp [allow,hs,bigger,ih _ hv bigger]
      · simpa [allow,hs,bigger] using yes _ hv d
  obtain ⟨l,b,w⟩ := h.best hj
  have lower := (h.rectangle hj (usable false) (usable true) w).2.2.2
  have bound := small j hj
  by_contra ne
  have eq : (!solve A n j) = x j := by
    cases e : solve A n j <;> cases e' : x j <;> simp [e,e'] at ne ⊢
  rw [eq] at lower
  exact not_lt_of_ge bound lower

theorem Good.zero (h : Good A n)
    (small : ∀ i, live A i →
      let t := site A i true
      2*t.F false false false ≤ t.H n - 44*t.p) :
    ∀ i, solve A n i = false := by
  intro j
  by_cases hj : live A j
  · exact h.agree (fun _ => false) small j hj
  · exact outside hj n


/-- Uniformly small bits are accepted, and their opposites rejected,
at *every* query index. The non-strict upper bound is intentional. -/
theorem force_response {t : Site} (ht : t.Good n)
    (short : ∀ a c, 2*t.F a s c ≤ t.H n - 44*t.p)
    (j : ℕ) (z : Bool) (tail : List Site) :
    ask n (t::tail) j z = (z == s) := by
  have low (a c : Bool) : t.R n a s c < t.H n - 24*t.p := by
    have := short a c
    have := (ht.sum a s c).1
    unfold Site.R; omega
  have ok (v c : Bool) : t.pass n v z c = (z == s) := by
    by_cases e : z = s
    · subst z
      rw [beq_self_eq_true]
      apply (Site.pass_iff _).mpr
      refine ⟨false,?_⟩
      have := low false c
      unfold Site.level; split <;> omega
    · have eq : z = !s := by cases z <;> cases s <;> simp_all
      have no : (z == s) = false := by simp [e]
      rw [no,eq]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨a,ha⟩ := (Site.pass_iff _).mp yes
      have := low a c
      have := Site.complement t n a s c
      unfold Site.level at ha; split at ha <;> omega
  rw [ask,ok,ok]; simp

theorem Good.forced (h : Good A n) (hi : live A i)
    (short : ∀ a c, 2*(site A i true).F a s c ≤
      (site A i true).H n - 44*(site A i true).p) :
    solve A n i = s ∧
    ∀ d j z, ask n (ray A i d) j z = (z == s) := by
  have all (d j z) : ask n (ray A i d) j z = (z == s) := by
    rw [ray_eq hi d]
    apply force_response (h.table i hi d)
    intro a c
    cases d
    · exact short c a
    · exact short a c
  have yes := h.accepted hi true
  rw [all] at yes
  exact ⟨beq_iff_eq.mp yes,all⟩

/-- The 52/95 threshold in the 235 note, valid already at n = 234
at this isolated step. A single cell below 52 implies all cells <95. -/
theorem Good.forced95 (h : Good A n) (hi : live A i) (hn : 234 ≤ n)
    (short : ∀ a c, (site A i true).F a s c < 95*(site A i true).p) :
    solve A n i = s ∧ ∀ d j z, ask n (ray A i d) j z = (z == s) := by
  apply h.forced hi
  intro a c
  have h0 := short a c
  have le := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (site A i true).p)
  unfold Site.H
  omega

/-- Save 9 units on each side whose neighbour is not larger. -/
def cost (t : Site) : ℤ := if t.q ≤ t.p then 12 else 21

theorem variation {t : Site} (ht : t.Good n) (l s a b : Bool) :
    t.F l s a < t.F l s b + cost t * t.p := by
  unfold cost
  split
  · next le => exact ht.small le l s a b
  · exact ht.col l s a b

theorem Good.forced_cell (h : Good A n) (hi : live A i)
    (cut : 2*(site A i true).F l s b ≤
      (n - 44 - 2*cost (site A i false) - 2*cost (site A i true)) * (site A i true).p) :
    solve A n i = s ∧ ∀ d j z, ask n (ray A i d) j z = (z == s) := by
  apply h.forced hi
  intro a c
  have left : (site A i true).F a s c < (site A i true).F l s c +
      cost (site A i false)*(site A i true).p :=
    variation (h.table i hi false) c s a l
  have right := variation (h.table i hi true) l s c b
  simp only [sub_mul,mul_assoc] at cut
  unfold Site.H
  omega

/-- Discharge Good from word-level switches. The two cost statements
for a short-period neighbour come from Geometry.cheap_end. -/
theorem of_edits {α : Type} {S : Geometry.Family α}
    (hp : ∀ i, live A i → 0 < (entry A i).p)
    (sum : ∀ i, live A i → ∀ l s b,
      let t := site A i true
      t.H n - 20*t.p < t.F l s b + t.F l (!s) b ∧
      t.F l s b + t.F l (!s) b < t.H n + 20*t.p)
    (edit : ∀ i, live A i → ∀ d l s b b',
      let t := site A i d
      Geometry.Edit S t.p t.q (t.F l s b) (t.F l s b'))
    (ends : ∀ i, live A i → ∀ d, ¬live A (next i d) → flat (site A i d))
    (boost : ∀ i, live A i → (entry A i).bonus = true → n ≤ 195) :
    Good A n := by
  refine ⟨?_,ends,boost⟩
  intro j hj d
  cases d
  · apply Geometry.of_edits (S:=S) (pLeft:=(site A j true).q) (hp _ hj)
    · exact fun l s b => sum j hj b s l
    · exact fun l l' s b => edit j hj true b s l l'
    · exact edit j hj false
  · apply Geometry.of_edits (S:=S) (pLeft:=(site A j false).q) (hp _ hj)
    · exact sum j hj
    · exact fun l l' s b => edit j hj false b s l l'
    · exact edit j hj true

end Burnside253.Descending
