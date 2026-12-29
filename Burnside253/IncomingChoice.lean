-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingClock

/-! The simultaneous choice with a test depending on the incoming
period. Shares the chain, cost, tie and minimum definitions. -/
namespace Burnside253.Incoming
open Adaptive Descending

def routeCells (A : Chain) (d : Bool) : ℕ → ℕ → List Cell
  | _, 0 => []
  | i, k+1 => if live A i then atSite A i d :: routeCells A d (next i d) k else []

def walk (A : Chain) (i : ℕ) (d : Bool) := routeCells A d i (room A i d)

structure Valid (A : Chain) (n : ℤ) : Prop extends Descending.Good A n

def allow (A : Chain) (n : ℤ) (x : State) (i : ℕ) (d b : Bool) : Bool :=
  if silent A i d then !b
  else if (entry A i).p < (entry A (next i d)).p then b == x (next i d)
  else request n (walk A (next i d) d) 0 b

def basis (A : Chain) (i : ℕ) (L R : SetB) : Bool :=
  pick (site A i true) L R ((entry A i).tie L R)

/-- One simultaneous update, reading the state only at larger periods. -/
def step (A : Chain) (n : ℤ) (x : State) (i : ℕ) : Bool :=
  if live A i then
    let L := allow A n x i false
    let R := allow A n x i true
    pick (paySite A i true) L R (basis A i L R)
  else false

variable {A : Chain} {n : ℤ} {i j k : ℕ} {d s l b : Bool} {x y : State}

theorem walk_eq (hi : live A i) (d : Bool) :
    walk A i d = atSite A i d :: walk A (next i d) d := by
  have len : room A i d = room A (next i d) d + 1 := by
    unfold live at hi
    cases d <;> simp [room,next] <;> omega
  unfold walk
  rw [len,routeCells]; simp only [hi,↓reduceIte]

theorem Valid.walk_good (h : Valid A n) (i : ℕ) (d : Bool) :
    ∀ t ∈ walk A i d, t.t.Good n := by
  suffices aux : ∀ k i, ∀ t ∈ routeCells A d i k, t.t.Good n from aux _ _
  intro k
  induction k with
  | zero => simp [routeCells]
  | succ k ih =>
    intro a t ht
    rw [routeCells] at ht
    split at ht
    · next ha =>
      rcases List.mem_cons.mp ht with rfl|ht'
      · exact pay_good h.toGood ha _
      · exact ih _ _ ht'
    · contradiction

theorem Valid.nonempty (h : Valid A n) (x : State) (i : ℕ) (d : Bool) :
    ∃ b, allow A n x i d b = true := by
  unfold allow
  by_cases hs : silent A i d
  · exact ⟨false,by simp [hs]⟩
  by_cases he : (entry A i).p < (entry A (next i d)).p
  · exact ⟨x (next i d),by simp [hs,he]⟩
  obtain ⟨z,hz⟩ := admitted (h.walk_good (next i d) d)
  exact ⟨z,by simp [hs,he,hz]⟩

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
middle coordinate. We use the same order of arguments in either walk. -/
def Best (A : Chain) (n : ℤ) (i : ℕ) (l b : Bool) : Prop :=
  Minimum (paySite A i true)
    (fun z => allow A n (solve A n) i false z = true)
    (fun z => allow A n (solve A n) i true z = true)
    l (solve A n i) b

theorem Valid.best (h : Valid A n) (hi : live A i) : ∃ l b, Best A n i l b := by
  let x := solve A n
  let L := allow A n x i false
  let R := allow A n x i true
  have choose : solve A n i = pick (paySite A i true) L R (basis A i L R) := by
    rw [solve_eq A n i]
    unfold step
    simp only [hi,↓reduceIte]
    rfl
  obtain ⟨l,b,hb⟩ := pick_minimum (paySite A i true) (L:=L) (R:=R)
    (h.nonempty _ _ _) (h.nonempty _ _ _) (basis A i L R)
  exact ⟨l,b,show Minimum (paySite A i true) (fun z => L z = true) (fun z => R z = true)
    l (solve A n i) b by rw [choose]; exact hb⟩


def Accepted (A : Chain) (n : ℤ) (i : ℕ) : Prop :=
  ∀ d, request n (walk A i d) 0 (solve A n i) = true

private theorem Valid.first (h : Valid A n) (hi : live A i)
    (ih : ∀ j, live A j → (entry A i).p < (entry A j).p → Accepted A n j)
    (d : Bool) (l b : Bool)
    (ok : allow A n (solve A n) i d b = true)
    (cell : (paySite A i d).F l (solve A n i) b ≤ (paySite A i d).F l (!(solve A n i)) b)
    (other : allow A n (solve A n) i d (!b) = true →
      (paySite A i d).F l (solve A n i) b ≤ (paySite A i d).F l (!(solve A n i)) (!b)) :
    request n (walk A i d) 0 (solve A n i) = true := by
  rw [walk_eq hi d]
  by_cases hs : silent A i d
  · obtain ⟨z,hz⟩ := admitted (h.walk_good (next i d) d)
    rw [pay_quiet h.toGood hi hs _ _ b z,pay_quiet h.toGood hi hs _ _ b z] at cell
    apply winner (c:=atSite A i d) (pay_good h.toGood hi d) (cheap_at h.toGood hi d)
      (h.walk_good _ _) cell hz
    intro _ _
    change _ ≤ (paySite A i d).F _ _ (!z)
    rw [pay_quiet h.toGood hi hs _ _ (!z) z]
    exact cell
  · apply winner (c:=atSite A i d) (pay_good h.toGood hi d) (cheap_at h.toGood hi d)
      (h.walk_good _ _) cell
    · have live' : live A (next i d) := by
        by_contra no; exact hs (Or.inl no)
      by_cases lt : (entry A i).p < (entry A (next i d)).p
      · have eq : b = solve A n (next i d) := by simpa [allow,hs,lt] using ok
        rw [eq]
        exact ih _ live' lt d
      · simpa [allow,hs,lt] using ok
    · intro le pass
      change (entry A (next i d)).p ≤ (entry A i).p at le
      apply other
      simp [allow,hs,le.not_gt,pass]

/-- Every chosen bit passes from either direction at the initial index.
Only previously frozen *larger* neighbours enter the induction hypothesis. -/
theorem Valid.accepted (h : Valid A n) (hi : live A i) : Accepted A n i := by
  refine descending (A:=A) (P:=Accepted A n) ?_ i hi
  intro j hj ih
  obtain ⟨a,b,w⟩ := h.best hj
  unfold Best at w
  have cell := w.low a w.left b w.right (!(solve A n j))
  intro d
  cases d
  · apply h.first hj ih false b a w.left
    · rw [pay_flip A j false,pay_flip A j false]
      exact cell
    intro p
    rw [pay_flip A j false,pay_flip A j false]
    exact w.low _ p b w.right _
  · exact h.first hj ih true a b w.right cell (fun p => w.low a w.left _ p _)

/-- For measuring a length the two bits of a silent neighbour are
interchangeable, even though the construction uses the dummy zero. -/
def Usable (A : Chain) (n : ℤ) (i : ℕ) (d b : Bool) : Prop :=
  silent A i d ∨ allow A n (solve A n) i d b = true

theorem Valid.actual (h : Valid A n) (i : ℕ) (d : Bool) :
    Usable A n i d (solve A n (next i d)) := by
  by_cases hs : silent A i d
  · exact .inl hs
  · have hv : live A (next i d) := by
      by_contra no; exact hs (Or.inl no)
    right
    have accept := h.accepted hv d
    simp [allow,hs,accept]

theorem Valid.pay_replace (h : Valid A n) (hi : live A i) (hd : Usable A n i d b) :
    ∃ b', allow A n (solve A n) i d b' = true ∧
      ∀ a s, (paySite A i d).F a s b' = (paySite A i d).F a s b := by
  rcases hd with quiet|yes
  · exact ⟨false,by simp [allow,quiet],fun a s => pay_quiet h.toGood hi quiet a s _ _⟩
  · exact ⟨b,yes,fun _ _ => rfl⟩

theorem Valid.pay_cheap (h : Valid A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i d a) (hc : Usable A n i d c) (l s : Bool) :
    (paySite A i d).F l s a < (paySite A i d).F l s c + 12*(paySite A i d).p := by
  have ht := pay_good h.toGood hi d
  have pos := ht.pos
  by_cases hs : silent A i d
  · rw [pay_quiet h.toGood hi hs l s a c]; omega
  · by_cases ht' : (entry A i).p < (entry A (next i d)).p
    · have eq : a = c := by
        simp only [Usable,hs,false_or,allow,↓reduceIte,ht',beq_iff_eq] at ha hc
        exact ha.trans hc.symm
      rw [eq]; omega
    · exact ht.small (le_of_not_gt ht') l s a c

/-- The estimate is uniform on the entire admissible rectangle. In
particular the sharp bound remains valid after replacing both queried
bits by their eventual winners. -/
theorem Valid.pay_rectangle (h : Valid A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i false a) (hc : Usable A n i true c) (w : Best A n i l b) :
    let t := paySite A i true
    let z := solve A n i
    t.F a z c < t.F l z b + 24*t.p ∧
    (∀ s, t.F l z b ≤ t.F a s c) ∧
    2*t.F a z c < t.H n + 44*t.p ∧
    t.H n - 44*t.p < 2*t.F a (!z) c := by
  dsimp only
  unfold Best at w
  obtain ⟨a',la,ea⟩ := h.pay_replace hi ha
  obtain ⟨c',rc,ec⟩ := h.pay_replace hi hc
  have lb (s) : (paySite A i true).F l (solve A n i) b ≤ (paySite A i true).F a s c := by
    have w' := w.low a' la c' rc s
    have e : (paySite A i true).F a' s c' = (paySite A i true).F a s c' := by
      rw [pay_flip A i true a',pay_flip A i true a]
      exact ea c' s
    exact w'.trans_eq (e.trans (ec a s))
  have lcost : (paySite A i true).F a (solve A n i) c <
      (paySite A i true).F l (solve A n i) c + 12*(paySite A i true).p :=
    by
      rw [pay_flip A i true a,pay_flip A i true l]
      exact h.pay_cheap hi ha (Or.inr w.left) c _
  have rcost := h.pay_cheap hi hc (Or.inr w.right) l (solve A n i)
  have sum := (pay_good h.toGood hi true).sum a (solve A n i) c
  have := lb (!(solve A n i))
  exact ⟨by omega,lb,by omega,by omega⟩

theorem Valid.replace (h : Valid A n) (hi : live A i) (hd : Usable A n i d b) :
    ∃ b', allow A n (solve A n) i d b' = true ∧
      ∀ a s, (site A i d).F a s b' = (site A i d).F a s b := by
  rcases hd with quiet|yes
  · exact ⟨false,by simp [allow,quiet],fun a s => h.toGood.quiet hi quiet a s _ _⟩
  · exact ⟨b,yes,fun _ _ => rfl⟩

theorem Valid.cheap (h : Valid A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i d a) (hc : Usable A n i d c) (l s : Bool) :
    (site A i d).F l s a < (site A i d).F l s c + 12*(site A i d).p := by
  have ht := h.table i hi d
  have pos := ht.pos
  by_cases hs : silent A i d
  · rw [h.toGood.quiet hi hs l s a c]; omega
  · by_cases ht' : (entry A i).p < (entry A (next i d)).p
    · have eq : a = c := by
        simp only [Usable,hs,false_or,allow,↓reduceIte,ht',beq_iff_eq] at ha hc
        exact ha.trans hc.symm
      rw [eq]; omega
    · exact ht.small (le_of_not_gt ht') l s a c

/-- The estimate is uniform on the entire admissible rectangle. In
particular the sharp bound remains valid after replacing both queried
bits by their eventual winners. -/
theorem Valid.rectangle (h : Valid A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i false a) (hc : Usable A n i true c) (w : Best A n i l b) :
    let t := site A i true
    let z := solve A n i
    t.F a z c < t.F l z b + 24*t.p ∧
    (∀ s, t.F l z b ≤ t.F a s c ∨ t.F l z b < 88*t.p ∧ 87*t.p < t.F a s c) ∧
    2*t.F a z c < t.H n + 44*t.p ∧
    t.H n - 44*t.p < 2*t.F a (!z) c := by
  dsimp only
  have paid := h.pay_rectangle hi ha hc w
  dsimp only at paid
  have lcost : (site A i true).F a (solve A n i) c <
      (site A i true).F l (solve A n i) c + 12*(site A i true).p :=
    h.cheap hi ha (Or.inr w.left) c _
  have rcost := h.cheap hi hc (Or.inr w.right) l (solve A n i)
  have sum := (h.table i hi true).sum a (solve A n i) c
  have ps : (paySite A i true).p = (site A i true).p := rfl
  simp only [Site.H,ps] at paid sum ⊢
  refine ⟨by omega,?_,?_,?_⟩
  · intro s
    have l := pay_band A i true l (solve A n i) b
    have r := pay_band A i true a s c
    have := paid.2.1 s
    dsimp only at l r
    omega
  · have v := pay_band A i true a (solve A n i) c
    dsimp only at v
    omega
  · have v := pay_band A i true a (!(solve A n i)) c
    simp only [Bool.not_not] at v
    omega

theorem Valid.output (h : Valid A n) (hi : live A i) :
    let t := site A i true
    let z := solve A n i
    let a := solve A n (i-1)
    let c := solve A n (i+1)
    2*t.F a z c < t.H n + 44*t.p ∧ t.H n - 44*t.p < 2*t.F a (!z) c := by
  obtain ⟨_,_,w⟩ := h.best hi
  exact (h.rectangle hi (h.actual _ false) (h.actual _ true) w).2.2



theorem Valid.forced53 (h : Valid A n) (hi : live A i) (hn : 210 ≤ n)
    (short : (site A i true).F l s b < 52*(site A i true).p) :
    solve A n i = s ∧ ∀ d j z, request n (walk A i d) j z = (z == s) := by
  have short' : (paySite A i true).F l s b < 52*(paySite A i true).p := by
    rw [pay_unchanged h.toGood hi (by omega)]
    exact short
  have short'' : (paySite A i false).F b s l < 52*(paySite A i false).p := by
    rw [pay_unchanged h.toGood hi (by omega)]
    exact short
  have all (d j z) : request n (walk A i d) j z = (z == s) := by
    rw [walk_eq hi d]
    cases d
    · exact force53 (l:=b) (b:=l) (pay_good h.toGood hi false) (cheap_at h.toGood hi false) hn short'' j z _
    · exact force53 (l:=l) (b:=b) (pay_good h.toGood hi true) (cheap_at h.toGood hi true) hn short' j z _
  have yes := h.accepted hi true
  rw [all] at yes
  exact ⟨beq_iff_eq.mp yes,all⟩

end Burnside253.Incoming
