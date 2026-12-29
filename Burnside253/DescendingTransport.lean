-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Descending

/-! Covariance under a change of local bit names and under reversal of
the chain, given the corresponding transported priority on tied sites. -/
namespace Burnside253.Descending
open Adaptive

def swap (x b : Bool) : Bool := if x then !b else b

@[simp] theorem swap_swap (x b : Bool) : swap x (swap x b) = b := by
  cases x <;> cases b <;> decide

@[simp] theorem swap_not (x b : Bool) : swap x (!b) = !swap x b := by
  cases x <;> cases b <;> decide

@[simp] theorem swap_none (b : Bool) : swap false b = b := rfl

structure Mirror (A B : Chain) (f : ℕ → ℕ) (x : State) (m : Bool) : Prop where
  places : ∀ i, live B i ↔ live A (f i)
  order : ∀ i, live B i → ∀ d, f (next i d) = next (f i) (swap m d)
  periods : ∀ i, (entry B i).p = (entry A (f i)).p
  words : ∀ i, live B i → ∀ d l s b,
    (site B i d).F l s b = (site A (f i) (swap m d)).F
      (swap (x (next i (!d))) l) (swap (x i) s) (swap (x (next i d)) b)

  tags : ∀ i, live B i → ∀ d l s b,
    orientedTag B i d l s b = orientedTag A (f i) (swap m d)
      (swap (x (next i (!d))) l) (swap (x i) s) (swap (x (next i d)) b)

  boost : ∀ i, live B i → (entry B i).bonus = (entry A (f i)).bonus

variable {A B : Chain} {f : ℕ → ℕ} {x : State} {m d s : Bool} {i : ℕ} {n : ℤ}

namespace Mirror
variable (h : Mirror A B f x m)
include h

theorem clock (hi : live B i) (d : Bool) :
    (site B i d).tick = (site A (f i) (swap m d)).tick := by
  have eq : (site B i d).q = (site A (f i) (swap m d)).q := by
    change (entry B (next i d)).p = (entry A (next (f i) (swap m d))).p
    rw [h.periods,h.order i hi]
  have ep : (site B i d).p = (site A (f i) (swap m d)).p := h.periods i
  unfold Site.tick
  rw [eq,ep]

theorem pass (hi : live B i) (d : Bool) (n : ℤ) (v s b : Bool) :
    (site B i d).pass n v s b =
    (site A (f i) (swap m d)).pass n v (swap (x i) s) (swap (x (next i d)) b) := by
  have ep : (site B i d).p = (site A (f i) (swap m d)).p := h.periods i
  apply Bool.eq_iff_iff.mpr
  rw [Site.pass_iff,Site.pass_iff]
  simp only [Site.R,Site.H,Site.level,ep,h.words _ hi,swap_not]
  constructor
  · rintro ⟨a,le⟩
    exact ⟨_,le⟩
  · rintro ⟨a,le⟩
    exact ⟨swap (x (next i (!d))) a,by simpa only [swap_swap]⟩

theorem flat_iff (hi : live B i) (d : Bool) :
    flat (site B i d) ↔ flat (site A (f i) (swap m d)) := by
  have equiv (t : Site) : flat t ↔ ∀ a z u v, t.F a z u = t.F a z v := by
    constructor
    · intro h' a z u v
      cases u <;> cases v
      · rfl
      · exact h' a z
      · exact (h' a z).symm
      · rfl
    · exact fun h' a z => h' a z false true
  rw [equiv,equiv]
  simp only [h.words _ hi]
  constructor
  · intro eq a z u v
    simpa only [swap_swap] using eq (swap (x (next i (!d))) a) (swap (x i) z)
      (swap (x (next i d)) u) (swap (x (next i d)) v)
  · exact fun eq _ _ _ _ => eq _ _ _ _

theorem silent_iff (hi : live B i) (d : Bool) :
    silent B i d ↔ silent A (f i) (swap m d) := by
  unfold silent
  by_cases hj : live B (next i d)
  · rw [h.places,h.flat_iff hi,h.flat_iff hj,h.order i hi,swap_not]
  · have absent := mt (h.places _).mpr hj
    rw [h.order i hi] at absent
    simp [hj,absent]

omit h in
private theorem empty {A : Chain} {i : ℕ} (hn : ¬live A i) (d : Bool) :
    ray A i d = [] := by
  unfold ray
  cases room A i d <;> simp [trace,hn]

theorem query (i : ℕ) (d : Bool) (n : ℤ) (j : ℕ) (s : Bool) :
    ask n (ray B i d) j s =
      ask n (ray A (f i) (swap m d)) j (swap (x i) s) := by
  suffices aux : ∀ k i j s, room B i d < k →
      ask n (ray B i d) j s =
        ask n (ray A (f i) (swap m d)) j (swap (x i) s) from
    aux (room B i d+1) i j s (by omega)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro a j z len
    by_cases ha : live B a
    · have hb := (h.places a).mp ha
      have smaller : room B (next a d) d < k := by
        unfold live at ha
        cases d <;> simp [room,next] at len ⊢ <;> omega
      rw [ray_eq ha d,ray_eq hb,ask,ask,h.pass ha,h.pass ha,
        h.clock ha,ih _ _ _ smaller,h.order a ha]
      cases e : x (next a d) <;>
        cases u : (site A (f a) (swap m d)).pass n (BurnsideOdd.tm j) (swap (x a) z) false <;>
        cases v : (site A (f a) (swap m d)).pass n (BurnsideOdd.tm j) (swap (x a) z) true <;>
        simp [swap,u,v] at *
    · rw [empty ha,empty (mt (h.places a).mpr ha)]
      rfl


/-- Silent edges always use the dummy bit 0 in the minimization. -/
def mask (B : Chain) (x : State) (i : ℕ) (d : Bool) :=
  if silent B i d then false else x (next i d)

theorem costs (hi : live B i) (g : Good B n) (d l z b : Bool) :
    (site B i d).F l z b = (site A (f i) (swap m d)).F
      (swap (mask B x i (!d)) l) (swap (x i) z) (swap (mask B x i d) b) := by
  have adjust (d b : Bool) (l : Bool) :
      (site B i d).F l z b =
        (site B i d).F l z (swap (x (next i d)) (swap (mask B x i d) b)) := by
    by_cases hs : silent B i d
    · exact g.quiet hi hs _ _ _ _
    · simp [mask,hs]
  have transpose (d l z b) : (site B i d).F l z b = (site B i (!d)).F b z l := by
    cases d <;> rfl
  rw [adjust d b l,transpose d,adjust (!d) l,← transpose d,
    h.words i hi,swap_swap,swap_swap]

theorem allowed (hi : live B i)
    (ih : ∀ j, live B j → (entry B i).p < (entry B j).p →
      solve B n j = swap (x j) (solve A n (f j))) (d b : Bool) :
    allow B n (solve B n) i d b =
      allow A n (solve A n) (f i) (swap m d) (swap (mask B x i d) b) := by
  by_cases hs : silent B i d
  · simp [mask,allow,hs,(h.silent_iff hi d).mp hs]
  have nots := mt (h.silent_iff hi d).mpr hs
  have hv : live B (next i d) := by by_contra no; exact hs (Or.inl no)
  simp only [mask,allow,hs,nots,↓reduceIte]
  rw [← h.order _ hi,h.periods,h.periods]
  split
  · next gt =>
    rw [ih _ hv (by rw [h.periods,h.periods]; exact gt)]
    cases x (next i d) <;> cases b <;> cases solve A n (f (next i d)) <;> decide
  · exact h.query _ _ _ _ _

end Mirror

def achieves (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :=
  optimal (site A i d) (allow A n (solve A n) i (!d)) (allow A n (solve A n) i d) s

instance (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    Decidable (achieves A n i d s) := by unfold achieves; infer_instance

theorem transpose (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    achieves A n i d s ↔ achieves A n i true s := by
  cases d
  · constructor
    · rintro ⟨l,b,hl,hb,lo⟩
      exact ⟨b,l,hb,hl,fun u hu v hv y => lo v hv u hu y⟩
    · rintro ⟨l,b,hl,hb,lo⟩
      exact ⟨b,l,hb,hl,fun u hu v hv y => lo v hv u hu y⟩
  · rfl

def fav (A : Chain) (n : ℤ) (i : ℕ) :=
  (entry A i).tie (allow A n (solve A n) i false) (allow A n (solve A n) i true)

theorem selected (hi : live A i) (n : ℤ) :
    solve A n i = if achieves A n i true (fav A n i) then fav A n i else !(fav A n i) := by
  calc
    _ = step A n (solve A n) i := solve_eq A n i
    _ = _ := by unfold step; simp only [hi,↓reduceIte]; rfl

theorem Mirror.lower (h : Mirror A B f x m) (hi : live B i) (g : Good B n)
    (ih : ∀ j, live B j → (entry B i).p < (entry B j).p →
      solve B n j = swap (x j) (solve A n (f j))) (s : Bool) :
    achieves B n i true s ↔ achieves A n (f i) true (swap (x i) s) := by
  rw [← transpose A n (f i) (swap m true)]
  unfold achieves optimal
  simp only [h.allowed hi ih,h.costs hi g,← swap_not]
  constructor
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨_,_,hl,hb,?_⟩
    intro a ha c hc y
    have p := low (swap (mask B x i (!true)) a) (by simpa only [swap_swap] using ha)
      (swap (mask B x i true) c) (by simpa only [swap_swap] using hc) (swap (x i) y)
    simpa only [swap_swap] using p
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨swap (mask B x i (!true)) l,swap (mask B x i true) b,
      by simpa only [swap_swap] using hl,by simpa only [swap_swap] using hb,?_⟩
    intro a ha c hc y
    simp only [swap_swap]
    exact low _ ha _ hc _


theorem Good.optimal_bit (g : Good A n) (hi : live A i) :
    achieves A n i true (solve A n i) := by
  obtain ⟨l,b,h⟩ := g.best hi
  unfold Best at h
  exact ⟨l,b,h.left,h.right,h.low⟩

/-- Word geometry only has to transport tie priorities in heads whose
two minima agree. Strict comparisons transport without this input. -/
theorem Mirror.transport (h : Mirror A B f x m) (ga : Good A n) (gb : Good B n)
    (tie : ∀ i, live B i →
      (∀ j, live B j → (entry B i).p < (entry B j).p →
        solve B n j = swap (x j) (solve A n (f j))) →
      (∀ z, achieves B n i true z) →
      fav B n i = swap (x i) (fav A n (f i))) :
    ∀ i, live B i → solve B n i = swap (x i) (solve A n (f i)) := by
  apply descending (A:=B) (P:=fun i => solve B n i = swap (x i) (solve A n (f i)))
  intro i hi ih
  have ha := (h.places i).mp hi
  have trans := h.lower hi gb ih
  have yes := gb.optimal_bit hi
  have alt : achieves B n i true (swap (x i) (solve A n (f i))) := by
    rw [trans,swap_swap]
    exact ga.optimal_bit ha
  by_contra no
  have both : ∀ z, achieves B n i true z := by
    intro z
    have cases2 : z = solve B n i ∨ z = swap (x i) (solve A n (f i)) := by
      revert no
      generalize solve B n i = a
      generalize swap (x i) (solve A n (f i)) = b
      cases a <;> cases b <;> cases z <;> decide
    exact cases2.elim (fun e => e.symm ▸ yes) (fun e => e.symm ▸ alt)
  have t := tie i hi ih both
  have ao : achieves A n (f i) true (fav A n (f i)) := by
    have := (trans (fav B n i)).mp (both _)
    rwa [t,swap_swap] at this
  apply no
  rw [selected hi,selected ha]
  simp only [both,ao,↓reduceIte,t]

/-- A criterion formulated solely on local tables and arbitrary
nonempty rectangles with equal optima. No solved state occurs here. -/
def Tie (A B : Chain) (f : ℕ → ℕ) (x : State) (m : Bool) : Prop :=
  ∀ i, live B i → ∀ L R : SetB, (∀ z, optimal (site B i true) L R z) →
    let u := fun b => L (swap (Mirror.mask B x i false) b)
    let v := fun b => R (swap (Mirror.mask B x i true) b)
    (entry B i).tie L R = swap (x i)
      (if m then (entry A (f i)).tie v u else (entry A (f i)).tie u v)

/-- Fully local conjugacy criterion for the finite selector. -/
theorem Mirror.local_transport (h : Mirror A B f x m) (ga : Good A n) (gb : Good B n)
    (tie : Tie A B f x m) :
    ∀ i, live B i → solve B n i = swap (x i) (solve A n (f i)) := by
  apply h.transport ga gb
  intro i hi ih both
  have changeSet (d : Bool) :
      (fun b => allow B n (solve B n) i d (swap (Mirror.mask B x i d) b)) =
      allow A n (solve A n) (f i) (swap m d) := by
    funext b
    rw [h.allowed hi ih,swap_swap]
  have ht := tie i hi (allow B n (solve B n) i false)
    (allow B n (solve B n) i true) both
  dsimp only at ht
  rw [changeSet,changeSet] at ht
  unfold fav
  cases m <;> exact ht

/-- Reverse the table and transport a priority rule by interchanging
its two argument sets; the label's own bit is unchanged. -/
def reflectEntry (e : Entry) : Entry where
  p := e.p
  F l s b := e.F b s l
  tie L R := e.tie R L
  tag l s b := e.tag b s l
  bonus := e.bonus

def reflect (A : Chain) : Chain := A.reverse.map reflectEntry
def revIndex (A : Chain) (i : ℕ) := A.length+1-i

@[simp] theorem reflect_length (A : Chain) : (reflect A).length = A.length := by
  simp [reflect]

theorem reflect_live (A : Chain) (i : ℕ) : live (reflect A) i ↔ live A (revIndex A i) := by
  simp only [live,revIndex,reflect_length]
  omega

theorem reflect_entry (A : Chain) (i : ℕ) :
    entry (reflect A) i = reflectEntry (entry A (revIndex A i)) := by
  by_cases hi : live (reflect A) i
  · have ha := (reflect_live A i).mp hi
    unfold entry
    simp only [hi,ha,↓reduceDIte]
    unfold reflect
    rw [List.getElem_map,List.getElem_reverse]
    have h : A.length-1-(i-1) = revIndex A i-1 := by
      unfold revIndex; unfold live at hi; rw [reflect_length] at hi; omega
    simp only [h]
  · have hn := mt (reflect_live A i).mpr hi
    unfold entry
    simp only [hi,hn,↓reduceDIte]
    rfl

theorem reflect_mirror (A : Chain) : Mirror A (reflect A) (revIndex A) (fun _ => false) true := by
  constructor
  · exact reflect_live A
  · intro i hi d
    unfold live at hi
    rw [reflect_length] at hi
    cases d <;> simp [next,revIndex,swap] <;> omega
  · intro i; rw [reflect_entry]; rfl
  · intro i _ d l s b
    unfold site
    rw [reflect_entry]
    cases d <;> rfl

  · intro i _ d l s b
    unfold orientedTag
    rw [reflect_entry]
    cases d <;> rfl

  · intro i _; rw [reflect_entry]; rfl

theorem reflect_site (hi : live (reflect A) i) (d : Bool) :
    site (reflect A) i d = site A (revIndex A i) (swap true d) := by
  unfold site
  rw [reflect_entry,reflect_entry, (reflect_mirror A).order _ hi]
  cases d <;> rfl

theorem Good.reflect_good (g : Good A n) : Good (reflect A) n := by
  constructor
  · intro i hi d
    rw [reflect_site hi]
    exact g.table _ ((reflect_live _ _).mp hi) _
  · intro i hi d h
    rw [reflect_site hi]
    apply g.endpoint _ ((reflect_live _ _).mp hi) _
    rw [← (reflect_mirror A).order _ hi]
    exact mt (reflect_live _ _).mpr h

  · intro i hi; rw [reflect_entry]; exact g.boost _ ((reflect_live _ _).mp hi)

/-- Reversal of the finite chain preserves the selected bit at the
corresponding position. No assumption on how ties are broken, provided
the priority rule itself is reflected as in reflectEntry. -/
theorem Good.reflect_solve (g : Good A n) (i : ℕ) :
    solve (reflect A) n i = solve A n (revIndex A i) := by
  by_cases hi : live (reflect A) i
  · have ht : Tie A (reflect A) (revIndex A) (fun _ => false) true := by
      intro j _ L R _
      rw [reflect_entry]
      simp [reflectEntry,Mirror.mask]
    exact (reflect_mirror A).local_transport g g.reflect_good ht _ hi
  · rw [outside hi,outside (mt (reflect_live _ _).mpr hi)]


/-- The word-independent hypotheses on a chain are themselves
covariant under both transformations. -/
theorem Mirror.good (h : Mirror A B f x m) (g : Good A n) : Good B n := by
  constructor
  · intro i hi d
    have old := g.table (f i) ((h.places _).mp hi) (swap m d)
    have ep : (site B i d).p = (site A (f i) (swap m d)).p := h.periods i
    have eq : (site B i d).q = (site A (f i) (swap m d)).q := by
      change (entry B (next i d)).p = (entry A (next (f i) (swap m d))).p
      rw [h.periods,h.order _ hi]
    constructor
    · rw [ep]; exact old.pos
    · intro l s b
      simp only [Site.H,ep,h.words _ hi,swap_not]
      exact old.sum _ _ _
    · intro l l' s b
      rw [ep,h.words _ hi,h.words _ hi]
      exact old.row _ _ _ _
    · intro l s b b'
      rw [ep,h.words _ hi,h.words _ hi]
      exact old.col _ _ _ _
    · intro le l s b b'
      rw [ep,eq] at le
      rw [ep,h.words _ hi,h.words _ hi]
      exact old.small le _ _ _ _
  · intro i hi d no
    rw [h.flat_iff hi]
    apply g.endpoint _ ((h.places _).mp hi) _
    rw [← h.order _ hi]
    exact mt (h.places _).mpr no

  · intro i hi; rw [h.boost i hi]; exact g.boost _ ((h.places _).mp hi)

/-- A simultaneous XOR at all sites. On the right is precisely the
local table action induced by changing the bit labels. -/
theorem xor_chain (g : Good A n) (len : B.length = A.length)
    (period : ∀ j, live B j → (entry B j).p = (entry A j).p)
    (table : ∀ j, live B j → ∀ l s b,
      (entry B j).F l s b =
        (entry A j).F (swap (x (j-1)) l) (swap (x j) s) (swap (x (j+1)) b))
    (boost : ∀ j, live B j → (entry B j).bonus = (entry A j).bonus)
    (tag : ∀ j, live B j → ∀ l s b,
      (entry B j).tag l s b =
        (entry A j).tag (swap (x (j-1)) l) (swap (x j) s) (swap (x (j+1)) b))
    (tie : Tie A B id x false) (hi : live B i) :
    solve B n i = swap (x i) (solve A n i) := by
  have mirror : Mirror A B id x false := by
    constructor
    · intro j; simp [live,len]
    · intros; rfl
    · intro j
      by_cases hj : live B j
      · exact period j hj
      · have ha : ¬ live A j := by simpa [live,len] using hj
        simp [entry,hj,ha]
    · intro j hj d l s b
      cases d
      · exact table j hj b s l
      · exact table j hj l s b
    · intro j hj d l s b
      cases d
      · exact tag j hj b s l
      · exact tag j hj l s b
    · exact boost
  exact mirror.local_transport g (mirror.good g) tie i hi

end Burnside253.Descending

