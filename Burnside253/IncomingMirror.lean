-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingChoice
import Burnside253.PaymentMirror

/-!
# Reflection and bit relabeling with the incoming-period test

Both the advancing clock and the choice between a central and a
Thue–Morse threshold use the label through which the walk arrived.
This label, as well as the outgoing label, must travel with the walk.
-/
namespace Burnside253.Incoming
open Descending Adaptive

variable {A B : Chain} {f : ℕ → ℕ} {x : State} {m d s : Bool} {i : ℕ} {n : ℤ}

theorem mirror_clock (h : Mirror A B f x m) (hi : live B i) (d : Bool) (j : ℕ) :
    phase (atSite B i d) j = phase (atSite A (f i) (swap m d)) j ∧
    tick (atSite B i d) = tick (atSite A (f i) (swap m d)) := by
  have inc : (atSite B i d).a = (atSite A (f i) (swap m d)).a := by
    change (entry B (next i (!d))).p = (entry A (next (f i) (!(swap m d)))).p
    rw [h.periods,h.order i hi,swap_not]
  have out : (atSite B i d).t.q = (atSite A (f i) (swap m d)).t.q := by
    change (entry B (next i d)).p = (entry A (next (f i) (swap m d))).p
    rw [h.periods,h.order i hi]
  have eq : (atSite B i d).t.p = (atSite A (f i) (swap m d)).t.p := h.periods i
  unfold phase tick
  rw [inc,out,eq]
  exact ⟨rfl,rfl⟩

theorem mirror_pass (h : Mirror A B f x m) (hi : live B i) (d : Bool)
    (n : ℤ) (v s b : Bool) :
    (atSite B i d).calc.pass n v s b =
      (atSite A (f i) (swap m d)).calc.pass n v (swap (x i) s) (swap (x (next i d)) b) := by
  have inc : (atSite B i d).a = (atSite A (f i) (swap m d)).a := by
    change (entry B (next i (!d))).p = (entry A (next (f i) (!(swap m d)))).p
    rw [h.periods,h.order i hi,swap_not]
  have eq : (atSite B i d).t.p = (atSite A (f i) (swap m d)).t.p := h.periods i
  simp only [Cell.calc,inc,eq]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [Site.pass_iff,Site.pass_iff]
    have ep : (paySite B i d).p = (paySite A (f i) (swap m d)).p := h.periods i
    simp only [Site.R,Site.H,Site.level,mixed,atSite,ep,h.pay_words hi,swap_not]
    cases e : x (next i (!d)) <;>
      simp only [swap,Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,add_comm]
  · exact h.pay_pass hi d n v s b

theorem mirror_cons (h : Mirror A B f x m) (hi : live B i) (d : Bool) (n : ℤ) (j : ℕ)
    (z : Bool) {u v : List Cell}
    (ih : ∀ k s, request n u k s = request n v k (swap (x (next i d)) s)) :
    request n (atSite B i d :: u) j z =
      request n (atSite A (f i) (swap m d) :: v) j (swap (x i) z) := by
  obtain ⟨ph,tk⟩ := mirror_clock h hi d j
  have pass (b : Bool) :
      (atSite B i d).calc.pass n (phase (atSite B i d) j) z b =
      (atSite A (f i) (swap m d)).calc.pass n (phase (atSite A (f i) (swap m d)) j)
        (swap (x i) z) (swap (x (next i d)) b) := by
    rw [ph]
    exact mirror_pass h hi d n _ _ _
  rw [request,request,pass,pass,tk,ih]
  cases e : x (next i d) <;>
    cases eu : (atSite A (f i) (swap m d)).calc.pass n (phase (atSite A (f i) (swap m d)) j)
      (swap (x i) z) false <;>
    cases ev : (atSite A (f i) (swap m d)).calc.pass n (phase (atSite A (f i) (swap m d)) j)
      (swap (x i) z) true <;> simp [swap,eu,ev] at *

private theorem empty {A : Chain} {i : ℕ} (hn : ¬live A i) (d : Bool) :
    walk A i d = [] := by
  unfold walk
  cases room A i d <;> simp [routeCells,hn]

/-- All phases, all starting labels, both directions. The assertion
does not depend on the cost bounds or a restriction on n. -/
theorem mirror_request (h : Mirror A B f x m) (i : ℕ) (d : Bool) (n : ℤ) (j : ℕ) (s : Bool) :
    request n (walk B i d) j s =
      request n (walk A (f i) (swap m d)) j (swap (x i) s) := by
  suffices aux : ∀ k i j s, room B i d < k →
      request n (walk B i d) j s =
        request n (walk A (f i) (swap m d)) j (swap (x i) s) from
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
      rw [walk_eq ha d,walk_eq hb]
      apply mirror_cons h ha
      intro r s'
      rw [← h.order a ha]
      exact ih _ _ _ smaller
    · rw [empty ha,empty (mt (h.places a).mpr ha)]
      rfl

theorem mirror_allowed (h : Mirror A B f x m) (hi : live B i)
    (ih : ∀ j, live B j → (entry B i).p < (entry B j).p →
      solve B n j = swap (x j) (solve A n (f j))) (d b : Bool) :
    allow B n (solve B n) i d b =
      allow A n (solve A n) (f i) (swap m d) (swap (Mirror.mask B x i d) b) := by
  by_cases hs : silent B i d
  · simp [Mirror.mask,allow,hs,(h.silent_iff hi d).mp hs]
  have nots := mt (h.silent_iff hi d).mpr hs
  have hv : live B (next i d) := by by_contra no; exact hs (Or.inl no)
  simp only [Mirror.mask,allow,hs,nots,↓reduceIte]
  rw [← h.order _ hi,h.periods,h.periods]
  split
  · next gt =>
    rw [ih _ hv (by rw [h.periods,h.periods]; exact gt)]
    cases x (next i d) <;> cases b <;> cases solve A n (f (next i d)) <;> decide
  · exact mirror_request h _ _ _ _ _

def raw_achieves (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :=
  optimal (site A i d) (allow A n (solve A n) i (!d)) (allow A n (solve A n) i d) s

instance (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    Decidable (raw_achieves A n i d s) := by unfold raw_achieves; infer_instance

theorem raw_transpose (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    raw_achieves A n i d s ↔ raw_achieves A n i true s := by
  cases d
  · constructor
    · rintro ⟨l,b,hl,hb,lo⟩
      exact ⟨b,l,hb,hl,fun u hu v hv y => lo v hv u hu y⟩
    · rintro ⟨l,b,hl,hb,lo⟩
      exact ⟨b,l,hb,hl,fun u hu v hv y => lo v hv u hu y⟩
  · rfl

theorem mirror_raw_lower (h : Mirror A B f x m) (hi : live B i) (g : Valid B n)
    (ih : ∀ j, live B j → (entry B i).p < (entry B j).p →
      solve B n j = swap (x j) (solve A n (f j))) (s : Bool) :
    raw_achieves B n i true s ↔ raw_achieves A n (f i) true (swap (x i) s) := by
  rw [← raw_transpose A n (f i) (swap m true)]
  unfold raw_achieves optimal
  simp only [mirror_allowed h hi ih,h.costs hi g.toGood,← swap_not]
  constructor
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨_,_,hl,hb,?_⟩
    intro a ha c hc y
    have p := low (swap (Mirror.mask B x i (!true)) a) (by simpa only [swap_swap] using ha)
      (swap (Mirror.mask B x i true) c) (by simpa only [swap_swap] using hc) (swap (x i) y)
    simpa only [swap_swap] using p
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨swap (Mirror.mask B x i (!true)) l,swap (Mirror.mask B x i true) b,
      by simpa only [swap_swap] using hl,by simpa only [swap_swap] using hb,?_⟩
    intro a ha c hc y
    simp only [swap_swap]
    exact low _ ha _ hc _

def achieves (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :=
  optimal (paySite A i d) (allow A n (solve A n) i (!d)) (allow A n (solve A n) i d) s

instance (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    Decidable (achieves A n i d s) := by unfold achieves; infer_instance

theorem transpose (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    achieves A n i d s ↔ achieves A n i true s := by
  cases d
  · constructor
    · rintro ⟨l,b,hl,hb,lo⟩
      refine ⟨b,l,hb,hl,?_⟩
      intro u hu v hv y
      rw [pay_flip _ _ _ b,pay_flip _ _ _ u]
      exact lo v hv u hu y
    · rintro ⟨l,b,hl,hb,lo⟩
      refine ⟨b,l,hb,hl,?_⟩
      intro u hu v hv y
      rw [pay_flip _ _ _ b,pay_flip _ _ _ u]
      exact lo v hv u hu y
  · rfl

def fav (A : Chain) (n : ℤ) (i : ℕ) :=
  basis A i (allow A n (solve A n) i false) (allow A n (solve A n) i true)

theorem selected (hi : live A i) (n : ℤ) :
    solve A n i = if achieves A n i true (fav A n i) then fav A n i else !(fav A n i) := by
  calc
    _ = step A n (solve A n) i := solve_eq A n i
    _ = _ := by unfold step; simp only [hi,↓reduceIte]; rfl

theorem mirror_lower (h : Mirror A B f x m) (hi : live B i) (g : Valid B n)
    (ih : ∀ j, live B j → (entry B i).p < (entry B j).p →
      solve B n j = swap (x j) (solve A n (f j))) (s : Bool) :
    achieves B n i true s ↔ achieves A n (f i) true (swap (x i) s) := by
  rw [← transpose A n (f i) (swap m true)]
  unfold achieves optimal
  simp only [mirror_allowed h hi ih,h.pay_costs hi g.toGood,← swap_not]
  constructor
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨_,_,hl,hb,?_⟩
    intro a ha c hc y
    have p := low (swap (Mirror.mask B x i (!true)) a) (by simpa only [swap_swap] using ha)
      (swap (Mirror.mask B x i true) c) (by simpa only [swap_swap] using hc) (swap (x i) y)
    simpa only [swap_swap] using p
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨swap (Mirror.mask B x i (!true)) l,swap (Mirror.mask B x i true) b,
      by simpa only [swap_swap] using hl,by simpa only [swap_swap] using hb,?_⟩
    intro a ha c hc y
    simp only [swap_swap]
    exact low _ ha _ hc _

theorem Valid.optimal_bit (g : Valid A n) (hi : live A i) :
    achieves A n i true (solve A n i) := by
  obtain ⟨l,b,h⟩ := g.best hi
  unfold Best at h
  exact ⟨l,b,h.left,h.right,h.low⟩

/-- Word geometry only has to transport tie priorities in heads whose
two minima agree. Strict comparisons transport without this input. -/
theorem mirror_transport (h : Mirror A B f x m) (ga : Valid A n) (gb : Valid B n)
    (tie : ∀ i, live B i →
      (∀ j, live B j → (entry B i).p < (entry B j).p →
        solve B n j = swap (x j) (solve A n (f j))) →
      (∀ z, achieves B n i true z) →
      fav B n i = swap (x i) (fav A n (f i))) :
    ∀ i, live B i → solve B n i = swap (x i) (solve A n (f i)) := by
  apply descending (A:=B) (P:=fun i => solve B n i = swap (x i) (solve A n (f i)))
  intro i hi ih
  have ha := (h.places i).mp hi
  have trans := mirror_lower h hi gb ih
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

/-- Fully local conjugacy criterion for the finite selector. -/
theorem mirror_local_transport (h : Mirror A B f x m) (ga : Valid A n) (gb : Valid B n)
    (tie : Tie A B f x m) :
    ∀ i, live B i → solve B n i = swap (x i) (solve A n (f i)) := by
  apply mirror_transport h ga gb
  intro i hi ih _
  have pref {C : Chain} (v : Valid C n) (j : ℕ) : raw_achieves C n j true (fav C n j) := by
    obtain ⟨a,b,u⟩ := pick_minimum (site C j true)
      (v.nonempty (solve C n) j false) (v.nonempty (solve C n) j true)
      ((entry C j).tie _ _)
    exact ⟨a,b,u.left,u.right,u.low⟩
  by_contra ne
  have tr := mirror_raw_lower h hi gb ih
  have both : ∀ z, raw_achieves B n i true z := by
    intro z
    by_cases e : z = fav B n i
    · rw [e];exact pref gb _
    have eq : z = swap (x i) (fav A n (f i)) := by
      generalize fav B n i = b at *
      generalize swap (x i) (fav A n (f i)) = a at *
      cases z <;> cases b <;> cases a <;> simp_all
    rw [eq,tr,swap_swap]
    exact pref ga _
  have ba (z) := (tr z).mp (both z)
  have ba' : ∀ z, raw_achieves A n (f i) true z := by
    intro z
    simpa only [swap_swap] using ba (swap (x i) z)
  have changeSet (d : Bool) :
      (fun b => allow B n (solve B n) i d (swap (Mirror.mask B x i d) b)) =
      allow A n (solve A n) (f i) (swap m d) := by
    funext b
    rw [mirror_allowed h hi ih,swap_swap]
  have ht := tie i hi (allow B n (solve B n) i false)
    (allow B n (solve B n) i true) both
  dsimp only at ht
  rw [changeSet,changeSet] at ht
  apply ne
  have eq {C : Chain} (j : ℕ) (both : ∀ z, raw_achieves C n j true z) :
      fav C n j = (entry C j).tie (allow C n (solve C n) j false) (allow C n (solve C n) j true) :=
    ite_eq_left (both _)
  rw [eq i both,eq (f i) ba']
  cases m <;> exact ht

/-- Reversal of the finite chain preserves the selected bit at the
corresponding position. No assumption on how ties are broken, provided
the priority rule itself is reflected as in reflectEntry. -/
theorem Valid.reflect_solve (g : Valid A n) (i : ℕ) :
    solve (reflect A) n i = solve A n (revIndex A i) := by
  by_cases hi : live (reflect A) i
  · have ht : Tie A (reflect A) (revIndex A) (fun _ => false) true := by
      intro j _ L R _
      rw [reflect_entry]
      simp [reflectEntry,Mirror.mask]
    exact mirror_local_transport (reflect_mirror A) g ⟨g.toGood.reflect_good⟩ ht _ hi
  · rw [outside hi,outside (mt (reflect_live _ _).mpr hi)]

/-- A simultaneous XOR at all sites. On the right is precisely the
local table action induced by changing the bit labels. -/
theorem xor_chain (g : Valid A n) (len : B.length = A.length)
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
  exact mirror_local_transport mirror g ⟨mirror.good g.toGood⟩ tie i hi

/-- A concrete change of labels. The priority sees sets in the old
coordinates, including the unaltered dummy bit on each silent side. -/
def relabelEntry (A : Chain) (x : State) (i : ℕ) : Entry where
  p := (entry A i).p
  F l z b := (entry A i).F (swap (x (i-1)) l) (swap (x i) z) (swap (x (i+1)) b)
  bonus := (entry A i).bonus
  tag l z b := (entry A i).tag (swap (x (i-1)) l) (swap (x i) z) (swap (x (i+1)) b)
  tie L R := swap (x i) ((entry A i).tie
    (fun b => L (swap (Mirror.mask A x i false) b))
    (fun b => R (swap (Mirror.mask A x i true) b)))

def relabel (A : Chain) (x : State) : Chain :=
  List.ofFn fun i : Fin A.length => relabelEntry A x (i.val+1)

@[simp] theorem relabel_length (A : Chain) (x : State) : (relabel A x).length = A.length := by
  simp [relabel]

theorem relabel_entry (hi : live (relabel A x) i) :
    entry (relabel A x) i = relabelEntry A x i := by
  rw [entry,dite_eq_left hi]
  have pos := hi.1
  simp [relabel,Nat.sub_add_cancel pos]

theorem relabel_mirror (A : Chain) (x : State) : Mirror A (relabel A x) id x false := by
  constructor
  · intro i; simp [live]
  · intros; rfl
  · intro i
    by_cases hi : live (relabel A x) i
    · rw [relabel_entry hi]; rfl
    · have hn : ¬ live A i := by simpa [live] using hi
      simp [entry,hi,hn]
  · intro i hi d l s b
    unfold site
    rw [relabel_entry hi]
    cases d <;> rfl

  · intro i hi d l s b
    unfold orientedTag
    rw [relabel_entry hi]
    cases d <;> rfl

  · intro i hi; rw [relabel_entry hi];rfl

theorem relabel_tie (A : Chain) (x : State) : Tie A (relabel A x) id x false := by
  intro i hi L R _
  rw [relabel_entry hi]
  have hs (d : Bool) : silent (relabel A x) i d ↔ silent A i d :=
    (relabel_mirror A x).silent_iff hi d
  simp [relabelEntry,Mirror.mask,hs]

theorem Valid.relabel (g : Valid A n) (x : State) :
    Valid (Incoming.relabel A x) n :=
  ⟨(relabel_mirror A x).good g.toGood⟩

/-- For a transported priority there is no remaining tie hypothesis. -/
theorem Valid.relabel_solve (g : Valid A n) (x : State) (hi : live A i) :
    solve (Incoming.relabel A x) n i = swap (x i) (solve A n i) :=
  mirror_local_transport (relabel_mirror A x) g (g.relabel x) (relabel_tie A x)
    i ((relabel_mirror A x).places i |>.mpr hi)

end Burnside253.Incoming
