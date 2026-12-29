-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Marks

/-! Finite search for marks relative to a root test. It uses no search
over an infinite space of lines, phases, or roots. -/
namespace Burnside253.Marks.Scan
open BurnsideOdd Geometry Windows
variable {α : Type} {D : Roots α} {w b : List α} {x : Line α} {s e : ℕ}

def block (w : List α) (s p : ℕ) := (w.drop s).take p

def fromBlock (b : List α) (hb : Primitive b) (s : ℕ) : Line α :=
  lineOf b hb (s*b.length-s)

theorem fromBlock_letter (hb : Primitive b) (s j : ℕ) :
    some ((fromBlock b hb s).letter (s+j)) = pw b j := by
  have : s ≤ s*b.length := Nat.le_mul_of_pos_right _ hb.length_pos
  rw [fromBlock,lineOf_pw,show s*b.length-s+(s+j) = j+s*b.length by omega]
  exact periodic_add_mul (pw_add_length b) j s

/-- The first period at an actual occurrence recovers both the root in
the correct phase and the entire absolute line. -/
theorem reconstruct (hx : D.family.current x) (rd : Reads w x s e)
    (long : s+x.p ≤ e) :
    ∃ h : block w s x.p ∈ D.set,
      fromBlock (block w s x.p) (D.primitive _ h) s = x := by
  obtain ⟨c,hc,r,rfl⟩ := hx
  change s+c.length ≤ e at long
  change ∃ h : block w s c.length ∈ D.set, fromBlock _ (D.primitive _ h) s = _
  have len : (block w s c.length).length = c.length := by
    have := rd.bound
    rw [block,List.length_take,List.length_drop]
    omega
  have eq : block w s c.length = c.rotate (r+s) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < c.length
    · rw [block,List.getElem?_take_of_lt hj,List.getElem?_drop,rd.at_pos _ (by omega) (by omega),
        lineOf_pw,← pw_of_lt (by rw [List.length_rotate]; exact hj),Sec72.pw_rotate]
      rw [show r+(s+j) = j+(r+s) by omega]
    · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [List.length_rotate];omega)]
  rw [eq]
  refine ⟨D.rotate _ hc _,?_⟩
  apply eq_of_tail (s := s)
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  apply Option.some.inj
  rw [fromBlock_letter,Sec72.pw_rotate,lineOf_pw,show r+(s+j)=j+(r+s) by omega]

/-- All position tests are finite, including maximality at either end. -/
def Test (w : List α) (x : Line α) (s e : ℕ) : Prop :=
  x.rich s e ∧ e ≤ w.length ∧
  (0 < s → w[s-1]? ≠ some (x.letter (s-1))) ∧ w[e]? ≠ some (x.letter e) ∧
  ∀ j : Fin e, s ≤ j.val → w[j.val]? = some (x.letter j.val)

theorem test_iff (hx : D.family.current x) :
    Test w x s e ↔ Good D.family w ⟨x,s,e⟩ := by
  constructor
  · rintro ⟨long,len,l,r,atpos⟩
    refine ⟨hx,⟨⟨?_,len,?_⟩,?_,r⟩,long⟩
    · change s ≤ e
      obtain ⟨_,_,_,_⟩ := long
      omega
    · intro i hi he
      exact atpos ⟨i,he⟩ hi
    · intro i eq
      change i+1 = s at eq
      have no := l (by omega)
      rw [show s-1 = i by omega] at no
      exact no
  · intro h
    exact ⟨h.rich,h.run.bound,fun pos => h.run.left _ (show s-1+1=s by omega),
      h.run.right,fun j hj => h.run.at_pos _ hj j.isLt⟩

variable [DecidableEq α]

instance decClean (x : Line α) (s : ℕ) : Decidable (x.clean s) :=
  decidable_of_iff (∀ d : Fin x.p, 0 < d.val →
    ¬∀ i : Fin d.val, x.letter (s+x.p+i.val-d.val) = x.letter (s+i.val)) (by
    constructor
    · intro h d pd sd e
      exact h ⟨d,sd⟩ pd (fun i => e _ i.isLt)
    · intro h d pd e
      exact h _ pd d.isLt (fun i hi => e ⟨i,hi⟩))

instance decRich (x : Line α) (s t : ℕ) : Decidable (x.rich s t) :=
  decidable_of_iff (∃ a : Fin (t+1), s ≤ a.val ∧ a.val+47*x.p ≤ t ∧ x.clean a.val) (by
    constructor
    · rintro ⟨a,h⟩;exact ⟨a.val,h⟩
    · rintro ⟨a,l,r,c⟩;exact ⟨⟨a,by omega⟩,l,r,c⟩)

instance (w : List α) (x : Line α) (s e : ℕ) : Decidable (Test w x s e) := by
  unfold Test
  infer_instance

def check (w : List α) (s : ℕ) (x : Line α) (e : ℕ) : Option (Mark α) :=
  if Test w x s e then some ⟨x,s,e⟩ else none

def tryPeriod (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) (s p : ℕ) :
    Option (Mark α) :=
  if h : block w s p ∈ D.set then
    (List.range (w.length+1)).findSome? (check w s (fromBlock _ (D.primitive _ h) s))
  else none

def find (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) (s : ℕ) : Option (Mark α) :=
  (List.range (w.length/47+1)).findSome? (tryPeriod D w s)

def scan (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) : List (Mark α) :=
  (List.range w.length).filterMap (find D w)

variable [DecidablePred (fun a => a ∈ D.set)] {u : Mark α}

theorem sound (hit : find D w s = some u) : Good D.family w u ∧ u.start = s := by
  obtain ⟨p,_,opt⟩ := List.exists_of_findSome?_eq_some hit
  unfold tryPeriod at opt
  split at opt
  · next root =>
    obtain ⟨e,_,hc⟩ := List.exists_of_findSome?_eq_some opt
    unfold check at hc
    split at hc
    · next yes =>
      cases hc
      exact ⟨(test_iff (D := D) (x := fromBlock _ (D.primitive _ root) s)
        ⟨_,root,_,rfl⟩).mp yes,rfl⟩
    · contradiction
  · contradiction

theorem complete (h : Good D.family w u) : find D w u.start = some u := by
  obtain ⟨root,eq⟩ := reconstruct h.current h.run.toReads (by have := h.long;omega)
  have yes : (find D w u.start).isSome := by
    apply List.findSome?_isSome_iff.mpr
    have p := h.long
    have top := h.run.bound
    refine ⟨u.line.p,List.mem_range.mpr (by omega),?_⟩
    rw [tryPeriod,dite_eq_left root,eq]
    apply List.findSome?_isSome_iff.mpr
    refine ⟨u.stop,List.mem_range.mpr (by omega),?_⟩
    rw [check,ite_eq_left ((test_iff h.current).mpr h)]
    rfl
  cases hit : find D w u.start with
  | none => simp [hit] at yes
  | some v =>
    have hs := sound hit
    exact congrArg some (hs.1.start_inj h hs.2)

theorem find_eq (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) (s : ℕ) :
    find D w s = atStart D.family w s := by
  cases hit : find D w s with
  | none =>
    cases got : atStart D.family w s with
    | none => rfl
    | some v =>
      obtain ⟨hv,eq⟩ := atStart_eq.mp got
      have := complete hv
      rw [eq,hit] at this
      contradiction
  | some u => exact (atStart_eq.mpr (sound hit)).symm

theorem scan_eq (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) :
    scan D w = all D.family w := by
  rw [scan,all,show find D w = atStart D.family w from funext (find_eq D w)]

end Burnside253.Marks.Scan
