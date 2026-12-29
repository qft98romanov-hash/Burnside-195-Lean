-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LyndonGap
import Burnside253.PhaseSpread
import Burnside253.CornerChain

/-! Charge both changes to the actual contacts on the larger reading. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open Descending (State Chain live entry site swap SetB)
open Cube (patch)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {A : Chain}
  {g : Cube T D hn N p O} {f : Cube227 T D hn N p O}

private theorem price_left (sel : D.Rel = Selection.nextRel T k)
    {X Y : Config m} (e : Step T D hn N p (i-1) X Y)
    (old : Ordered (nextRoots T hn) N p X) (now : Ordered (nextRoots T hn) N p Y)
    (hi : On N i) (hl : On N (i-1)) :
    (52*p i ≤ (X.s i).width → (X.s i).width ≤ (Y.s i).width+10*p i+touch N X (i-1)) ∧
    (52*p i ≤ (Y.s i).width → (Y.s i).width ≤ (X.s i).width+10*p i+touch N Y (i-1)) := by
  have lt : i-1<i := by have := hi.1;omega
  have h := e.right i hi lt
  constructor
  · intro big
    have := (old.touches hi).1
    rw [touch_left hi hl] at this ⊢
    exact (e.side.loss_right sel (old.bar _ hi) (now.bar _ hi) (Front.same h) (by omega)).le
  · intro big
    have gain := Front.gain h
    simp only [cost,Span.width_reflect,Nat.sub_add_cancel hi.1,ite_true] at gain
    rw [touch_left hi hl]
    exact (e.side.gain_right sel (old.bar _ hi) (now.bar _ hi) (old.lt _ _ hl hi lt)
      (Front.same h) (by omega)).le

private theorem price_right (sel : D.Rel = Selection.nextRel T k)
    {X Y : Config m} (e : Step T D hn N p (i+1) X Y)
    (old : Ordered (nextRoots T hn) N p X) (now : Ordered (nextRoots T hn) N p Y)
    (hi : On N i) (hr : On N (i+1)) :
    (52*p i ≤ (X.s i).width → (X.s i).width ≤ (Y.s i).width+10*p i+touch N X i) ∧
    (52*p i ≤ (Y.s i).width → (Y.s i).width ≤ (X.s i).width+10*p i+touch N Y i) := by
  have h := e.left i hi (by omega)
  constructor
  · intro big
    have := (old.touches hi).2
    rw [touch_right hi hr] at this ⊢
    exact (e.side.loss_left sel (old.bar _ hi) (now.bar _ hi) h.same (by omega)).le
  · intro big
    have gain := h.gain
    simp only [cost,ite_true] at gain
    rw [touch_right hi hr]
    exact (e.side.gain_left sel (old.bar _ hi) (now.bar _ hi) (old.lt _ _ hi hr (by omega))
      h.same (by omega)).le

private theorem frame_spread (sel : D.Rel = Selection.nextRel T k)
    (v : State → Config m) (valid : ∀ x, Ordered (nextRoots T hn) N p (v x))
    (pair : ∀ {a}, On N a → ∀ x, Step T D hn N p a (v (Function.update x a false))
      (v (Function.update x a true))) (hi : On N i) (b : Bool)
    (flatL : ¬On N (i-1) → ∀ r, v (patch i false b r) = v (patch i true b r))
    (flatR : ¬On N (i+1) → ∀ l, v (patch i l b false) = v (patch i l b true))
    (add : ((v (patch i true b true)).s i).width + ((v (patch i false b false)).s i).width =
      ((v (patch i true b false)).s i).width + ((v (patch i false b true)).s i).width)
    (l r l₀ r₀ : Bool) (small : ((v (patch i l₀ b r₀)).s i).width ≤ 47*p i) :
    ((v (patch i l b r)).s i).width < 88*p i := by
  by_contra! big
  let X := v (patch i l b r)
  have high : 52*p i ≤ (X.s i).width := by unfold X;omega
  have le : (X.s i).width ≤ ((v (patch i l₀ b r)).s i).width + 10*p i + touch N X (i-1) := by
    by_cases hl : On N (i-1)
    · have ed := pair hl (patch i l b r)
      rw [Cube.updL hi,Cube.updL hi] at ed
      obtain ⟨a,c⟩ := price_left sel ed (valid _) (valid _) hi hl
      unfold X at high ⊢
      cases l <;> cases l₀ <;> first | exact a high | exact c high | omega
    · unfold X
      cases l <;> cases l₀ <;> (try simp only [flatL hl]) <;> omega
  have ri : (X.s i).width ≤ ((v (patch i l b r₀)).s i).width + 10*p i + touch N X i := by
    by_cases hr : On N (i+1)
    · have ed := pair hr (patch i l b r)
      rw [Cube.updR,Cube.updR] at ed
      obtain ⟨a,c⟩ := price_right sel ed (valid _) (valid _) hi hr
      unfold X at high ⊢
      cases r <;> cases r₀ <;> first | exact a high | exact c high | omega
    · unfold X
      cases r <;> cases r₀ <;> (try simp only [flatR hr]) <;> omega
  have eq : (X.s i).width + ((v (patch i l₀ b r₀)).s i).width =
      ((v (patch i l₀ b r)).s i).width + ((v (patch i l b r₀)).s i).width := by
    unfold X
    cases l <;> cases r <;> cases l₀ <;> cases r₀ <;> omega
  have joint := (valid (patch i l b r)).joint (t:=78) hi (by omega)
  unfold X at le ri eq
  omega

private theorem frame_untagged (sel : D.Rel = Selection.nextRel T k)
    (v : State → Config m) (valid : ∀ x, Ordered (nextRoots T hn) N p (v x))
    (pair : ∀ {a}, On N a → ∀ x, Step T D hn N p a (v (Function.update x a false))
      (v (Function.update x a true))) (hi : On N i) (b : Bool)
    (flatL : ¬On N (i-1) → ∀ r, v (patch i false b r) = v (patch i true b r))
    (flatR : ¬On N (i+1) → ∀ l, v (patch i l b false) = v (patch i l b true))
    (add : ((v (patch i true b true)).s i).width + ((v (patch i false b false)).s i).width =
      ((v (patch i true b false)).s i).width + ((v (patch i false b true)).s i).width)
    (l r l₀ r₀ : Bool) (small : ((v (patch i l₀ b r₀)).s i).width ≤ 47*p i) :
    ¬Marked (nextRoots T hn) (v (patch i l b r)).w (p i) ((v (patch i l b r)).s i) 87 := by
  intro h
  have big := h.width
  let X := v (patch i l b r)
  have high : 52*p i ≤ (X.s i).width := by unfold X;omega
  have le : (X.s i).width ≤ ((v (patch i l₀ b r)).s i).width + 10*p i + touch N X (i-1) := by
    by_cases hl : On N (i-1)
    · have ed := pair hl (patch i l b r)
      rw [Cube.updL hi,Cube.updL hi] at ed
      obtain ⟨a,c⟩ := price_left sel ed (valid _) (valid _) hi hl
      unfold X at high ⊢
      cases l <;> cases l₀ <;> first | exact a high | exact c high | omega
    · unfold X
      cases l <;> cases l₀ <;> (try simp only [flatL hl]) <;> omega
  have ri : (X.s i).width ≤ ((v (patch i l b r₀)).s i).width + 10*p i + touch N X i := by
    by_cases hr : On N (i+1)
    · have ed := pair hr (patch i l b r)
      rw [Cube.updR,Cube.updR] at ed
      obtain ⟨a,c⟩ := price_right sel ed (valid _) (valid _) hi hr
      unfold X at high ⊢
      cases r <;> cases r₀ <;> first | exact a high | exact c high | omega
    · unfold X
      cases r <;> cases r₀ <;> (try simp only [flatR hr]) <;> omega
  have eq : (X.s i).width + ((v (patch i l₀ b r₀)).s i).width =
      ((v (patch i l₀ b r)).s i).width + ((v (patch i l b r₀)).s i).width := by
    unfold X
    cases l <;> cases r <;> cases l₀ <;> cases r₀ <;> omega
  have joint := (valid (patch i l b r)).marked_sum hi h
  unfold X at le ri eq
  omega

theorem Records.raw_spread (h : Records g A) (hi : live A i) {b l₀ r₀ : Bool}
    (small : (entry A i).F l₀ b r₀ ≤ 47*(entry A i).p) (l r : Bool) :
    (entry A i).F l b r < 88*(entry A i).p := by
  rw [h.period _ hi,h.reading _ hi] at small ⊢
  have on := h.isOn.mp hi
  exact_mod_cast frame_spread g.rules.selected g.v (fun x => (g.valid x).toOrdered)
    (fun hh x => g.pair hh x) on b (fun e => g.flatL e _) (fun e l => g.flatR e l _)
    (g.additive on b) l r l₀ r₀ (by exact_mod_cast small)

theorem Records.no_tag (h : Records g A) (hi : live A i) {b l₀ r₀ : Bool}
    (small : (entry A i).F l₀ b r₀ ≤ 47*(entry A i).p) (l r : Bool) :
    (entry A i).tag l b r = false := by
  rw [Bool.eq_false_iff,Ne,h.tags _ hi]
  rw [h.period _ hi,h.reading _ hi] at small
  have on := h.isOn.mp hi
  exact frame_untagged g.rules.selected g.v (fun x => (g.valid x).toOrdered)
    (fun hh x => g.pair hh x) on b (fun e => g.flatL e _) (fun e l => g.flatR e l _)
    (g.additive on b) l r l₀ r₀ (by exact_mod_cast small)

theorem Records227.spread (h : Records227 f A) (hi : live A i) {b l₀ r₀ : Bool}
    (small : (entry A i).F l₀ b r₀ ≤ 47*(entry A i).p) (l r : Bool) :
    (entry A i).F l b r < 88*(entry A i).p := by
  rw [h.period _ hi,h.reading _ hi] at small ⊢
  have on := h.isOn.mp hi
  exact_mod_cast frame_spread f.rules.selected f.v (fun x => (f.valid x).toOrdered)
    (fun hh x => f.pair hh x) on b (fun e => f.flatL e _) (fun e l => f.flatR e l _)
    (f.additive on b) l r l₀ r₀ (by exact_mod_cast small)



theorem Cube.mark_slide (g : Cube T D hn N p O) (hi : On N i) (x : State)
    (near : i+1 = j ∨ j+1 = i) (v : Bool) {a : ℕ} (big : 47 ≤ a)
    (h : g.mark (Function.update x j v) i (a+20)) : g.mark x i a := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j v) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold mark at h ⊢
    rw [eq] at h
    exact Marked.weaken h
  have e := g.pair hj x
  have old := (g.valid (Function.update x j false)).toOrdered
  have now := (g.valid (Function.update x j true)).toOrdered
  have move :
      (g.mark (Function.update x j false) i (a+20) → g.mark (Function.update x j true) i a) ∧
      (g.mark (Function.update x j true) i (a+20) → g.mark (Function.update x j false) i a) := by
    rcases near with right|left
    · exact Marked.slide_front e.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hi hj (by omega)) (now.lt _ _ hi hj (by omega))
        (e.left _ hi (by omega)) big (by unfold cost;split <;> omega)
    · exact Marked.slide_back e.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hj hi (by omega)) (now.lt _ _ hj hi (by omega))
        (e.right _ hi (by omega)) big (by unfold cost;split <;> omega)
  have base : g.mark (Function.update x j (x j)) i a := by
    cases v <;> cases x j <;> first | exact move.1 h | exact move.2 h | exact Marked.weaken h
  rwa [Function.update_eq_self] at base

theorem Records.unmarked (h : Records g A) (hi : On N i) {x : State} (missing : ¬g.mark x i 47)
    (l r : Bool) :
    (entry A i).F l (x i) r < 88*(entry A i).p := by
  let y := Function.update x (i+1) r
  let z := Function.update y (i-1) l
  have hi' := hi.1
  have eq : g.w z i = g.w (patch i l (x i) r) i := by
    rw [g.reduce hi z]
    simp [z,y,show i-1 ≠ i+1 by omega,show i+1 ≠ i-1 by omega,
      show i ≠ i-1 by omega,show i ≠ i+1 by omega]
  have on := h.isOn.mpr hi
  rw [h.reading _ on,h.period _ on,←eq]
  suffices g.w z i < 88*p i by exact_mod_cast this
  by_contra! big
  have first : g.mark z i 87 := Marked.of_long ((g.valid z).bar _ hi) big
  have mid : g.mark y i 67 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) first
  exact missing (g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid)

theorem Records.untagged (h : Records g A) (hi : On N i) {x : State} (missing : ¬g.mark x i 47)
    (l r : Bool) : (entry A i).tag l (x i) r = false := by
  let y := Function.update x (i+1) r
  let z := Function.update y (i-1) l
  have hi' := hi.1
  have tag := h.tag_at hi z
  have left : z (i-1) = l := by simp [z]
  have right : z (i+1) = r := by simp [z,y,show i+1 ≠ i-1 by omega]
  have center : z i = x i := by simp [z,y,show i ≠ i-1 by omega]
  rw [left,right,center] at tag
  rw [Bool.eq_false_iff,Ne,tag]
  intro first
  have mid : g.mark y i 67 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) first
  exact missing (g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid)

end Burnside253.Paths.Track
