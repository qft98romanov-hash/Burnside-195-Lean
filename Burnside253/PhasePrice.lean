-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Phase203

namespace Burnside253.Incoming
open Adaptive Descending

structure Variation (p q : ℕ) (f g : ℤ) (a b : Bool) : Prop where
  flat : f = g → a = b
  high : a = true → 67*p ≤ g ∧ (q ≤ p → 76*p ≤ g)
  low : b = false → f < 108*p ∧ (q ≤ p → f < 99*p)

variable {p q : ℕ} {f f' g g' : ℤ} {a b a' b' : Bool}

theorem Variation.adjust {flag : Bool} (v : Variation p q f g a b)
    (raw : f < g + 21*p) (near : q ≤ p → f < g + 12*p) :
    price p f f' a a' flag < price p g g' b b' flag + 21*p ∧
    (q ≤ p → price p f f' a a' flag < price p g g' b b' flag + 12*p) := by
  have up : price p f f' a a' flag ≤ f ∨ (a = true ∧ price p f f' a a' flag < 88*p) := by
    rcases price_band (on:=flag) (p:=p) (f:=f) (g:=f') (a:=a) (b:=a') with e|e
    · exact .inl e.le
    cases a
    · exact .inl (e.2.2.2.2.2.2.1 rfl).le
    · exact .inr ⟨rfl,e.2.2.2.1⟩
  have dn : g ≤ price p g g' b b' flag ∨ (b = false ∧ 87*p < price p g g' b b' flag) := by
    rcases price_band (on:=flag) (p:=p) (f:=g) (g:=g') (a:=b) (b:=b') with e|e
    · exact .inl e.ge
    cases b
    · exact .inr ⟨rfl,e.2.2.1⟩
    · exact .inl (e.2.2.2.2.2.2.2 rfl)
  have := v.low
  have := v.high
  rcases up with small|⟨ha,lt⟩ <;> rcases dn with big|⟨hb,gt⟩
  · exact ⟨by omega,fun le => by have := near le;omega⟩
  · obtain ⟨u,w⟩ := v.low hb
    exact ⟨by omega,fun le => by have := w le;omega⟩
  · obtain ⟨u,w⟩ := v.high ha
    exact ⟨by omega,fun le => by have := w le;omega⟩
  · exact ⟨by omega,fun _ => by omega⟩

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry site orientedTag live State)
open Incoming (Variation price proposed eligible)
variable {m n k N i j p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {I J : Span} {X Y : Config m} {r : ℕ → ℕ}
    {O : Config m} {A : Chain} {g : Cube T D hn N r O}

private theorem transfer_price (sel : D.Rel = Selection.nextRel T k)
    (step : Step T D hn N r j X Y) (old : Ordered (nextRoots T hn) N r X)
    (now : Ordered (nextRoots T hn) N r Y) (hi : On N i) (hj : On N j)
    (near : i+1 = j ∨ j+1 = i) :
    let P := fun (Z : Config m) a => Marked (nextRoots T hn) Z.w (r i) (Z.s i) a
    ((X.s i).width = (Y.s i).width → (P X 87 ↔ P Y 87)) ∧
      (∀ a, 50 ≤ a → (P X (a+20) → P Y a) ∧ (P Y (a+20) → P X a)) ∧
      (r j ≤ r i → ∀ a, 50 ≤ a → (P X (a+11) → P Y a) ∧ (P Y (a+11) → P X a)) := by
  have bar := old.bar _ hi
  have bar' := now.bar _ hi
  rcases near with right|left
  · have keep := step.left _ hi (by omega)
    have lt := old.lt _ _ hi hj (by omega)
    have lt' := now.lt _ _ hi hj (by omega)
    have bound : cost i j (r i) ≤ 21*r i := by unfold cost; split <;> omega
    exact ⟨Marked.equal_front bar bar' keep,
      fun _ big => Marked.slide_front step.side sel bar bar' lt lt' keep (by omega) bound,
      fun sm _ big => Marked.slide_near_front sm step.side sel bar bar' lt lt' keep (by omega) bound⟩
  · have keep := step.right _ hi (by omega)
    have lt := old.lt _ _ hj hi (by omega)
    have lt' := now.lt _ _ hj hi (by omega)
    have bound : cost j i (r i) ≤ 21*r i := by unfold cost; split <;> omega
    exact ⟨fun eq => Marked.equal_back bar bar' keep eq sel,
      fun _ big => Marked.slide_back step.side sel bar bar' lt lt' keep (by omega) bound,
      fun sm _ big => Marked.slide_near_back sm step.side sel bar bar' lt lt' keep (by omega) bound⟩

theorem column_var {a b : Bool} {q : ℕ} {X Y : Config m}
    (old : Ordered (nextRoots T hn) N r X)
    (now : Ordered (nextRoots T hn) N r Y) (hi : On N i)
    (ta : a = true ↔ Marked (nextRoots T hn) X.w (r i) (X.s i) 87)
    (tb : b = true ↔ Marked (nextRoots T hn) Y.w (r i) (Y.s i) 87)
    (move : X = Y ∨ ∃ j, On N j ∧ q = r j ∧ (i+1 = j ∨ j+1 = i) ∧
      (Step T D hn N r j X Y ∨ Step T D hn N r j Y X))
    (sel : D.Rel = Selection.nextRel T k) :
    Variation (r i) q (X.s i).width (Y.s i).width a b := by
  let P := fun (Z : Config m) a => Marked (nextRoots T hn) Z.w (r i) (Z.s i) a
  have x := old.bar _ hi
  have y := now.bar _ hi
  have pay : ((X.s i).width = (Y.s i).width → (P X 87 ↔ P Y 87)) ∧
      (∀ j, 50 ≤ j → P X (j+20) → P Y j) ∧
      (q ≤ r i → ∀ j, 50 ≤ j → P X (j+11) → P Y j) := by
    rcases move with rfl|⟨j,hj,rfl,near,step|step⟩
    · exact ⟨fun _ => .rfl,fun _ _ h => Marked.weaken h,fun _ _ _ h => Marked.weaken h⟩
    · obtain ⟨eq,u,v⟩ := transfer_price sel step old now hi hj near
      exact ⟨eq,fun _ l => (u _ l).1,fun s _ l => (v s _ l).1⟩
    · obtain ⟨eq,u,v⟩ := transfer_price sel step now old hi hj near
      exact ⟨fun e => (eq e.symm).symm,fun _ l => (u _ l).2,fun s _ l => (v s _ l).2⟩
  constructor
  · intro e
    exact Bool.eq_iff_iff.mpr (ta.trans ((pay.1 (by exact_mod_cast e)).trans tb.symm))
  · intro e
    exact ⟨by exact_mod_cast (pay.2.1 67 (by decide) (ta.mp e)).width,
      fun s => by exact_mod_cast (pay.2.2 s 76 (by decide) (ta.mp e)).width⟩
  · intro e
    have no : ¬ P Y 87 := by intro m;have := tb.mpr m;rw [e] at this;cases this
    constructor
    · by_contra! big
      apply no
      exact pay.2.1 87 (by decide) (Marked.of_long x (by exact_mod_cast big))
    · intro s
      by_contra! big
      apply no
      exact pay.2.2 s 87 (by decide) (Marked.of_long x (by exact_mod_cast big))

open Cube (patch)
theorem Records.variation (h : Records g A) (hi : live A i) (d l s a b : Bool) :
    let t := site A i d; let tag := orientedTag A i d
    Variation t.p t.q (t.F l s a) (t.F l s b) (tag l s a) (tag l s b) := by
  have on := h.isOn.mp hi
  have pos := on.1
  cases d
  · change Variation (entry A i).p (entry A (i-1)).p ((entry A i).F a s l)
      ((entry A i).F b s l) ((entry A i).tag a s l) ((entry A i).tag b s l)
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    apply column_var (g.valid (patch i a s l)).toOrdered (g.valid (patch i b s l)).toOrdered
      on (h.tags _ hi _ _ _) (h.tags _ hi _ _ _) _ g.rules.selected
    by_cases hj : On N (i-1)
    · have e := g.pair hj (patch i false s l)
      rw [Cube.updL on,Cube.updL on] at e
      cases a <;> cases b
      · exact .inl rfl
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inr (by omega),.inl e⟩
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inr (by omega),.inr e⟩
      · exact .inl rfl
    exact .inl (by cases a <;> cases b <;> simp [g.flatL hj])
  · change Variation (entry A i).p (entry A (i+1)).p ((entry A i).F l s a)
      ((entry A i).F l s b) ((entry A i).tag l s a) ((entry A i).tag l s b)
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    apply column_var (g.valid (patch i l s a)).toOrdered (g.valid (patch i l s b)).toOrdered
      on (h.tags _ hi _ _ _) (h.tags _ hi _ _ _) _ g.rules.selected
    by_cases hj : On N (i+1)
    · have e := g.pair hj (patch i l s false)
      rw [Cube.updR,Cube.updR] at e
      cases a <;> cases b
      · exact .inl rfl
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inl rfl,.inl e⟩
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inl rfl,.inr e⟩
      · exact .inl rfl
    exact .inl (by cases a <;> cases b <;> simp [g.flatR hj])

theorem Records.eligible (h : Records g A) (good : Incoming.Valid A n) (hi : live A i) :
    Incoming.eligible A i := by
  intro d l s a b
  have t := good.table _ hi d
  have v := h.variation hi d l s a b
  have pair := v.adjust (flag:=(entry A i).bonus) (f':=(site A i d).F l (!s) a) (g':=(site A i d).F l (!s) b)
    (a':=orientedTag A i d l (!s) a) (b':=orientedTag A i d l (!s) b)
    (t.col l s a b) (fun small => t.small small l s a b)
  refine ⟨pair.1,pair.2,?_⟩
  intro e e'
  simp only [proposed,e,e',v.flat e,(h.variation hi d l (!s) a b).flat e']


theorem Cube.updC (i : ℕ) (l b r u : Bool) :
    Function.update (patch i l b r) i u = patch i l u r := by
  funext j
  by_cases h : j = i <;> simp [patch,h]

open Incoming (paySite pay_as band)

theorem compare_price {p f g : ℤ}
    (small : f < 88*p) (pair : 175*p+2 ≤ f+g) :
    price p f g false true true < price p g f true false true := by
  simp only [price,band, Bool.false_eq_true,↓reduceIte, true_and,not_false_eq_true,
    Bool.true_eq_false,ne_eq, and_true]
  split_ifs <;> omega

theorem Records.paid_low (h : Records g A) (good : Incoming.Valid A n) (hi : live A i)
    (lb : 195 ≤ n) {l s b : Bool} (miss : (entry A i).tag l s b = false) :
    (paySite A i true).F l s b < (paySite A i true).F l (!s) b := by
  have on := h.isOn.mp hi
  have step := g.pair on (patch i l false b)
  rw [Cube.updC,Cube.updC] at step
  have high : (entry A i).tag l (!s) b = true := by
    have tags : (entry A i).tag l false b = true ∨ (entry A i).tag l true b = true := by
      rw [h.tags _ hi,h.tags _ hi]
      exact complementary_marks (hn:=hn) step.side g.rules.selected (by omega)
    cases s <;> simp_all only [Bool.not_false,Bool.not_true,Bool.false_eq_true,false_or,or_false]
  have lo : (entry A i).F l s b < 88*(entry A i).p := by
    rw [h.reading _ hi,h.period _ hi]
    suffices g.w (patch i l s b) i < 88*r i by exact_mod_cast this
    by_contra! big
    have := (h.tags _ hi l s b).mpr (Marked.of_long ((g.valid _).bar _ on) big)
    rw [miss] at this
    cases this
  have sum : 175*(entry A i).p+2 ≤ (entry A i).F l s b+(entry A i).F l (!s) b := by
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    have t := (step.side.cost g.rules.selected).1
    have u := Nat.mul_le_mul_right (r i) lb
    norm_cast
    unfold Cube.w
    cases s <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  rw [pay_as (h.eligible good hi),pay_as (h.eligible good hi)]
  simp only [proposed,site,orientedTag,↓reduceIte,Bool.not_not,miss,high]
  rw [h.boost i hi]
  by_cases eq : n = 195
  · rw [decide_eq_true eq]
    exact compare_price lo sum
  have t := ((good.table i hi true).sum l s b).1
  have big := mul_le_mul_of_nonneg_right (show (196:ℤ) ≤ n by omega) (Int.natCast_nonneg (entry A i).p)
  simp only [site,↓reduceIte,Adaptive.Site.H] at t
  simp only [price,decide_eq_false eq,Bool.false_eq_true,false_and,↓reduceIte]
  omega

end Burnside253.Paths.Track
