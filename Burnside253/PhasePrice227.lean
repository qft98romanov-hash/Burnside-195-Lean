-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PhasePrice
import Burnside253.CornerChain

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry site orientedTag live State)
open Incoming (Variation price proposed eligible)
variable {m n k N i j p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {I J : Span} {X Y : Config m} {r : ℕ → ℕ}
    {O : Config m} {A : Chain} {g : Cube227 T D hn N r O}

open Cube (patch)
namespace Cube227
variable (g : Cube227 T D hn N r O)

theorem mark_far (hi : On N i) (hj : On N j) (away : j+1 < i ∨ i+1 < j)
    (x : State) : g.mark (Function.update x j false) i 87 ↔ g.mark (Function.update x j true) i 87 := by
  have e := g.pair hj x
  have eq := g.far hi hj away x
  unfold mark
  rcases away with lt|gt
  · exact Marked.equal_back ((g.valid _).bar _ hi) ((g.valid _).bar _ hi)
      (e.right _ hi (by omega)) eq g.rules.selected
  · exact Marked.equal_front ((g.valid _).bar _ hi) ((g.valid _).bar _ hi)
      (e.left _ hi (by omega)) eq

theorem mark_reduce (hi : On N i) (x : State) :
    g.mark x i 87 ↔ g.mark (patch i (x (i-1)) (x i) (x (i+1))) i 87 := by
  by_cases h : ∃ j ∈ active N x, j+1 < i ∨ i+1 < j
  · obtain ⟨j,mj,away⟩ := h
    obtain ⟨hj,hx⟩ := mem_active.mp mj
    have eq := g.mark_far hi hj away x
    rw [← hx,Function.update_eq_self] at eq
    rw [← eq,mark_reduce hi (Function.update x j false)]
    rw [Function.update_of_ne (show i-1 ≠ j by omega),Function.update_of_ne (show i ≠ j by omega),
      Function.update_of_ne (show i+1 ≠ j by omega)]
  · have same : g.v x = g.v (patch i (x (i-1)) (x i) (x (i+1))) := by
      apply g.agree
      intro j hj
      simp only [patch]
      split_ifs with e f d
      · rw [e]
      · rw [f]
      · rw [d]
      by_contra! bad
      have y : x j = true := by cases k : x j <;> simp_all
      exact h ⟨j,mem_active.mpr ⟨hj,y⟩,by omega⟩
    unfold mark
    rw [same]
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

end Cube227

theorem Records227.tag_at {g : Cube227 T D hn N r O} (h : Records227 g A)
    (hi : On N i) (x : State) : (entry A i).tag (x (i-1)) (x i) (x (i+1)) = true ↔ g.mark x i 87 :=
  (h.tags _ (h.isOn.mpr hi) _ _ _).trans (g.mark_reduce hi x).symm


theorem Records227.variation (h : Records227 g A) (hi : live A i) (d l s a b : Bool) :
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

theorem Records227.eligible (h : Records227 g A) (good : Incoming.Valid A n) (hi : live A i) :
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


open Incoming (paySite pay_as band)

theorem Records227.paid_low (h : Records227 g A) (good : Incoming.Valid A n) (hi : live A i)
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
    unfold Cube227.w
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
