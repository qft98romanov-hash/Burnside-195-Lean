-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingChoice

/-! A relation of matched sites after relabeling. Comparisons never
inspect the unused columns at a boundary where a bit is fixed to zero.
No monotonicity, functionality or bijectivity of the relation is required. -/
namespace Burnside253.Incoming
open Descending Adaptive

def Joint (R : ℕ → ℕ → Prop) (i j : ℕ) (d : Bool) : Prop :=
  R (next i d) (next j d)

def FixedEdge (A : Chain) (n : ℤ) (i : ℕ) (d : Bool) : Prop :=
  silent A i d ∨ (live A (next i d) ∧ solve A n (next i d) = false ∧
    ∀ k b, request n (walk A (next i d) d) k b = !b)

structure Sync (A B : Chain) (n : ℤ) (R : ℕ → ℕ → Prop) : Prop where
  places : ∀ i j, R i j → live A i ∧ live B j
  period : ∀ i j, R i j → (entry A i).p = (entry B j).p
  table : ∀ i j, R i j → ∀ l s r,
    (¬Joint R i j false → l = false) → (¬Joint R i j true → r = false) →
    (entry A i).F l s r = (entry B j).F l s r
  paid : ∀ i j, R i j → ∀ l s r,
    (¬Joint R i j false → l = false) → (¬Joint R i j true → r = false) →
    (paySite A i true).F l s r = (paySite B j true).F l s r
  quiet : ∀ i j, R i j → ∀ d, Joint R i j d → (silent A i d ↔ silent B j d)
  fixed : ∀ i j, R i j → ∀ d, ¬Joint R i j d → FixedEdge A n i d ∧ FixedEdge B n j d
  tie : ∀ i j, R i j → ∀ L U : SetB, (∃ l, L l = true) → (∃ r, U r = true) →
    (¬Joint R i j false → L true = false) → (¬Joint R i j true → U true = false) →
    (entry A i).tie L U = (entry B j).tie L U

variable {A B : Chain} {n : ℤ} {R : ℕ → ℕ → Prop} {i j : ℕ} {d : Bool}

theorem FixedEdge.allow_zero (f : FixedEdge A n i d) (b : Bool) :
    allow A n (solve A n) i d b = !b := by
  rcases f with quiet|⟨_,fixed,stop⟩
  · simp [allow,quiet]
  unfold allow
  rw [fixed,stop]
  cases b <;> simp

theorem FixedEdge.stop (f : FixedEdge A n i d) (g : Valid A n) (hi : live A i)
    (k : ℕ) (s : Bool) :
    request n (walk A i d) k s =
      (atSite A i d).calc.pass n (phase (atSite A i d) k) s false := by
  rw [walk_eq hi,request]
  rcases f with quiet|⟨_,_,endpt⟩
  · have eq : (atSite A i d).calc.pass n (phase (atSite A i d) k) s false =
        (atSite A i d).calc.pass n (phase (atSite A i d) k) s true := by
      exact calc_flat (fun l b => pay_quiet g.toGood hi quiet l b false true) _ _
    rw [ite_eq_left eq]
  · rw [endpt]
    cases (atSite A i d).calc.pass n (phase (atSite A i d) k) s false <;>
      cases (atSite A i d).calc.pass n (phase (atSite A i d) k) s true <;> decide

theorem FixedEdge.of_short (ga : Valid A n) (hn : 210 ≤ n)
    (hi : live A (next i d)) {l r : Bool}
    (low : (entry A (next i d)).F l false r < 52*(entry A (next i d)).p) :
    FixedEdge A n i d := by
  obtain ⟨bit,stop⟩ := ga.forced53 (l:=l) (s:=false) (b:=r) hi hn low
  refine .inr ⟨hi,bit,fun k b => ?_⟩
  rw [stop]
  cases b <;> rfl

namespace Sync
variable (h : Sync A B n R)
include h

theorem back (e : R i j) (d : Bool) : Joint R (next i d) (next j d) (!d) := by
  have l := (h.places _ _ e).1.1
  have r := (h.places _ _ e).2.1
  have undo (z : ℕ) (hz : 0 < z) : next (next z d) (!d) = z := by
    cases d <;> simp [next]
    omega
  rw [Joint,undo i l,undo j r]
  exact e

theorem phase_eq (e : R i j) (inc : Joint R i j (!d)) (k : ℕ) :
    phase (atSite A i d) k = phase (atSite B j d) k := by
  simp only [phase,atSite,paySite,h.period _ _ e,h.period _ _ (show R _ _ from inc)]
  rfl

theorem pass_eq (e : R i j) (inc : Joint R i j (!d)) (k : ℕ) (s b : Bool)
    (ok : ¬Joint R i j d → b = false) :
    (atSite A i d).calc.pass n (phase (atSite A i d) k) s b =
      (atSite B j d).calc.pass n (phase (atSite B j d) k) s b := by
  have p : (atSite A i d).t.p = (atSite B j d).t.p := h.period _ _ e
  have eq (l z : Bool) : (atSite A i d).t.F l z b = (atSite B j d).t.F l z b := by
    cases d
    · rw [atSite,atSite];dsimp only
      rw [pay_flip A i false,pay_flip B j false]
      exact h.paid _ _ e b z l ok (fun no => (no inc).elim)
    · exact h.paid _ _ e l z b (fun no => (no inc).elim) ok
  rw [h.phase_eq e inc]
  exact calc_same p (h.period _ _ (show R _ _ from inc)) eq

theorem request_eq (ga : Valid A n) (gb : Valid B n)
    (e : R i j) (inc : Joint R i j (!d)) (k : ℕ) (s : Bool) :
    request n (walk A i d) k s = request n (walk B j d) k s := by
  suffices aux : ∀ m i j, room A i d < m → R i j → Joint R i j (!d) → ∀ k s,
      request n (walk A i d) k s = request n (walk B j d) k s from
    aux (room A i d+1) _ _ (by omega) e inc k s
  intro m
  induction m with
  | zero => intros;omega
  | succ m ih =>
    intro u v len pair prev z bit
    obtain ⟨hu,hv⟩ := h.places _ _ pair
    by_cases following : Joint R u v d
    · have small : room A (next u d) d < m := by
        unfold live at hu
        cases d <;> simp [room,next] at len ⊢ <;> omega
      have clock : tick (atSite A u d) = tick (atSite B v d) := by
        simp only [tick,atSite,paySite,h.period _ _ pair,h.period _ _ (show R _ _ from prev),
          h.period _ _ (show R _ _ from following)]
        rfl
      have same (b : Bool) := h.pass_eq pair prev z bit b (fun no => (no following).elim)
      rw [walk_eq hu,walk_eq hv,request,request,same,same,clock,
        ih _ _ small following (h.back pair d)]
    · obtain ⟨f,g⟩ := h.fixed u v pair d following
      rw [f.stop ga hu,g.stop gb hv]
      exact h.pass_eq pair prev z bit false (fun _ => rfl)


theorem allow_eq (ga : Valid A n) (gb : Valid B n) (e : R i j)
    (higher : ∀ d, Joint R i j d → (entry A i).p < (entry A (next i d)).p →
      solve A n (next i d) = solve B n (next j d)) (d : Bool) :
    allow A n (solve A n) i d = allow B n (solve B n) j d := by
  funext b
  by_cases out : Joint R i j d
  · have quiet := h.quiet i j e d out
    have query := h.request_eq ga gb out (h.back e d) 0 b
    have q := h.period _ _ (show R _ _ from out)
    by_cases sa : silent A i d
    · simp only [allow,sa,quiet.mp sa,↓reduceIte]
    simp only [allow,sa,mt quiet.mpr sa,↓reduceIte]
    rw [← h.period _ _ e,← q,query]
    split
    · next gt => rw [higher d out gt]
    · rfl
  · obtain ⟨f,g⟩ := h.fixed i j e d out
    rw [f.allow_zero,g.allow_zero]

theorem pick_eq (e : R i j) (L U : SetB) (neL : ∃ l, L l = true) (neU : ∃ r, U r = true)
    (lo : ¬Joint R i j false → L true = false) (hi : ¬Joint R i j true → U true = false) :
    pick (site A i true) L U ((entry A i).tie L U) =
      pick (site B j true) L U ((entry B j).tie L U) := by
  have eq (l b : Bool) (hl : L l = true) (hb : U b = true) (s : Bool) :
      (site A i true).F l s b = (site B j true).F l s b := by
    apply h.table _ _ e
    · intro no
      cases l
      · rfl
      · rw [lo no] at hl
        contradiction
    · intro no
      cases b
      · rfl
      · rw [hi no] at hb
        contradiction
  have opt (s : Bool) : optimal (site A i true) L U s ↔ optimal (site B j true) L U s := by
    constructor
    · rintro ⟨l,b,hl,hb,low⟩
      refine ⟨l,b,hl,hb,fun a ha c hc y => ?_⟩
      rw [← eq _ _ hl hb,← eq _ _ ha hc]
      exact low a ha c hc y
    · rintro ⟨l,b,hl,hb,low⟩
      refine ⟨l,b,hl,hb,fun a ha c hc y => ?_⟩
      rw [eq _ _ hl hb,eq _ _ ha hc]
      exact low a ha c hc y
  rw [h.tie i j e L U neL neU lo hi]
  by_cases good : optimal (site A i true) L U ((entry B j).tie L U)
  · simp only [pick,good,(opt _).mp good,↓reduceIte]
  · simp only [pick,good,mt (opt _).mpr good,↓reduceIte]

theorem full_pick_eq (e : R i j) (L U : SetB) (neL : ∃ l, L l = true) (neU : ∃ r, U r = true)
    (lo : ¬Joint R i j false → L true = false) (hi : ¬Joint R i j true → U true = false) :
    pick (paySite A i true) L U (basis A i L U) =
      pick (paySite B j true) L U (basis B j L U) := by
  have eq (l b : Bool) (hl : L l = true) (hb : U b = true) (s : Bool) :
      (paySite A i true).F l s b = (paySite B j true).F l s b := by
    apply h.paid _ _ e
    · intro no
      cases l
      · rfl
      · rw [lo no] at hl
        contradiction
    · intro no
      cases b
      · rfl
      · rw [hi no] at hb
        contradiction
  have opt (s : Bool) : optimal (paySite A i true) L U s ↔ optimal (paySite B j true) L U s := by
    constructor
    · rintro ⟨l,b,hl,hb,low⟩
      refine ⟨l,b,hl,hb,fun a ha c hc y => ?_⟩
      rw [← eq _ _ hl hb,← eq _ _ ha hc]
      exact low a ha c hc y
    · rintro ⟨l,b,hl,hb,low⟩
      refine ⟨l,b,hl,hb,fun a ha c hc y => ?_⟩
      rw [eq _ _ hl hb,eq _ _ ha hc]
      exact low a ha c hc y
  rw [show basis A i L U = basis B j L U from h.pick_eq e L U neL neU lo hi]
  by_cases good : optimal (paySite A i true) L U (basis B j L U)
  · simp only [pick,good,(opt _).mp good,↓reduceIte]
  · simp only [pick,good,mt (opt _).mpr good,↓reduceIte]

theorem solve_step (ga : Valid A n) (gb : Valid B n) (e : R i j)
    (higher : ∀ d, Joint R i j d → (entry A i).p < (entry A (next i d)).p →
      solve A n (next i d) = solve B n (next j d)) :
    solve A n i = solve B n j := by
  obtain ⟨a,b⟩ := h.places i j e
  rw [Incoming.solve_eq A n i,Incoming.solve_eq B n j]
  simp only [step,a,b,↓reduceIte]
  rw [← h.allow_eq ga gb e higher false,← h.allow_eq ga gb e higher true]
  exact h.full_pick_eq e _ _ (ga.nonempty _ _ _) (ga.nonempty _ _ _)
    (fun no => (h.fixed i j e false no).1.allow_zero true)
    (fun no => (h.fixed i j e true no).1.allow_zero true)

/-- Equality of the selected bits on the entire relation. -/
theorem solve_eq (ga : Valid A n) (gb : Valid B n) {i j : ℕ} (e : R i j) :
    solve A n i = solve B n j := by
  refine descending (A:=A) (P:=fun a => ∀ b, R a b → solve A n a = solve B n b)
    ?_ i (h.places _ _ e).1 j e
  intro a _ ih b ab
  apply h.solve_step ga gb ab
  intro d joint gt
  exact ih _ (h.places _ _ joint).1 gt _ joint

end Sync
end Burnside253.Incoming
