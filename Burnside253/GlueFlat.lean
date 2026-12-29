-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GlueHeads

/-! # A final common table independent of its right neighbour

An ordinary request arriving at this table always terminates there.
At the head itself the allowed sets on the right can differ, since
both select the same column of costs. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i u : ℕ}

theorem request_flat {c : Cell} (flatC : flat c.t) (tail : List Cell)
    (n : ℤ) (j : ℕ) (s : Bool) :
    request n (c::tail) j s = c.calc.pass n (phase c j) s true := by
  rw [request,calc_flat flatC,ite_eq_left rfl]

theorem optimal_flat {t u : Site} {L R S : SetB} (hr : ∃ r, R r = true)
    (hs : ∃ r, S r = true) (table : ∀ l z r r', t.F l z r = u.F l z r') (s : Bool) :
    optimal t L R s ↔ optimal u L S s := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨b,hb⟩ := hs
  constructor
  · rintro ⟨l,a,hl,ha,best⟩
    refine ⟨l,b,hl,hb,?_⟩
    intro x hx y _ z
    rw [← table l s a b,← table x z r y]
    exact best x hx r hr z
  · rintro ⟨l,a,hl,ha,best⟩
    refine ⟨l,r,hl,hr,?_⟩
    intro x hx y _ z
    rw [table l s r a,table x z y b]
    exact best x hx b hb z

theorem paid_is_flat {C : Chain} {j : ℕ} (h : flat (site C j true)) :
    flat (paySite C j true) := by
  intro l s
  by_cases e : eligible C j
  · rw [pay_as e,pay_as e]
    exact (e true l s false true).2.2 (h _ _) (h _ _)
  rw [pay_plain e];exact h _ _

private theorem eligible_of_flat {C E : Chain} {v : ℕ}
    (same : entry C v = entry E v)
    (prev : (entry C (next v false)).p = (entry E (next v false)).p)
    (fl : flat (site C v true)) (e : eligible C v) : eligible E v := by
  intro d l s a b
  have h := e d l s a b
  cases d
  · simpa only [proposed,site,orientedTag,same,prev] using h
  · have fix (t : Bool) : (site C v true).F l t a = (site C v true).F l t b := by
      cases a <;> cases b <;> first | rfl | exact fl _ _ | exact (fl _ _).symm
    have eq := h.2.2 (fix s) (fix (!s))
    have pos := (e true l s a a).1
    simp only [proposed,site,orientedTag,same] at eq h pos ⊢
    exact ⟨h.1,fun _ => by omega,h.2.2⟩


namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem paid_flat (same : entry A u = entry B u) (flatA : flat (site A u true)) :
    (paySite A u true).F = (paySite B u true).F := by
  have prev := h.period (i:=next u false) (by simp [next])
  have flatB : flat (site B u true) := by
    simpa only [flat,site,same] using flatA
  by_cases e : eligible A u
  · have f := eligible_of_flat same prev flatA e
    funext l s b
    rw [pay_as e,pay_as f]
    simp only [proposed,site,orientedTag,same]
  have no := mt (eligible_of_flat same.symm prev.symm flatB) e
  rw [pay_plain e,pay_plain no]
  simp only [site,same]

theorem last_request (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (n : ℤ) (j : ℕ) (s : Bool) :
    request n (walk A u true) j s = request n (walk B u true) j s := by
  have flatB : flat (site B u true) := by
    change ∀ l z, (entry B u).F l z false = (entry B u).F l z true
    rw [← F]
    exact flatA
  rw [walk_eq h.lastA,walk_eq h.lastB,request_flat (c:=atSite A u true) (paid_is_flat flatA),
    request_flat (c:=atSite B u true) (paid_is_flat flatB)]
  have prev : next u (!true) ≤ u := by simp [next]
  have eq : phase (atSite A u true) j = phase (atSite B u true) j := by
    simp only [phase,atSite,paySite,h.period (i:=u) le_rfl,h.period prev]; rfl
  rw [eq]
  apply calc_same (h.period le_rfl) (h.period prev)
  intro l z
  change (paySite A u true).F l z true = (paySite B u true).F l z true
  rw [paid]

/-- A shared column gives the same averaged query test at every counter. -/
theorem shared_test (col : ∀ l s, (paySite A u true).F l s false = (paySite B u true).F l s false)
    (n : ℤ) (j : ℕ) (s : Bool) :
    (atSite A u true).calc.pass n (phase (atSite A u true) j) s false =
    (atSite B u true).calc.pass n (phase (atSite B u true) j) s false := by
  have prev : next u (!true) ≤ u := by simp [next]
  have eq : phase (atSite A u true) j = phase (atSite B u true) j := by
    simp only [phase,atSite,paySite,h.period (i:=u) le_rfl,h.period prev]; rfl
  rw [eq]
  exact calc_same (h.period le_rfl) (h.period prev) col

/-- Every request from the common prefix, including at an arbitrary clock. -/
theorem flat_request (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (lo : 0 < i) (hi : i ≤ u) (n : ℤ) (j : ℕ) (s : Bool) :
    request n (walk A i true) j s = request n (walk B i true) j s := by
  induction hi using Nat.decreasingInduction generalizing j s with
  | self => exact h.last_request F paid flatA n j s
  | of_succ i hi ih =>
    rw [walk_eq (h.liveA lo (by omega)),walk_eq (h.liveB lo (by omega)),
      h.cell (by omega),request,request,show next i true = i+1 from rfl,ih (by omega)]

private theorem table (F : (entry A u).F = (entry B u).F) (hi : i ≤ u) :
    (entry A i).F = (entry B i).F := by
  rcases hi.eq_or_lt with rfl|lt
  · exact F
  · rw [h.read lt]

theorem quiet_through (F : (entry A u).F = (entry B u).F) (hi : i ≤ u) {d : Bool}
    (hn : next i d ≤ u) : silent A i d ↔ silent B i d := by
  have a := h.lastA.2
  have b := h.lastB.2
  have same : live A (next i d) ↔ live B (next i d) := by unfold live;omega
  unfold silent flat site
  rw [same,h.table F hi,h.table F hn]

theorem allow_left (F : (entry A u).F = (entry B u).F) (lo : 0 < i) (hi : i ≤ u) (n : ℤ) :
    allow A n zero i false = allow B n zero i false := by
  have prev : next i false < u := by simp [next];omega
  funext b
  simp only [allow_zero,h.quiet_through F hi prev.le,h.period hi,h.period prev.le,h.left prev]

theorem flat_head (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (lo : 0 < i) (hi : i < u) : EqualHead A B n i i := by
  have sets (d : Bool) : allow A n zero i d = allow B n zero i d := by
    cases d
    · exact h.allow_left F lo hi.le _
    · have nxt : next i true ≤ u := hi
      funext b
      simp only [allow_zero,h.quiet_through F hi.le nxt,h.period hi.le,h.period nxt,
        h.flat_request F paid flatA (show 0 < next i true from Nat.succ_pos _) nxt]
  exact ⟨h.liveA lo hi.le,h.liveB lo hi.le,sets,h.table F hi.le,congrArg (fun c => c.t.F) (h.cell hi true),by rw [h.read hi,sets,sets]⟩

theorem flat_last (v : Valid A n) (w : Valid B n) (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (tie : ∀ L R R' : SetB, (∃ l, L l = true) → (∃ r, R r = true) → (∃ r, R' r = true) →
      (entry A u).tie L R = (entry B u).tie L R') :
    step A n zero u = step B n zero u := by
  have left := h.allow_left F h.lastA.1 le_rfl n
  have eq := tie _ _ _ (v.nonempty zero u false) (v.nonempty zero u true)
    (w.nonempty zero u true)
  have tab (l z r r' : Bool) : (site A u true).F l z r = (site B u true).F l z r' := by
    change (entry A u).F l z r = (entry B u).F l z r'
    rw [← F]
    cases r <;> cases r'
    · rfl
    · exact flatA _ _
    · exact (flatA _ _).symm
    · rfl
  have best := optimal_flat (L:=allow A n zero u false) (v.nonempty zero u true)
    (w.nonempty zero u true) tab
  have tab' (l z r r' : Bool) : (paySite A u true).F l z r = (paySite B u true).F l z r' := by
    rw [←paid]
    cases r <;> cases r' <;> first | rfl | exact paid_is_flat flatA _ _ | exact (paid_is_flat flatA _ _).symm
  have best' := optimal_flat (L:=allow A n zero u false) (v.nonempty zero u true)
    (w.nonempty zero u true) tab'
  simp only [step,basis,h.lastA,h.lastB,↓reduceIte,← left,eq,pick,best,best']

theorem flat_step (v : Valid A n) (w : Valid B n) (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (tie : ∀ L R R' : SetB, (∃ l, L l = true) → (∃ r, R r = true) → (∃ r, R' r = true) →
      (entry A u).tie L R = (entry B u).tie L R') (lo : 0 < i) (hi : i ≤ u) :
    step A n zero i = step B n zero i := by
  rcases hi.eq_or_lt with rfl|lt
  · exact h.flat_last v w F paid flatA tie
  · exact (h.flat_head F paid flatA lo lt).same

end PrefixMatch
end Burnside253.Incoming

