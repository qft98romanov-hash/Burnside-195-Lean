-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewOutput

/-! A final place shorter than 63 periods is completely neutral. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

def Neutral (A : Chain) (n : ℤ) (i : ℕ) : Prop :=
  solve A n i = false ∧ ∀ k b, request n (walk A i true) k b = !b

theorem Valid.short_end (v : Valid A n) (hn : 195 ≤ n) (hi : live A i)
    (last : i = A.length) (short : (entry A i).F false false false < 63*(entry A i).p) :
    Neutral A n i := by
  have g := pay_good v.toGood hi true
  have flatA := paid_of_flat (v.endpoint i hi true (by simp [live,next,last]))
  have short : (paySite A i true).F false false false < 63*(paySite A i true).p := by
    have := pay_band A i true false false false
    simp only [site,↓reduceIte] at this
    change _ < (63:ℤ)*(entry A i).p
    omega
  have low (l b : Bool) : (paySite A i true).F l false b < 84*(paySite A i true).p := by
    have q := g.row l false false false
    change (paySite A i true).F false false false < 63*(paySite A i true).p at short
    cases b
    · omega
    rw [← flatA]
    omega
  have H := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (paySite A i true).p)
  have eq (k : ℕ) (s b : Bool) :
      (atSite A i true).calc.pass n (phase (atSite A i true) k) s b = !s := by
    rw [force_column (s:=false) g]
    · cases s <;> rfl
    · intro _
      change (paySite A i true).F false false false < 63*(paySite A i true).p at short
      have := low false b
      have := low true b
      change (paySite A i true).F _ _ _ + (paySite A i true).F _ _ _ ≤ (n-44)*(paySite A i true).p
      cases b
      · rw [sub_mul];omega
      rw [← flatA,sub_mul];omega
    · intro _ l
      have := low l b
      change 2*(paySite A i true).F _ _ _ ≤ (n-20)*(paySite A i true).p
      rw [sub_mul];omega
  have req (k : ℕ) (b : Bool) : request n (walk A i true) k b = !b := by
    rw [walk_eq hi,request]
    rw [eq,eq,ite_eq_left rfl]
  have chosen := v.accepted hi true
  rw [req] at chosen
  exact ⟨by simpa using chosen,req⟩

private theorem zero_optimal {L S : SetB} {t u : Site} {y : Bool}
    (hy : S y = true) (same : ∀ b s r, t.F b s false = u.F b s r) (s : Bool) :
    optimal t L (fun b => !b) s ↔ optimal u L S s := by
  constructor
  · rintro ⟨l,r,ll,rr,low⟩
    have er : r = false := by simpa using rr
    subst r
    refine ⟨l,y,ll,hy,?_⟩
    intro a ha z _ d
    rw [← same,← same]
    exact low _ ha false rfl d
  · rintro ⟨l,r,ll,rr,low⟩
    refine ⟨l,false,ll,rfl,?_⟩
    intro a ha z hz d
    have ez : z = false := by simpa using hz
    subst z
    rw [same _ _ r,same _ _ y]
    exact low _ ha _ hy d

namespace PrefixMatch
variable (h : PrefixMatch A B u)
    (col : ∀ l s, (entry A u).F l s false = (entry B u).F l s false)
    (lin : linearly A) (lin' : linearly B)
include h col

theorem end_left (lin : linearly A) (lin' : linearly B) :
    flat (site A u false) ↔ flat (site B u false) := by
  constructor
  · intro e
    apply linear_flat lin' h.lastB
    intro s
    change (entry B u).F false s false = (entry B u).F true s false
    rw [← col,← col]
    exact e false s
  · intro e
    apply linear_flat lin h.lastA
    intro s
    change (entry A u).F false s false = (entry A u).F true s false
    rw [col,col]
    exact e false s

variable (paid : ∀ l s, (paySite A u true).F l s false = (paySite B u true).F l s false)
    (flatB : flat (site B u true)) (off : Neutral A n (u+1))
include paid flatB off

omit col in
theorem neutral_last (k : ℕ) (s : Bool) :
    request n (walk A u true) k s = request n (walk B u true) k s := by
  have bit := h.shared_test paid n k s
  rw [walk_eq h.lastA,walk_eq h.lastB,request_flat (c:=atSite B u true) (paid_of_flat flatB)]
  have same := calc_flat (n:=n) (c:=atSite B u true) (paid_of_flat flatB) (phase (atSite B u true) k) s
  rw [← same,← bit,request,show next u true = u+1 from rfl,off.2]
  cases (atSite A u true).calc.pass n (phase (atSite A u true) k) s false <;>
    cases (atSite A u true).calc.pass n (phase (atSite A u true) k) s true <;> decide

omit col in
theorem neutral_ray (lo : 0 < i) (hi : i ≤ u) (k : ℕ) (s : Bool) :
    request n (walk A i true) k s = request n (walk B i true) k s := by
  induction hi using Nat.decreasingInduction generalizing k s with
  | self => exact h.neutral_last paid flatB off k s
  | of_succ i hi ih =>
    rw [walk_eq (h.liveA lo (by omega)),walk_eq (h.liveB lo (by omega)),
      h.cell (by omega),request,request,show next i true = i+1 from rfl,ih (by omega)]


include lin lin'

theorem neutral_step (w : Valid B n)
    (tie : ∀ L R S, (entry A u).tie L R = (entry B u).tie L S)
    (lo : 0 < i) (hi : i ≤ u) : step A n zero i = step B n zero i := by
  have flats (t : ℕ) (le : t ≤ u) :
      flat (site A t false) ↔ flat (site B t false) := by
    rcases le.eq_or_lt with rfl|lt
    · exact h.end_left col lin lin'
    simp only [flat,site,h.read lt]
  have left : allow A n zero i false = allow B n zero i false := by
    have prev : next i false < u := by simp [next];omega
    have sil : silent A i false ↔ silent B i false := by
      have liveEq : live A (next i false) ↔ live B (next i false) := by
        have := h.lastA.2
        have := h.lastB.2
        unfold live;omega
      have nxt : flat (site A (next i false) true) ↔ flat (site B (next i false) true) := by
        simp only [flat,site,h.read prev]
      simp only [silent,liveEq,flats i hi,Bool.not_false,nxt]
    funext b
    simp only [allow_zero,sil,h.period hi,h.period prev.le,h.left prev]
  rcases hi.eq_or_lt with rfl|lt
  · have right : allow A n zero i true = fun b => !b := by
      funext b
      simp only [allow_zero,show next i true = i+1 from rfl,off.2,ite_self]
    let L := allow B n zero i false
    let S := allow B n zero i true
    obtain ⟨y,hy⟩ := w.nonempty zero i true
    have same (b s r) : (entry A i).F b s false = (entry B i).F b s r := by
      rw [col]
      cases r
      · rfl
      exact flatB _ _
    have same' (b s r) : (paySite A i true).F b s false = (paySite B i true).F b s r := by
      rw [paid]
      cases r
      · rfl
      exact paid_of_flat flatB _ _
    have opt := zero_optimal (t:=site A i true) (u:=site B i true) (L:=L) (S:=S) hy same
    have opt' := zero_optimal (L:=L) (S:=S) hy same'
    have e := tie L (fun b => !b) S
    simp only [step,h.lastA,h.lastB,↓reduceIte,left,right]
    change pick _ L (fun b => !b) (basis A i L (fun b => !b)) = pick _ L S (basis B i L S)
    simp only [basis,e,pick,opt,opt']
    rfl
  · have right : allow A n zero i true = allow B n zero i true := by
      have l : live A (next i true) := h.liveA (Nat.succ_pos i) lt
      have r : live B (next i true) := h.liveB (Nat.succ_pos i) lt
      have sil : silent A i true ↔ silent B i true := by
        have nxt : flat (site A i true) ↔ flat (site B i true) := by
          simp only [flat,site,h.read lt]
        simp only [silent,l,r,Bool.not_true,nxt,flats (next i true) lt]
      funext b
      simp only [allow_zero,sil,h.period hi,h.period (i:=next i true) lt,
        h.neutral_ray paid flatB off (i:=next i true) (Nat.succ_pos i) lt]
    simp only [step,h.liveA lo lt.le,h.liveB lo lt.le,↓reduceIte,left,right,pick,
      optimal,basis,site,h.paidAt lt,h.read lt]

end PrefixMatch
end Burnside253.Incoming
