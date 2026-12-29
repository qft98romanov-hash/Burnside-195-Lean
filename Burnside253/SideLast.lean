-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideBoth

/-! The last common place. In the fixed chart its unturned reading
may grow when the right neighbour turns. Only shortening matters. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i u : ℕ}

theorem price_keep {p f g y : ℤ} {a b c : Bool}
    (sum : 175*p+2 ≤ f+g) (mark : a = true ∨ b = true)
    (low : price p f y a c true ≤ price p g f b a true) :
    price p f g a b true ≤ price p f y a c true := by
  cases a
  · have hb := mark.resolve_left (by decide)
    subst b
    have alt : price p f y false c true = f ∨ price p f y false c true = 87*p+2 := by
      unfold price
      split_ifs <;> simp_all
    rcases alt with e|e
    · rw [e]
      rcases price_band (p:=p) (f:=f) (g:=g) (a:=false) (b:=true) (on:=true) with h|h
      · exact h.le
      exact (h.2.2.2.2.2.2.1 rfl).le
    rw [e]
    have val := price_band (p:=p) (f:=f) (g:=y) (a:=false) (b:=c) (on:=true)
    simp only [price,band] at *
    split_ifs at e ⊢ <;> simp_all <;> omega
  · have up : f ≤ price p f y true c true := by
      rcases price_band (p:=p) (f:=f) (g:=y) (a:=true) (b:=c) (on:=true) with h|h
      · exact h.ge
      exact h.2.2.2.2.2.2.2 rfl
    by_cases h : band p f g ∧ true ≠ b
    · have m : band p g f ∧ b ≠ true := by
        unfold band at *;exact ⟨⟨by omega,by omega,by omega⟩,Ne.symm h.2⟩
      have pk : price p g f b true true = 87*p+2 := by
        rw [price,ite_eq_left (And.intro rfl m),ite_eq_right m.2]
      rw [pk] at low
      unfold band at h
      omega
    rw [price,ite_eq_right (fun z => h z.2)]
    simp only [Bool.true_eq_false,false_and,and_false,↓reduceIte];exact up

theorem pick_last {t v : Site} {L R S : SetB} {fav favA : Bool}
    (table : ∀ l z r, t.F l z r = v.F l z false)
    (keep : ∀ l b, S b = true → v.F l false b ≤ v.F l true false → v.F l false false ≤ v.F l false b)
    (zeroS : S false = true) (non : ∃ b, R b = true)
    (opt : optimal v L S false) (fixed : pick v L S fav = false)
    (prefer : favA = true → fav = true) :
    pick t L R favA = false := by
  obtain ⟨b,ok⟩ := non
  obtain ⟨l,r,hl,hr,minimal⟩ := opt
  have hold : optimal t L R false := by
    refine ⟨l,b,hl,ok,?_⟩
    intro j hj a _ z
    rw [table,table]
    exact (keep _ _ hr (minimal l hl false zeroS true)).trans (minimal _ hj false zeroS z)
  cases fav
  · have fs : favA = false := by cases favA <;> simp_all
    simp [fs,pick,hold]
  have no : ¬optimal t L R true := by
    rintro ⟨j,d,hj,hd,low⟩
    have alt : optimal v L S true := by
      refine ⟨j,false,hj,zeroS,?_⟩
      intro i hi a ha z
      have key := low _ hl b ok false
      rw [table,table] at key
      exact key.trans ((keep _ _ hr (minimal l hl false zeroS true)).trans (minimal _ hi _ ha z))
    simp [pick,alt] at fixed
  cases favA <;> simp [pick,no,hold]

namespace PrefixMatch
variable (h : PrefixMatch A B u)
    (col : ∀ l s, (entry A u).F l s false = (entry B u).F l s false)
    (paid : ∀ l s, (paySite A u true).F l s false = (paySite B u true).F l s false)
    (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (flatA : flat (site A u true))
    (keep : ∀ l b, allow B n zero u true b = true →
       (entry B u).F l false false ≤ (entry B u).F l false b)
    (good : ∀ l b, allow B n zero u true b = true →
       (paySite B u true).F l false b ≤ (paySite B u true).F l true false →
       (paySite B u true).F l false false ≤ (paySite B u true).F l false b)
include h paid v w fixed flatA good

theorem accept_last (big : (entry A u).p < (entry A (u-1)).p)
    (bit : solve A n u = true) : BothAt A n u ∧ BothAt B n u := by
  have a := v.accepted h.lastA true
  rw [bit] at a
  have eq (l s r : Bool) : (paySite A u true).F l s r = (paySite B u true).F l s false := by
    rw [←paid];cases r
    · rfl
    exact (paid_of_flat flatA l s).symm
  constructor
  · intro s
    cases s
    swap
    · exact a
    obtain ⟨l,b,low⟩ := w.best h.lastB
    unfold Best at low
    rw [zero_iff.mpr fixed] at low
    have test := low.low l low.left false (w.right_zero fixed _) true
    obtain ⟨r,pass⟩ := admitted (v.walk_good (next u true) true)
    rw [walk_eq h.lastA]
    apply winner_large (c:=atSite A u true) big (l:=l) _ pass
    change (paySite A u true).F l false r ≤ (paySite A u true).F l true r
    rw [eq,eq]
    exact (good _ _ low.right test).trans test
  · intro s
    cases s
    · exact w.accept_zero fixed _
    obtain ⟨l,b,low⟩ := v.best h.lastA
    unfold Best at low
    rw [bit] at low
    have test := low.low l low.left b low.right false
    change (paySite A u true).F l true b ≤ (paySite A u true).F l false b at test
    rw [eq,eq] at test
    rw [walk_eq h.lastB]
    have big' : (entry B u).p < (entry B (u-1)).p := by
      rw [←h.period le_rfl,←h.period (i:=u-1) (by omega)]
      exact big
    exact winner_large (c:=atSite B u true) (l:=l) (b:=false)
      big' test (w.accept_zero fixed _)

include col keep in
theorem last_off (lin : linearly A) (lin' : linearly B)
    (tie : ∀ L R S, (entry A u).tie L R = (entry B u).tie L S) :
    solve A n u = false := by
  by_contra! changed
  have pos := h.lastA.1
  have head : (entry A (u-1)).p ≤ (entry A u).p ∨ solve A n (u-1) = false := by
    rcases le_or_gt (entry A (u-1)).p (entry A u).p with le|lt
    · exact .inl le
    right
    obtain ⟨aa,bb⟩ := h.accept_last paid v w fixed flatA good lt (Bool.eq_true_of_not_eq_false changed)
    apply h.previous_off col lin lin' v w fixed (by omega)
    · rw [Nat.sub_add_cancel pos];exact lt.le
    · rwa [Nat.sub_add_cancel pos]
    · rwa [Nat.sub_add_cancel pos]
  have ls := h.left_same col lin lin' le_rfl head
  have old := w.optimal_bit h.lastB
  unfold achieves at old
  rw [zero_iff.mpr fixed] at old
  have hold := fixed u h.lastB
  simp only [step,h.lastB,↓reduceIte] at hold
  apply changed
  rw [solve_eq]
  simp only [step,h.lastA,↓reduceIte,ls]
  refine pick_last ?_ good (w.right_zero fixed _) (v.nonempty _ _ _) old hold ?_
  · intro l s r
    rw [←paid]
    cases r
    · rfl
    exact (paid_of_flat flatA l s).symm
  intro win
  by_contra! bad
  have off := Bool.eq_false_iff.mpr bad
  have opt : optimal (site B u true) (allow B n zero u false) (allow B n zero u true) false := by
    obtain ⟨l,r,low⟩ := pick_minimum (site B u true)
      (w.nonempty zero u false) (w.nonempty zero u true)
      ((entry B u).tie (allow B n zero u false) (allow B n zero u true))
    unfold basis at off
    rw [off] at low
    exact ⟨l,r,low.left,low.right,low.low⟩
  have cancel : basis A u (allow B n zero u false) (allow A n (solve A n) u true) = false := by
    unfold basis at off ⊢
    refine pick_last ?_ (fun l b a _ => keep l b a) (w.right_zero fixed _) (v.nonempty _ _ _) opt off ?_
    · intro l s r
      change (entry A u).F l s r = (entry B u).F l s false
      rw [←col]
      cases r
      · rfl
      exact (flatA l s).symm
    · rw [tie _ _ (allow B n zero u true)]
      exact id
  exact Bool.noConfusion (cancel.symm.trans win)

end PrefixMatch
end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain entry site orientedTag live flat)
open Incoming (paySite pay_as proposed price)
open Cube (patch)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D D' : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D' hn M q Y}

theorem Records.paid_keep (h : Records g A) (hi : live A i)
    {l r : Bool} (keep : (entry A i).F l false false = (entry A i).F l false r)
    (test : (paySite A i true).F l false r ≤ (paySite A i true).F l true false) :
    (paySite A i true).F l false false ≤ (paySite A i true).F l false r := by
  have tag : (entry A i).tag l false false = (entry A i).tag l false r :=
    (h.variation hi true l false false r).flat keep
  have el := h.eligible h.force_valid hi
  rw [pay_as el,pay_as el] at test ⊢
  simp only [proposed,site,orientedTag,↓reduceIte,h.boost _ hi,← keep,← tag] at test ⊢
  by_cases eq : n = 195
  swap
  · simp [price,eq]
  rw [decide_eq_true eq] at test ⊢
  have on := h.isOn.mp hi
  have step := g.pair on (patch i l false false)
  rw [Cube.updC,Cube.updC] at step
  apply Incoming.price_keep _ _ test
  · rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    have t := (step.side.cost g.rules.selected).1
    have u := Nat.mul_le_mul_right (p i) eq.ge
    norm_cast
    unfold Cube.w
    omega
  rw [h.tags _ hi,h.tags _ hi]
  exact complementary_marks (hn:=hn) step.side g.rules.selected (by omega)

theorem Records.paid_col (h : Records g A) (hf : Records f B)
    (pref : Incoming.PrefixMatch A B i)
    (cols : ∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i)
    (tags : ∀ l s, g.mark (patch i l s false) i 87 ↔ f.mark (patch i l s false) i 87)
    (l s : Bool) :
    (paySite A i true).F l s false = (paySite B i true).F l s false := by
  have tag (b : Bool) : (entry A i).tag l b false = (entry B i).tag l b false :=
    Bool.eq_iff_iff.mpr ((h.tags _ pref.lastA _ _ _).trans
      ((tags _ _).trans (hf.tags _ pref.lastB _ _ _).symm))
  rw [pay_as (h.eligible h.force_valid pref.lastA),pay_as (hf.eligible hf.force_valid pref.lastB)]
  simp only [proposed,site,orientedTag,↓reduceIte,tag,h.reading _ pref.lastA,
    hf.reading _ pref.lastB,h.boost _ pref.lastA,hf.boost _ pref.lastB,cols,pref.period (i:=i) le_rfl]

theorem Records.last_from_columns (h : Records g A) (hf : Records f B)
    (pref : Incoming.PrefixMatch A B i) (fixed : Incoming.ZeroTest B n)
    (cols : ∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i)
    (tags : ∀ l s, g.mark (patch i l s false) i 87 ↔ f.mark (patch i l s false) i 87)
    (flatA : flat (site A i true))
    (keep : ∀ l r, Incoming.allow B n zero i true r = true →
      (entry B i).F l false false = (entry B i).F l false r)
    (tie : ∀ L R S, (entry A i).tie L R = (entry B i).tie L S) :
    Incoming.solve A n i = false := by
  have col (l s : Bool) : (entry A i).F l s false = (entry B i).F l s false := by
    rw [h.reading _ pref.lastA,hf.reading _ pref.lastB,cols]
  exact pref.last_off col (h.paid_col hf pref cols tags) h.force_valid hf.force_valid fixed flatA
    (fun l r hr => (keep l r hr).le)
    (fun l r hr => hf.paid_keep pref.lastB (keep l r hr)) h.linear hf.linear tie

end Burnside253.Paths.Track
