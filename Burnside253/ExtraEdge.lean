import Burnside253.Pin231Weak
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LyndonForce
import Burnside253.PairedTurn
import Burnside253.Price72

/-! Requests at a missing site matter only when the incoming edge leads
to a common site. The actual chosen bit is needed at every missing site. -/
namespace Burnside253.Incoming
open Adaptive Descending
variable {A B : Chain} {n : ℤ} {R : ℕ → ℕ → Prop} {i j : ℕ} {d : Bool}

def EdgePinned (A : Chain) (n : ℤ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i, live A i → (∀ j, ¬R i j) → solve A n i = false ∧
    ∀ d, ¬silent A i (!d) → (∃ u, R (next i (!d)) u) →
      ∀ k b, request n (walk A i d) k b = !b

theorem Valid.edge_pinned (h : Valid A n) (hn : 195 ≤ n)
    (two : ∀ i, live A i → (∀ j, ¬R i j) → ¬silent A i false → ¬silent A i true →
      ((∃ l r, (entry A i).F l false r ≤ 48*(entry A i).p) ∨
        (∀ l r, (entry A i).F l false r ≤ 72*(entry A i).p)) ∧
        ∀ a b, (paySite A i true).F a false b < (paySite A i true).F a true b)
    (one : ∀ i, live A i → (∀ j, ¬R i j) → ∀ d, ¬silent A i (!d) →
      (∃ l, (site A i d).F l false false ≤ 69*(entry A i).p) ∨
      ∀ l, (site A i d).F l false false ≤ 71*(entry A i).p)
    (bound : ∀ i, live A i → (∀ j, ¬R i j) → ∀ d l, ((∀ j, ¬R (next i (!d)) j) → l = false) →
      (paySite A i d).F l false false < (paySite A i d).F l true false) :
    EdgePinned A n R := by
  have cheapSmall (i : ℕ) (d l : Bool) {a : ℤ} (cap : a ≤ 71)
      (short : (site A i d).F l false false ≤ a*(entry A i).p) :
      (paySite A i d).F l false false ≤ a*(paySite A i d).p := by
    change _ ≤ a*(site A i d).p
    change _ ≤ a*(site A i d).p at short
    have := mul_le_mul_of_nonneg_right cap (Int.natCast_nonneg (site A i d).p)
    have band := pay_band A i d l false false
    dsimp only at band
    omega
  have actual : ∀ i, live A i → (∀ j, ¬R i j) → solve A n i = false := by
    apply descending (A:=A) (P:=fun i => (∀ j, ¬R i j) → solve A n i = false)
    intro i hi ih miss
    obtain ⟨a,b,best⟩ := h.best hi
    unfold Best at best
    have low (d : Bool) (l : Bool) (allowed : allow A n (solve A n) i (!d) l = true) :
        (paySite A i d).F l false false < (paySite A i d).F l true false := by
      by_cases e : (∀ j, ¬R (next i (!d)) j) → l = false
      · exact bound i hi miss d l e
      push Not at e
      have openSide : ¬silent A i (!d) := by
        intro off
        apply e.2
        simpa [allow,off] using allowed
      have on : live A (next i (!d)) := of_not_not (fun q => openSide (.inl q))
      have small : (entry A (next i (!d))).p ≤ (entry A i).p := by
        by_contra! large
        have eq := ih _ on large e.1
        apply e.2
        simpa [allow,openSide,large,eq] using allowed
      have both : ∃ z, (site A i d).F z false false ≤ 71*(entry A i).p := by
        rcases one i hi miss d openSide with ⟨z,sz⟩|all
        · exact ⟨z,by omega⟩
        exact ⟨l,all l⟩
      obtain ⟨z,sz⟩ := both
      have p := cheap_at h.toGood hi d small l z false false
      have sn := cheapSmall i d z (by decide) sz
      have sum := ((pay_good h.toGood hi d).sum l false false).1
      have lp := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (paySite A i d).p)
      simp only [atSite,Site.H,Bool.not_false] at sum p
      omega
    have step : (paySite A i true).F a false b < (paySite A i true).F a true b := by
      by_cases ll : silent A i false
      · have ea : a = false := by simpa [allow,ll] using best.left
        rw [ea,pay_flip A i true,pay_flip A i true]
        exact low false b best.right
      by_cases rr : silent A i true
      · have eb : b = false := by simpa [allow,rr] using best.right
        rw [eb]
        exact low true a best.left
      exact (two i hi miss ll rr).2 a b
    have order := best.low a best.left b best.right false
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [yes] at order
    exact step.not_ge order
  intro i hi miss
  refine ⟨actual i hi miss,?_⟩
  intro d inc hit k b
  by_cases out : silent A i d
  · have pass : (atSite A i d).calc.pass n (phase (atSite A i d) k) b false = (b == false) := by
      have other : (atSite A i d).t.p < (atSite A i d).a →
          ∀ l, (atSite A i d).t.F l false false < (atSite A i d).t.F l (!false) false :=
        fun _ a => bound i hi miss d a (fun no => (no _ hit.choose_spec).elim)
      rcases one i hi miss d inc with ⟨l,sl⟩|small
      · exact paid_one (pay_good h.toGood hi d) (cheap_at h.toGood hi d) hn
          (fun _ => ⟨l,cheapSmall i d l (by decide) sl⟩) other k b
      apply paid_column (pay_good h.toGood hi d) k b _ other
      intro _
      have lo := cheapSmall i d false (by decide) (small false)
      have up := cheapSmall i d true (by decide) (small true)
      have := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (paySite A i d).p)
      rw [sub_mul]
      simp only [atSite]
      omega
    have eq := calc_flat (n:=n) (c:=atSite A i d)
      (fun l z => pay_quiet h.toGood hi out l z false true) (phase (atSite A i d) k) b
    rw [walk_eq hi d,request,ite_eq_left eq,pass]
    cases b <;> rfl
  have both : ¬silent A i false ∧ ¬silent A i true := by
    cases d
    · exact ⟨out,inc⟩
    · exact ⟨inc,out⟩
  obtain ⟨short,all⟩ := two i hi miss both.1 both.2
  rcases short with ⟨l,r,sl⟩|small
  · rw [(h.forced92 hi hn sl all).2]
    cases b <;> rfl
  · rw [(h.forced72 hi (by omega) small).2]
    cases b <;> rfl

theorem Paired.edge_side (h : Paired A B R) (ord : OrderedPairs R) (pin : EdgePinned A n R) (e : R i j)
    (gap : ¬R (next i d) (next j d)) :
    silent A i d ∨ (live A (next i d) ∧ solve A n (next i d) = false ∧
      ∀ k b, request n (walk A (next i d) d) k b = !b) := by
  by_cases on : live A (next i d)
  · by_cases there : ∃ u, R (next i d) u
    · obtain ⟨u,f⟩ := there
      exact .inl (h.silent_gap ord e f gap)
    have s := pin _ on (fun j v => there ⟨j,v⟩)
    by_cases quiet : silent A i d
    · exact .inl quiet
    have back : next (next i d) (!d) = i := by
      have pos := (h.places _ _ e).1.1
      cases d <;> simp [next,Nat.sub_add_cancel pos]
    exact .inr ⟨on,s.1,s.2 d (not_silent_back (h.places _ _ e).1 quiet) ⟨j,by rw [back];exact e⟩⟩
  exact .inl (.inl on)

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

namespace Contact
variable (c : Contact g f x)
include c

theorem edge_sync (h : Records g A) (hf : Records f B)
    (pin : Pinned (relabel A x) n (MatchSites N M (g.v x) Y))
    (pin' : Incoming.EdgePinned B n (fun j i => MatchSites N M (g.v x) Y i j))
    (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    Incoming.Sync (relabel A x) B n (MatchSites N M (g.v x) Y) := by
  have pa := c.paired h hf
  refine ⟨pa.places,pa.period,fun _ _ e => pa.table e,fun _ _ e => c.paid h hf e,
    fun _ _ e d => pa.quiet (d:=d) e,
    ?_,fun _ _ e L U ok _ hl _ => c.tie h hf inj odd hs hk tg tf e L U ok hl⟩
  intro i j e d gap
  exact ⟨pa.fixed_side c.order pin e (d:=d) gap,
    pa.flip.edge_side (fun _ _ _ _ a b => (c.order _ _ _ _ a b).symm) pin' e (d:=d) gap⟩


theorem edge_independent (h : Records g A) (hf : Records f B)
    (ga : Incoming.Valid A n) (gb : Incoming.Valid B n)
    (pin : Pinned (relabel A x) n (MatchSites N M (g.v x) Y))
    (pin' : Incoming.EdgePinned B n (fun j i => MatchSites N M (g.v x) Y i j))
    (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    (g.v (Incoming.solve A n)).w = (f.v (Incoming.solve B n)).w := by
  have same := c.edge_sync h hf pin pin' inj odd hs hk tg tf
  have both : Together (MatchSites N M (g.v x) Y)
      (Incoming.solve (relabel A x) n) (Incoming.solve B n) := by
    refine ⟨fun _ _ e => same.solve_eq (ga.relabel x) gb e,?_,?_⟩
    · intro i active
      by_contra! miss
      have li : live (relabel A x) i := by
        by_contra off
        rw [Incoming.outside off] at active
        contradiction
      rw [(pin i li miss).1] at active
      contradiction
    · intro j active
      by_contra! miss
      have lj : live B j := by
        by_contra off
        rw [Incoming.outside off] at active
        contradiction
      rw [(pin' j lj miss).1] at active
      contradiction
  rw [← (c.after both).1]
  congr 1
  apply g.agree
  intro i hi
  rw [renameBits,ga.relabel_solve x (h.isOn.mpr hi),Descending.swap_swap]

end Contact
end Burnside253.Paths.Track
