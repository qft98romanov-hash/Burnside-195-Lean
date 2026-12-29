-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingMirror


namespace Burnside253.Incoming
open Adaptive Descending
variable {A : Chain} {n : ℤ} {i : ℕ} {d b r s l : Bool} {x : State}

variable {c : Cell}

theorem paid_column (ht : c.t.Good n) (j : ℕ) (x : Bool)
    (cheap : c.a ≤ c.t.p →
     c.t.F false s b + c.t.F true s b ≤ (n-44)*c.t.p)
    (other : c.t.p < c.a → ∀ l, c.t.F l s b < c.t.F l (!s) b) :
    c.calc.pass n (phase c j) x b = (x == s) := by
  have low (l : Bool) : c.calc.R n l s b + c.calc.level n (phase c j) < 2*c.calc.H n := by
    rcases le_or_gt c.a c.t.p with le|gt
    · have u := cheap le
      rw [sub_mul] at u
      have := (ht.sum false s b).1
      have := (ht.sum true s b).1
      have := ht.pos
      rw [Cell.calc,ite_eq_left le,mixed_R,Site.level,mixed_H]
      simp only [show (mixed c.t).p=c.t.p+c.t.p from rfl,Nat.cast_add,Site.R,Site.H] at *
      split <;> omega
    · have u := other gt l
      have v := u
      simp only [phase,Cell.calc,gt.not_ge,Site.level,Site.R,Site.H,↓reduceIte] at v ⊢
      omega
  by_cases e : x = s
  · subst x
    rw [beq_self_eq_true]
    apply (Site.pass_iff _).mpr
    refine ⟨false,?_⟩
    have h := low false
    unfold Site.level at *
    split at * <;> omega
  · have other : x = !s := by cases x <;> cases s <;> simp_all
    have no : (x == s) = false := by simp [e]
    rw [no,other]
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,ha⟩ := (Site.pass_iff _).mp yes
    have := low a
    have := Site.complement c.calc n a s b
    omega

theorem paid_one (ht : c.t.Good n) (cheap : Cheap c) (hn : 195 ≤ n)
    (small : c.a ≤ c.t.p → ∃ l, c.t.F l s b ≤ 69*c.t.p)
    (large : c.t.p < c.a → ∀ l, c.t.F l s b < c.t.F l (!s) b)
    (j : ℕ) (x : Bool) : c.calc.pass n (phase c j) x b = (x == s) := by
  apply paid_column ht j x _ large
  intro le
  have cst := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg c.t.p)
  obtain ⟨l,hl⟩ := small le
  have p := cheap le (!l) l s b
  rw [sub_mul]
  cases l <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

def Spread (A : Chain) (i : ℕ) : Prop :=
  ∀ {s l b : Bool}, (entry A i).F l s b ≤ 47*(entry A i).p →
    ∀ a r, (paySite A i true).F a s r < (paySite A i true).F a (!s) r

theorem Spread.relabelled (h : Spread A i) (hi : live (relabel A x) i) :
    Spread (relabel A x) i := by
  intro s l b small a r
  rw [relabel_entry hi] at small
  rw [(relabel_mirror A x).pay_words hi,(relabel_mirror A x).pay_words hi,swap_not]
  exact h (s:=swap (x i) s) (l:=swap (x (i-1)) l) (b:=swap (x (i+1)) b) small _ _

theorem Spread.dir (h : Spread A i) (small : (site A i d).F l s b ≤ 47*(site A i d).p)
    (a r : Bool) : (paySite A i d).F a s r < (paySite A i d).F a (!s) r := by
  cases d
  · rw [pay_flip A i false,pay_flip A i false]
    exact h (l:=b) (b:=l) (s:=s) small r a
  · exact h (l:=l) (b:=b) (s:=s) small a r

theorem Valid.force92 (h : Valid A n) (hi : live A i) (hn : 195 ≤ n)
    (small : (site A i d).F l s b ≤ 48*(site A i d).p)
    (all : ∀ a r, (paySite A i d).F a s r < (paySite A i d).F a (!s) r)
    (j : ℕ) (y z : Bool) :
    (atSite A i d).calc.pass n (phase (atSite A i d) j) y z = (y == s) := by
  have ht := pay_good h.toGood hi d
  have paid : (paySite A i d).F l s b ≤ 48*(paySite A i d).p := by
    change _ ≤ (48:ℤ)*(site A i d).p
    have := pay_band A i d l s b
    dsimp only at this
    omega
  apply paid_one ht (cheap_at h.toGood hi d) hn _ (fun _ a => all a z) j y
  intro _
  have := ht.col l s z b
  exact ⟨l,by simp only [atSite];omega⟩

theorem Valid.force208 (h : Valid A n) (hi : live A i) (hn : 195 ≤ n)
    (spread : Spread A i) (small : (site A i d).F l s b ≤ 47*(site A i d).p)
    (j : ℕ) (y z : Bool) :
    (atSite A i d).calc.pass n (phase (atSite A i d) j) y z = (y == s) := by
  exact h.force92 hi hn (l:=l) (b:=b) (by omega) (spread.dir small) j y z

theorem Valid.forced92 (h : Valid A n) (hi : live A i) (hn : 195 ≤ n)
    (small : (entry A i).F l s b ≤ 48*(entry A i).p)
    (bound : ∀ a r, (paySite A i true).F a s r < (paySite A i true).F a (!s) r) :
    solve A n i = s ∧ ∀ d j z, request n (walk A i d) j z = (z == s) := by
  have all (d : Bool) (j : ℕ) (z : Bool) : request n (walk A i d) j z = (z == s) := by
    have eq (a : Bool) : (atSite A i d).calc.pass n (phase (atSite A i d) j) z a =
        (z == s) := by
      cases d
      · exact h.force92 hi hn (d:=false) (l:=b) (b:=l) (s:=s) small (fun u v => by
          rw [pay_flip A i false,pay_flip A i false];exact bound v u) j z a
      · exact h.force92 hi hn (d:=true) (l:=l) (b:=b) (s:=s) small bound j z a
    rw [walk_eq hi d,request,eq,eq];simp
  have yes := h.accepted hi true
  rw [all] at yes
  exact ⟨beq_iff_eq.mp yes,all⟩

theorem Valid.forced208 (h : Valid A n) (hi : live A i) (hn : 195 ≤ n)
    (spread : Spread A i) (small : (entry A i).F l s b ≤ 47*(entry A i).p) :
    solve A n i = s ∧ ∀ d j z, request n (walk A i d) j z = (z == s) := by
  exact h.forced92 hi hn (l:=l) (b:=b) (by omega) (spread small)

theorem Valid.long208 (h : Valid A n) (hi : live A i) (hn : 195 ≤ n)
    (spread : Spread A i) {j : ℕ} {y : Bool}
    (hc : (atSite A i d).calc.Continues n (phase (atSite A i d) j) y) (l s b : Bool) :
    47*(site A i d).p < (site A i d).F l s b := by
  by_contra! low
  exact hc ((h.force208 hi hn spread low j y false).trans (h.force208 hi hn spread low j y true).symm)

end Burnside253.Incoming
