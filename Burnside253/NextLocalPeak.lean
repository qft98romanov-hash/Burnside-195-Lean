-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextPeak
import Burnside253.IncomingSmall

namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}
    {R : ℕ → ℕ → Prop}

theorem continued_center {c : Site} {s : Bool} (g : c.Good n)
    (run : c.Continues n true s) (i : Bool) :
    ∃ l r, (n-20)*(c.p:ℤ) < 2*c.F l i r := by
  obtain ⟨⟨r,l,yes⟩,b,no⟩ := Site.sides run
  by_cases h : i = s
  · subst i
    have y := no l
    have := (g.sum l s b).1
    refine ⟨l,b,?_⟩
    rw [sub_mul]
    unfold Site.level Site.R at y
    unfold Site.H at y this
    simp only [↓reduceIte] at y; omega
  have eq : i = !s := by cases i <;> cases s <;> simp_all
  have := (g.sum l s r).1
  refine ⟨l,r,?_⟩
  rw [eq,sub_mul]
  unfold Site.level Site.R at yes
  unfold Site.H at yes this
  simp only [↓reduceIte] at yes; omega


theorem peak_mean {c : Site} {s : Bool} (ok : c.Good n)
    {l r : Bool} (peak : (n-21)*(c.p:ℤ) < 2*c.F l s r) :
    ∃ y, (n-44)*(c.p:ℤ) < c.F false s y + c.F true s y := by
  refine ⟨r,?_⟩
  have := ok.row l (!l) s r
  rw [sub_mul] at peak ⊢
  cases l <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega

theorem continue_mean {c : Cell} {j : ℕ} {s : Bool} (ht : c.t.Good n)
    (run : c.calc.Continues n (phase c j) s) (i : Bool) :
    ∃ y, (n-44)*(c.t.p:ℤ) < c.t.F false i y + c.t.F true i y := by
  by_cases le : c.a ≤ c.t.p
  · obtain ⟨_,r,e⟩ := continued_peak (good_calc ht) run i
    rw [show c.calc = mixed c.t from ite_eq_left le] at e
    simp only [mixed,Nat.cast_add,mul_add] at e
    exact ⟨r,by omega⟩
  rw [show c.calc = c.t from ite_eq_right le,show phase c j = true from ite_eq_right le] at run
  obtain ⟨l,r,e⟩ := continued_center ht run i
  exact peak_mean (l:=l) (r:=r) ht (by rw [sub_mul] at e ⊢; omega)

theorem Valid.from_mean (v : Valid A n) (hi : live A i) {s : Bool}
    (big : ∃ r, (n-44)*((entry A i).p:ℤ) <
      (paySite A i true).F false s r + (paySite A i true).F true s r) :
    ∃ r, (n-44)*((entry A i).p:ℤ) < (entry A i).F false s r + (entry A i).F true s r := by
  by_cases ok : 196 ≤ n
  · rw [pay_unchanged v.toGood hi ok] at big; exact big
  obtain ⟨r,big⟩ := big
  refine ⟨r,?_⟩
  have h := mul_le_mul_of_nonneg_right (show n-44 ≤ 151 by omega) (Int.natCast_nonneg (entry A i).p)
  have row (l b : Bool) := (v.table i hi true).row l b s r
  have x := row false true
  have y := row true false
  simp only [site,↓reduceIte,Site.H] at x y
  rcases pay_band A i true false s r with eq|ex
  · rw [eq] at big
    rcases pay_band A i true true s r with e|ex
    · rw [e] at big; exact big
    have low : 87*((entry A i).p:ℤ) < (entry A i).F true s r := ex.1
    omega
  have low : 87*((entry A i).p:ℤ) < (entry A i).F false s r := ex.1
  omega

theorem PrefixMatch.seen_mean (h : PrefixMatch A B u)
    (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lo : 0 < i) (hi : i < u) (ch : Seen A B n i)
    :
    ∃ r, (n-44)*((entry A i).p:ℤ) < (entry A i).F false (solve A n i) r + (entry A i).F true (solve A n i) r := by
  rcases ch with head|test
  · obtain ⟨l,r,large⟩ := best_peak w (h.liveB lo hi.le)
    refine peak_mean (s:=solve A n i) (v.table _ (h.liveA lo hi.le) true) (l:=l) (r:=r) ?_
    change (n-21)*((entry A i).p:ℤ) < 2*(entry A i).F l (solve A n i) r
    rw [head.1,h.read hi]
    rw [zero_iff.mpr fixed] at large
    simp only [zero,Bool.not_false] at large
    rw [sub_mul] at large ⊢
    omega
  obtain ⟨⟨k,_,go⟩,_⟩ := h.test_more lo hi test
  have live' := h.liveA lo hi.le
  apply Valid.from_mean v live'
  exact continue_mean (pay_good v.toGood live' true) go (solve A n i)

end Burnside253.Incoming


namespace Burnside253.Paths.Track.Records
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N M K u j i t a : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ}
    {A B C : Chain} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn M q O'} {l : Cube T (withRoots T) hn K v Y}

theorem Trimmed.mean {z : ℤ} (trim : Trimmed A B u) (a : Incoming.Valid A z)
    (b : Incoming.Valid B z) (fixed : Incoming.ZeroTest B z) (ch : Incoming.Seen A B z u)
    :
    ∃ r, (z-44)*((entry A u).p:ℤ) < (entry A u).F false (Incoming.solve A z u) r + (entry A u).F true (Incoming.solve A z u) r := by
  rcases ch with head|test
  · obtain ⟨l,r,large⟩ := Incoming.best_peak b trim.pref.lastB
    refine Incoming.peak_mean (s:=Incoming.solve A z u) (a.table _ trim.pref.lastA true) (l:=l) (r:=false) ?_
    change (z-21)*((entry A u).p:ℤ) < 2*(entry A u).F l (Incoming.solve A z u) false
    rw [head.1,trim.col,trim.pref.period (i:=u) le_rfl]
    rw [Incoming.zero_iff.mpr fixed] at large
    have eq : (entry B u).F l true false = (entry B u).F l true r := by
      cases r
      · rfl
      exact trim.flatB l true
    simp only [zero,Bool.not_false] at large
    rw [eq,sub_mul]
    rw [sub_mul] at large
    omega
  obtain ⟨k,_,go⟩ := trim.continues test
  have live' := trim.pref.lastA
  apply Incoming.Valid.from_mean a live'
  exact Incoming.continue_mean (Incoming.pay_good a.toGood live' true) go
    (Incoming.solve A z u)

variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf

theorem viewer_mean [Forward ix L.length] [Forward iy L.length] (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length) (lo : i ≤ j) (hi : j < u)
    :
    ∃ r, ((n:ℤ)-44)*((entry A j).p:ℤ) < (entry A j).F false (Incoming.solve A n j) r + (entry A j).F true (Incoming.solve A n j) r := by
  have pos := first.1.1.trans_le lo
  have common {z : ℕ} (pref : Incoming.PrefixMatch A B z) (hz : j < z) :=
    pref.seen_mean h.force_valid hf.force_valid fixed pos hz
      (pref.seen_all fixed first.1.1 (h.head first) lo hz)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.1.ne'
  rcases h.viewer_tables hf ix iy ex ey tg tf hu (by omega) room with pref|trim
  · exact common pref hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · exact trim.mean h.force_valid hf.force_valid fixed
      (trim.seen h.linear hf.linear fixed first.1.1 (h.head first) lo)
  exact common trim.pref lt

end Burnside253.Paths.Track.Records

