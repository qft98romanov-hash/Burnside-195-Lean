-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraRow
import Burnside253.CoreReturn
import Burnside253.HubComputed
import Burnside253.ExtraDouble
import Burnside253.ExtraForce
import Burnside253.NextBudgetCharge
import Burnside253.Gap231Index

/-! Between two neighboring sites with at least one missing site, every hidden
mark forces the interaction to vanish. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain next silent entry site)
open Square (Bar Span)
variable {m n k i j t N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {Y O : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x a b : State} {B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

namespace Contact
variable (c : Contact g f x)
include c

theorem no_hidden_edge [Hub.Stable T] (iy : Index (nextRoots T hn) M q Y) (eqp : q t = q (t+1)) (ix : Index (nextRoots T hn) N p O) (hf : Records f B) (ht : On M t) (hj : On M (t+1))
    (_anyMiss : Missing N M (g.v x) Y t ∨ Missing N M (g.v x) Y (t+1))
    (hi : On N i)
    (l : (Y.s t).start < ((g.v x).s i).start)
    (r : ((g.v x).s i).start < (Y.s (t+1)).start) :
    silent B t true ∧ silent B (t+1) false := by
  classical
  let b : State := fun v => decide ((v = t ∨ v = t+1) ∧
    ∃ i, MatchSites N M (g.v x) Y i v ∧ x i=true)
  have support (v) (_ : On M v) (hit : b v=true) :
      ∃ i, MatchSites N M (g.v x) Y i v := by
    obtain ⟨_,i,m,_⟩ := of_decide_eq_true hit
    exact ⟨i,m⟩
  obtain ⟨a,bits⟩ := MatchBits.of_right f.pin_start support
  have fix (v) (pick : v = t ∨ v = t+1) (i) (hit : MatchSites N M (g.v x) Y i v) :
      x i=b v := by
    rw [Bool.eq_iff_iff]
    simp only [b,decide_eq_true_eq]
    refine ⟨fun yes => ⟨pick,i,hit,yes⟩, ?_⟩
    rintro ⟨_,u,h,e⟩
    rw [hit.left_unique h (g.valid x).toOrdered,e]
  have pos := ht.1
  have long : f.mark b t 30 := by
    apply Marked.of_long ((f.valid b).bar _ ht)
    have cap := (rich_iff_mark.mp (f.rich_unmoved iy (x:=Function.update b (t+1) false) ht
      (by simp [b,show t-1 ≠ t by omega,show t-1 ≠ t+1 by omega]) (by simp))).width
    have loss := (f.equal_loss ht hj (.inl rfl) eqp b).1
    unfold Cube.w at loss
    cases hit : b (t+1)
    · rw [←hit,Function.update_eq_self] at cap
      omega
    rw [←hit,Function.update_eq_self] at loss
    omega
  have long' : f.mark b (t+1) 30 := by
    apply Marked.of_long ((f.valid b).bar _ hj)
    have cap := (rich_iff_mark.mp (f.rich_unmoved iy (x:=Function.update b t false) hj
      (by simp) (by simp [Function.update_of_ne (by omega : t+1+1 ≠ t),b,show t+1+1 ≠ t by omega]))).width
    have loss := (f.equal_loss hj ht (.inr rfl) eqp.symm b).1
    unfold Cube.w at loss
    cases hit : b t
    · rw [←hit,Function.update_eq_self] at cap
      omega
    rw [←hit,Function.update_eq_self] at loss
    omega
  exact c.no_hidden Hub.Stable.mix ix hf bits ht hj long long' (c.room_at bits ht (fix _ (.inl rfl)))
    (c.room_at bits hj (fix _ (.inr rfl)))
    (fix _ (.inl rfl)) (fix _ (.inr rfl)) hi ((c.reverse_start_iff bits hi ht).mp l)
    ((c.start_iff bits hi hj).mp r)

theorem no_exposed [Hub.Stable T] (ix : Index (nextRoots T hn) N p O) (_iy : Index (nextRoots T hn) M q Y)
    (hf : Records f B) (ht : On M (j-1)) (_hv : On M (j+1))
    (left : ¬silent B (j-1) true) (right : ¬silent B j true)
    (miss : Missing N M (g.v x) Y j)
    (lb : 195 ≤ n)
    (mean :
      (∃ r, ((n:ℤ)-44)*((entry B j).p:ℤ) < (entry B j).F false false r + (entry B j).F true false r) ∨
      (∃ l, ((n:ℤ)-44)*((entry B j).p:ℤ) < (entry B j).F l false false + (entry B j).F l false true))
    (all : ∀ l b, (entry B j).F l false b ≤ 48*((entry B j).p:ℤ) →
      (∀ y z, (Incoming.paySite B j true).F y false z < (Incoming.paySite B j true).F y true z) → False) : False := by
  have rev (t : ℕ) (hj : Descending.live B t) (hj' : Descending.live B (t+1)) :
      silent B (t+1) false ↔ silent B t true := by
    simp only [silent,next,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
      Nat.add_sub_cancel,hj,hj',not_true_eq_false,false_or]
    exact and_comm
  have use := rev (j-1) (hf.isOn.mpr ht) (by rw [Nat.sub_add_cancel miss.1.1];exact hf.isOn.mpr miss.1)
  rw [Nat.sub_add_cancel miss.1.1] at use
  obtain ⟨low,tag⟩ := c.short_both Hub.Stable.mix ix hf miss (fun sound => left (use.mp sound)) right
  rcases low with ⟨l,r,small⟩|cap
  · exact all _ _ small (fun a r => hf.paid_low hf.force_valid (hf.isOn.mpr miss.1) lb (tag a r))
  have bound := mul_le_mul_of_nonneg_right (show (195:ℤ) ≤ n by omega)
    (Int.natCast_nonneg (entry B j).p)
  rcases mean with ⟨r,h⟩|⟨l,h⟩
  · rw [sub_mul] at h
    have := cap false r
    have := cap true r
    omega
  rw [sub_mul] at h
  have := cap l false
  have := cap l true
  omega
end Contact
#print axioms Contact.no_exposed
end Burnside253.Paths.Track
