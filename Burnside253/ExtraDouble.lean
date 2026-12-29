-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraRow
import Burnside253.ExtraForce
import Burnside253.HeavyGap

/-! If both incident edges matter, reset their vertices to the old sources.
Each active endpoint of the gap then has a protecting intervening bar. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain live next silent entry site)
open Square (Bar Span)
open GapShield
variable {m n k i j t N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {Y O : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x a b : State} {B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

namespace Contact
variable (c : Contact g f x)
include c

private theorem short_between (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : Missing N M (g.v x) Y (j+1)) (bits : MatchBits N M (g.v x) Y a b)
    (ht : On M j) (hu : On M (j+2))
    (l : ¬silent B (j+1) false) (r : ¬silent B (j+1) true)
    (large : b j = true → f.w b j + 31*q j ≤ n*q j + 2)
    (large' : b (j+2) = true → f.w b (j+2) + 31*q (j+2) ≤ n*q (j+2) + 2)
    (off : ∀ i, MatchSites N M (g.v x) Y i j → x i = b j)
    (off' : ∀ i, MatchSites N M (g.v x) Y i (j+2) → x i = b (j+2))
    (lo : 47*q j ≤ ((f.v b).s j).width)
    (up : 47*q (j+2) ≤ ((f.v b).s (j+2)).width)
    (mark : f.mark b (j+1) 47) :
    ∀ y, y (j+1) = false → f.w y (j+1) < 72*q (j+1) := by
  have big : 47*q (j+1) ≤ f.w b (j+1) := Marked.width mark
  obtain ⟨u,gap,_⟩ := c.unmatched_gap ix hj.1 hj.2 bits
  have bj := (f.valid b).bar _ hj.1
  have bt := (f.valid b).bar _ ht
  have bu := (f.valid b).bar _ hu
  rw [←(c.after_iff bits).1] at bj bt bu
  have bj0 : b (j+1) = false := by
    by_contra! no
    obtain ⟨i,h⟩ := bits.2.2 _ hj.1 (Bool.eq_true_of_not_eq_false no)
    exact hj.2 _ h
  have long : f.mark b j 30 := Marked.of_long ((f.valid b).bar _ ht) (by omega)
  have long' : f.mark b (j+2) 30 := Marked.of_long ((f.valid b).bar _ hu) (by omega)
  have lt : f.mark b (j+1) 30 := Marked.of_long ((f.valid b).bar _ hj.1)
    (by unfold Cube.w at big;omega)
  have no_eq (v t) (hv : On N v ∧ v ∈ active N (renameBits x a)) (ht : On M t)
      (off : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t) :
      ((g.v (renameBits x a)).s v).start ≠ ((f.v b).s t).start := by
    intro e
    have h := ((c.after_iff bits).2 v t).mpr ⟨hv.1,ht,e⟩
    have on := (mem_active.mp hv.2).2
    rw [renameBits,bits.1 _ _ h,off _ h] at on
    cases e' : b t <;> rw [e'] at on <;> contradiction
  unfold Cube.mark at mark
  rw [←(c.after_iff bits).1] at mark
  have buffer : Cut49.Buffered (nextRoots T hn) (active N (renameBits x a)) u
      (g.v (renameBits x a)) ((f.v b).s (j+1)) := by
    constructor
    · intro i hit before
      have act : On N i ∧ i ∈ active N (renameBits x a) := ⟨(mem_active.mp hit).1,hit⟩
      rcases lt_or_gt_of_ne (no_eq i j act ht off) with left|right
      · exact ⟨_,_,bt,left,(f.valid b).lt _ _ ht hj.1 (by omega),lo⟩
      exact (l (c.no_hidden mix ix hf bits ht hj.1 long lt large (by simp [bj0]) off
        (fun i h => (hj.2 i h).elim) act.1 right (gap.left _ act.1 before)).2).elim
    · intro i hit after
      have act : On N i ∧ i ∈ active N (renameBits x a) := ⟨(mem_active.mp hit).1,hit⟩
      rcases lt_or_gt_of_ne (no_eq i (j+2) act hu off') with left|right
      · exact (r (c.no_hidden mix ix hf bits hj.1 hu lt long' (by simp [bj0]) large'
          (fun i h => (hj.2 i h).elim) off' act.1 (gap.right _ act.1 after) left).1).elim
      exact ⟨_,_,bu,(f.valid b).lt _ _ hj.1 hu (by omega),right,up⟩
  obtain ⟨small,heavy⟩ := Cut49.buffered_heavy g ix mix _ gap mark buffer
  rw [(c.after_iff bits).1] at heavy
  intro y same
  exact f.blocked_row mix hj.1 (x:=b) small heavy y (same.trans bj0.symm)

theorem short_both (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : Missing N M (g.v x) Y j) (left : ¬silent B j false) (right : ¬silent B j true) :
    ((∃ l r, (entry B j).F l false r ≤ 48*(entry B j).p) ∨
      (∀ l r, (entry B j).F l false r ≤ 72*(entry B j).p)) ∧
    ∀ u v, (entry B j).tag u false v = false := by
  obtain _|j := j
  · exact (Nat.lt_irrefl _ hj.1.1).elim
  have ht : On M j := hf.isOn.mp (of_not_not fun no => left (.inl no))
  have hu : On M (j+2) := hf.isOn.mp (of_not_not fun no => right (.inl no))
  have choice (t) : ∃ l : Bool, (∀ i, MatchSites N M (g.v x) Y i t → x i = l) ∧
      (Missing N M (g.v x) Y t → l = false) := by
    by_cases hit : ∃ i, MatchSites N M (g.v x) Y i t
    · obtain ⟨i,h⟩ := hit
      refine ⟨x i,?_,fun no => (no.2 i h).elim⟩
      intro u hu
      rw [hu.left_unique h (g.valid x).toOrdered]
    · exact ⟨false,fun i h => (hit ⟨i,h⟩).elim,fun _ => rfl⟩
  obtain ⟨l,fl,ol⟩ := choice j
  obtain ⟨r,fr,or'⟩ := choice (j+2)
  let b := Cube.patch (j+1) l false r
  have support (i) (hi : On M i) (on : b i = true) :
      ∃ u, MatchSites N M (g.v x) Y u i := by
    by_contra! miss
    have h : Missing N M (g.v x) Y i := ⟨hi,miss⟩
    simp only [b,Cube.patch,Nat.add_sub_cancel] at on
    split at on
    · contradiction
    split at on
    · next eq => rw [ol (eq ▸ h)] at on; contradiction
    split at on
    · next eq => rw [or' (eq ▸ h)] at on; contradiction
    contradiction
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start support
  have atL : ∀ i, MatchSites N M (g.v x) Y i j → x i = b j := by
    simpa [b,Cube.patch] using fl
  have atR : ∀ i, MatchSites N M (g.v x) Y i (j+2) → x i = b (j+2) := by
    simpa [b,Cube.patch] using fr
  have on := hf.isOn.mpr hj.1
  by_cases missing : f.mark b (j+1) 47
  · have nz := ht.1
    have lo := f.off_wide (b:=b) ht (by simp [b,Cube.patch,show j-1 ≠ j+1 by omega,
      show j-1 ≠ j by omega,show j-1 ≠ j+1+1 by omega]) (by simp [b,Cube.patch])
    have up := f.off_wide (b:=b) hu (by simp [b,Cube.patch]) (by simp [b,Cube.patch,show j+2+1 ≠ j by omega])
    have all := c.short_between mix ix hf hj ab ht hu left right
      (c.room_at ab ht atL) (c.room_at ab hu atR) atL atR lo up missing
    refine ⟨.inr ?_,?_⟩
    · intro z y
      rw [hf.reading _ on,hf.period _ on]
      have w := all (Cube.patch (j+1) z false y) (by simp [Cube.patch])
      exact_mod_cast w.le
    · intro z y
      rw [Bool.eq_false_iff,Ne,hf.tags _ on]
      intro mark
      have w := all (Cube.patch (j+1) z false y) (by simp [Cube.patch])
      have high : 87*q (j+1) ≤ f.w (Cube.patch (j+1) z false y) (j+1) := Marked.width mark
      omega
  have all := hf.untagged hj.1 missing
  rw [show b (j+1) = false by simp [b,Cube.patch]] at all
  refine ⟨.inl ⟨l,r,?_⟩,all⟩
  rw [hf.reading _ on,hf.period _ on]
  have short : f.w b (j+1) < 48*q (j+1) := by
    by_contra! high
    exact missing (Marked.of_long ((f.valid b).bar _ hj.1) high)
  exact_mod_cast short.le

end Contact
end Burnside253.Paths.Track
