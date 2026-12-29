-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushPay
import Burnside253.CushCount
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

namespace Contact
variable {x : Descending.State}

private theorem cush_four {a b c d : ℕ}
    (ab : a ≠ b ∧ a ≤ b + 2 ∧ b ≤ a + 2)
    (ac : a ≠ c ∧ a ≤ c + 2 ∧ c ≤ a + 2)
    (ad : a ≠ d ∧ a ≤ d + 2 ∧ d ≤ a + 2)
    (bc : b ≠ c ∧ b ≤ c + 2 ∧ c ≤ b + 2)
    (bd : b ≠ d ∧ b ≤ d + 2 ∧ d ≤ b + 2)
    (cd : c ≠ d ∧ c ≤ d + 2 ∧ d ≤ c + 2) : False := by omega

theorem no_paid_peak [Stable T] (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (ix : Index (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (hl : Records l C)
    (len : t+15 ≤ u) (lb : 195 ≤ n) (per : Incoming.Repeated C t u 2)
    (valid : ∀ j, t ≤ j → j ≤ u → On K j)
    (near : Centered O N K (g.v x) Y U M (t+3) (u-3))
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (early : b = t+1 ∨ b = t+2) (peak : Incoming.StrongPeak C n b) : False := by
  have step (z) (lo : t < z) (hi : z+2 < u) (peak : Incoming.StrongPeak C n z) :
      Incoming.StrongPeak C n (z+2) := by
    have eq := per.eq z lo hi
    refine ⟨?_,(per.thick_iff lo hi).mpr peak.2⟩
    unfold Incoming.MeanPeak
    rw [eq]
    exact peak.1
  let R := MatchSites N K (g.v x) Y
  let fee := g.fee x K Y
  let pay (j i : ℕ) := On N i ∧ Meets U M (O.s i) ∧ t+3 ≤ j ∧ j+3 ≤ u ∧
    ((∃ c, R i c ∧ c=j) ∨ i ∈ fee j)
  have short {j i : ℕ} (h : i ∈ fee j) : i ∈ g.unseen x K Y := by
    classical
    exact (Finset.mem_filter.mp h).1
  have find (j : ℕ) (lo : t+3 ≤ j) (hi : j+3 ≤ u) (high : Incoming.StrongPeak C n j) : ∃ i, pay j i := by
    by_cases has : ∃ i, R i j
    · obtain ⟨i,r⟩ := has
      exact ⟨i,r.1,near _ _ r lo (by omega),lo,hi,.inl ⟨_,r,rfl⟩⟩
    have miss : Missing N K (g.v x) Y j :=
      ⟨valid _ (by omega) (by omega),fun i h => has ⟨i,h⟩⟩
    have zero : (fee j).card ≠ 0 := ct.no_free_high ix il hl lb (core _ (by omega) (by omega))
      (valid _ (by omega) (by omega)) (valid _ (by omega) (by omega)) miss high
    obtain ⟨i,atI⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
    have on := (Cube.mem_shortActive.mp (ct.unseen_short il (short atI))).1.1
    have big : Meets U M (O.s i) := by
      classical
      have mem := short atI
      obtain ⟨⟨hi,bit⟩,small⟩ := Cube.mem_shortActive.mp (ct.unseen_short il mem)
      exact cost.protected_high hi bit (Cube.fee_protected atI) (ct.unseen_not50 il mem)
    exact ⟨i,on,big,lo,hi,.inr atI⟩
  have apart {j i c : ℕ} (m : R i c) (f : i ∈ fee j) : False := by
    exact (Cube.mem_unseen.mp (short f)).2 _ m
  have pair {a b i j : ℕ} (h : pay a i) (h' : pay b j) (lt : a < b) :
      i ≠ j ∧ i ≤ j + 2 ∧ j ≤ i + 2 := by
    obtain ⟨oi,mi,lo,hi,r⟩ := h
    obtain ⟨oj,mj,lo',hi',r'⟩ := h'
    refine ⟨?_,seam.three ix word oj oi mj mi,seam.three ix word oi oj mi mj⟩
    rintro rfl
    rcases r with ⟨c,m,bound⟩|f <;> rcases r' with ⟨c',m',bound'⟩|f'
    · have := MatchSites.right_unique m m' l.pin_start
      omega
    · exact apart m f'
    · exact apart m' f
    · exact lt.ne (ct.fee_unique il f f')
  have p1 := step b (by omega) (by omega) peak
  have p2 := step _ (by omega) (by omega) p1
  have p3 := step _ (by omega) (by omega) p2
  have p4 := step _ (by omega) (by omega) p3
  have lower : t+3 ≤ b+2 := by omega
  have upper : b+2+2+2+2+3 ≤ u := by omega
  have f1 := find (b+2) lower (by omega) p1
  have f2 := find (b+2+2) (lower.trans (Nat.le_add_right _ _)) (by clear f1; omega) p2
  have f3 := find (b+2+2+2) (lower.trans (Nat.le_add_right _ 4)) (by clear f1 f2; omega) p3
  have f4 := find (b+2+2+2+2) (lower.trans (Nat.le_add_right _ 6)) upper p4
  obtain ⟨a,ha⟩ := f1
  obtain ⟨b₂,hb⟩ := f2
  obtain ⟨c,hc⟩ := f3
  obtain ⟨d,hd⟩ := f4
  exact cush_four (pair ha hb (by omega)) (pair ha hc (by omega)) (pair ha hd (by omega))
    (pair hb hc (by omega)) (pair hb hd (by omega)) (pair hc hd (by omega))

#print axioms no_paid_peak
end Contact
end Burnside253.Paths.Track
