-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextTwelve
import Burnside253.CoreReturn

/-! Counting the four central positions in the one-phase case.
A direct source, a short active boundary or an outer active neighbour
can account for a position. Each source is used at most once. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


variable {x : Descending.State}


namespace Contact

private theorem four_narrow {a b c d : ℕ}
    (ab : a ≠ b ∧ a ≤ b + 2 ∧ b ≤ a + 2)
    (ac : a ≠ c ∧ a ≤ c + 2 ∧ c ≤ a + 2)
    (ad : a ≠ d ∧ a ≤ d + 2 ∧ d ≤ a + 2)
    (bc : b ≠ c ∧ b ≤ c + 2 ∧ c ≤ b + 2)
    (bd : b ≠ d ∧ b ≤ d + 2 ∧ d ≤ b + 2)
    (cd : c ≠ d ∧ c ≤ d + 2 ∧ d ≤ c + 2) : False := by omega

theorem no_four_pay (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (ix : Index (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (len : t+7 ≤ u)
    (valid : ∀ j, t ≤ j → j ≤ u → On K j)
    (near : Centered O N K (g.v x) Y U M (t+2) (u-2))
    (edge : ∀ j, t+2 ≤ j → j+2 ≤ u → Missing N K (g.v x) Y j →
      (g.fee x K Y j).card = 0 →
      ∃ i c, MatchSites N K (g.v x) Y i c ∧ Meets U M (O.s i) ∧
        ((c=t+1 ∧ j=t+2) ∨ (c+1=u ∧ j+2=u))) : False := by
  let R := MatchSites N K (g.v x) Y
  let fee := g.fee x K Y
  let pay (j i : ℕ) := On N i ∧ Meets U M (O.s i) ∧ t+2 ≤ j ∧ j+2 ≤ u ∧
    ((∃ c, R i c ∧ (c=j ∨ c=t+1 ∧ j=t+2 ∨ c+1=u ∧ j+2=u)) ∨ i ∈ fee j)
  have short {j i : ℕ} (h : i ∈ fee j) : i ∈ g.unseen x K Y := by
    classical
    exact (Finset.mem_filter.mp h).1
  have find (j : ℕ) (lo : t+2 ≤ j) (hi : j+2 ≤ u) : ∃ i, pay j i := by
    by_cases has : ∃ i, R i j
    · obtain ⟨i,r⟩ := has
      exact ⟨i,r.1,near _ _ r lo (by omega),lo,hi,.inl ⟨_,r,.inl rfl⟩⟩
    have miss : Missing N K (g.v x) Y j :=
      ⟨valid _ (by omega) (by omega),fun i h => has ⟨i,h⟩⟩
    by_cases zero : (fee j).card = 0
    · obtain ⟨i,c,r,meet,ext⟩ := edge j lo hi miss zero
      exact ⟨i,r.1,meet,lo,hi,.inl ⟨c,r,.inr ext⟩⟩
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
  obtain ⟨a,ha⟩ := find (t+2) le_rfl (by omega)
  obtain ⟨b,hb⟩ := find (t+3) (by omega) (by omega)
  obtain ⟨c,hc⟩ := find (t+4) (by omega) (by omega)
  obtain ⟨d,hd⟩ := find (t+5) (by omega) (by omega)
  exact four_narrow (pair ha hb (by omega)) (pair ha hc (by omega)) (pair ha hd (by omega))
    (pair hb hc (by omega)) (pair hb hd (by omega)) (pair hc hd (by omega))

end Contact
end Burnside253.Paths.Track
