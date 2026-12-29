-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftPair

/-! Joint bound on the ends. Neither cut can absorb the entire copy. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

variable {A₁ A₂ : Prop}

structure Room (H J : Grid) (L c c' d e b b' : ℕ) (A₁ A₂ : Prop) : Prop where
  mirror : Opposed H J L
  total : H.ends b + J.ends b' + 8 ≤ H.size
  first : Estimate H c d b (d < L-c' ∧ ¬ A₁)
  last : Estimate J c' e b' (e < L-c ∧ ¬ A₂)
  order : c+c' ≤ L

namespace Room
variable (a₁ : Room H H' L c c' d e b b' A₁ A₂)
include a₁

theorem reverse : Room H' H L c' c e d b' b A₂ A₁ := by
  have tot := a₁.total
  have eq := a₁.mirror.size
  have ord := a₁.order
  exact ⟨a₁.mirror.symm,by omega,a₁.last,a₁.first,by omega⟩

theorem space : d < L-c' := by
  have ord := a₁.order
  have co := a₁.mirror.complement (show c' ≤ L by omega)
  have tot := a₁.total
  have rhs := a₁.last.base
  have lhs := a₁.first.cap
  by_contra! bad
  have := H.ends_mono bad
  omega

theorem cap : H.starts d ≤ H.ends b + 5 := by
  have := a₁.first.cap
  have := H.starts_le_ends_add_one d
  omega

theorem quiet (no : ¬ A₁) : H.starts d ≤ H.ends b + 3 := by
  have := a₁.first.small ⟨a₁.space,no⟩
  have := H.starts_le_ends_add_one d
  omega

theorem gone (cut : c=d) :
    1 ≤ H.whole d (L-e) ∧ (H.starts c=0 → 3 ≤ H.whole d (L-e)) := by
  have tot := a₁.total
  have rhs := a₁.reverse.cap
  have lhs := a₁.first.base
  have es := a₁.reverse.space
  rw [a₁.mirror.middle (by omega),←cut]
  omega

theorem same : H.whole d (L-e) = H'.whole e (L-d) := by
  have ds := a₁.space
  have es := a₁.reverse.space
  rw [a₁.mirror.middle (by omega),a₁.mirror.symm.middle (by omega),a₁.mirror.size,Nat.add_comm]

theorem two (no : ¬A₁ ∧ ¬A₂) : 2 ≤ H.whole d (L-e) ∧
    (c=d → 3 ≤ H.whole d (L-e)) ∧ (c'=e → 3 ≤ H.whole d (L-e)) := by
  have tot := a₁.total
  have rhs := a₁.reverse.quiet no.2
  have lhs := a₁.quiet no.1
  have es := a₁.reverse.space
  have base := a₁.first.base
  have alt := a₁.last.base
  rw [a₁.mirror.middle (by omega)]
  constructor
  · omega
  constructor
  · intro eq;rw [←eq];omega
  · intro eq;rw [←eq];omega

theorem tight (no : ¬A₂) (nil : H.whole d (L-e) = 0) :
    H.ends d = H.ends b+4 ∧ H'.ends e = H'.ends b'+2 ∧
    H.starts d=H.ends d+1 ∧ H'.starts e=H'.ends e+1 ∧
    H.starts d + H'.starts e = H.size ∧ H.ends b + H'.ends b' + 8 = H.size := by
  have tot := a₁.total
  have rhs := a₁.last.small ⟨a₁.reverse.space,no⟩
  have lhs := a₁.first.cap
  have es := a₁.reverse.space
  have := H.starts_le_ends_add_one d
  have := H'.starts_le_ends_add_one e
  rw [a₁.mirror.middle (by omega)] at nil
  omega
end Room

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem room : Room H₁ H₂ R.length c c' d e b b'
    (ArmReader T one X U) (ArmReader T one (invRev Z) (invRev V)) := by
  refine ⟨opposed_sheet mark h.eq,?_,h.left.result,h.right.result,h.order⟩
  have tot := mark.end_sum h.left.terminal h.right.terminal
  rw [sheet_whole,sheet_whole] at tot
  change (H₁).ends b + (H₂).ends b' + 8 ≤ 9+delta i W.length P.length
  omega

theorem cuts : d = c+(U.length-π) ∧ e = c'+(V.length-π') := by
  have ll := h.room.space
  have rr := h.room.reverse.space
  have lcut := h.left.edge
  have rcut := h.right.edge
  rw [FreeGroup.invRev_length] at rcut
  omega

theorem endp : R.length-c' ≤ F.length+10*W.length := by
  have len : R.length=F.length+10*W.length+G.length := by
    rw [h.eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have := h.high
  omega

theorem len : D.length = U.length+M.length+V.length := by
  rw [h.word,List.length_append,List.length_append]

theorem zone : c ≤ d ∧ c' ≤ e ∧ d+e ≤ R.length ∧ U.length ≤ π+(d-c) ∧
    π+(R.length-e-c) ≤ U.length+M.length := by
  obtain ⟨lcut,rcut⟩ := h.cuts
  have w := h.west
  have o := h.order
  have x := h.len
  have sl := h.room.space
  have sr := h.room.reverse.space
  omega
end Spread
end Burnside253.Paths.Track

