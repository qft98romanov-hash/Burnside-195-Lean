-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftZone

/-! If the middle is free, the two cuts strictly split adjacent marks,
both inside the common copy. If there is no reader, equality at two
marks forces the two cuts and both receiving ends. -/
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

structure CutsInside (H : Grid) (c d r z w : ℕ) : Prop where
  first : H.lo (H.ends d) < d ∧ d < H.hi (H.ends d)
  last : H.lo (H.ends d+w) < r ∧ r < H.hi (H.ends d+w)
  index : H.ends d+w < H.size
  low : c ≤ H.lo (H.ends d)
  high : H.hi (H.ends d+w) ≤ z

namespace Room
variable (h : Room H H' L c c' d e b b' A₁ A₂)
include h

theorem inside (reach : H.ends b+2 ≤ H.ends d) (reach' : H'.ends b'+2 ≤ H'.ends e)
    (cut : H.starts d=H.ends d+1) (cut' : H'.starts e=H'.ends e+1)
    (sum : H.starts d + H'.starts e + t = H.size) :
    CutsInside H c d (L-e) (L-c') (t+1) := by
  have base := h.first.base
  have other := h.last.base
  have ord := h.order
  have size := h.mirror.size
  have cap := h.mirror.complement (show c' ≤ L by omega)
  obtain ⟨idx1,lo1,r1⟩ := (H.contains_iff (a:=c) (b:=L-c') (i:=H.ends d)).mpr ⟨by omega,by omega⟩
  obtain ⟨idx2,lo2,r2⟩ := (H.contains_iff (a:=c) (b:=L-c') (i:=H.ends d+(t+1))).mpr
    ⟨by omega,by omega⟩
  have strict : d < H.hi (H.ends d) :=
    lt_of_not_ge (fun ge => (Nat.lt_irrefl _ (H.ends_spec.mpr ⟨idx1,ge⟩)))
  have start := (H.starts_spec.mp (show H.ends d < H.starts d by omega)).2
  obtain ⟨idx',start'⟩ := H'.starts_spec.mp (show H'.ends e < H'.starts e by omega)
  have strict' : e < H'.hi (H'.ends e) :=
    lt_of_not_ge (fun ge => (Nat.lt_irrefl _ (H'.ends_spec.mpr ⟨idx',ge⟩)))
  obtain ⟨a₁,a₂⟩ := h.mirror.at_pair (H.ends d+(t+1)) (H'.ends e) (by omega)
  exact ⟨⟨start,strict⟩,⟨by omega,by omega⟩,idx2,lo1,r2⟩

theorem balanced (no : ¬A₁ ∧ ¬A₂) (eq : H.whole d (L-e) = 2) :
    H.ends d = H.ends b+2 ∧ H'.ends e = H'.ends b'+2 ∧
    H.starts d=H.ends d+1 ∧ H'.starts e=H'.ends e+1 ∧
    H.starts d + H'.starts e + 2 = H.size ∧ H.ends b+H'.ends b'+8 = H.size := by
  have tot := h.total
  have rhs := h.last.small ⟨h.reverse.space,no.2⟩
  have lhs := h.first.small ⟨h.space,no.1⟩
  have es := h.reverse.space
  have := H.starts_le_ends_add_one d
  have := H'.starts_le_ends_add_one e
  rw [h.mirror.middle (by omega)] at eq
  omega

theorem absent (no : ¬ A₂) (miss : c=d) (cap : H.whole d (L-e) ≤ 3) :
    H.starts c = H.ends b+2 ∧ H'.ends e = H'.ends b'+2 ∧
    H'.starts e = H'.ends e+1 ∧ H.ends b+H'.ends b'+8 = H.size ∧
      H.whole d (L-e) = 3 := by
  have tot := h.total
  have rhs := h.last.small ⟨h.reverse.space,no⟩
  have lhs := h.first.base
  have es := h.reverse.space
  have := H'.starts_le_ends_add_one e
  rw [h.mirror.middle (by omega),←miss] at cap ⊢
  omega
end Room
end Burnside253.Paths.Track

