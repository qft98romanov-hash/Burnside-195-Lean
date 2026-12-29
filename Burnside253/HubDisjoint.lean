-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackInitial

/-! Countably many requests, each with outputs avoiding any finite
set of classes, can be met with pairwise disjoint inverse pairs. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd

def listCode {α : Type} [Encodable α] : List α → ℕ
  | [] => 0
  | a :: t => Nat.pair (Encodable.encode a) (listCode t) + 1

theorem listCode_injective {α : Type} [Encodable α] :
    Function.Injective (listCode (α:=α)) := by
  intro u v
  induction u generalizing v with
  | nil => cases v <;> simp [listCode]
  | cons a t ih =>
    cases v with
    | nil => simp [listCode]
    | cons b w =>
      intro e
      obtain ⟨f,g⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj e)
      rw [Encodable.encode_injective f,ih g]

end Burnside253.Paths.Hub
