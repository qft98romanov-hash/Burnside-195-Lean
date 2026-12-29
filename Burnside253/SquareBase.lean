-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Sheet

/-! Two marked images and the four possible states of their two bits. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry

structure Span where
  start : ℕ
  width : ℕ
  deriving DecidableEq

def Span.stop (i : Span) : ℕ := i.start + i.width
def Span.reflect (i : Span) (n : ℕ) : Span := ⟨n-i.stop, i.width⟩

structure Vertex (m : ℕ) where
  word : Wd m
  left : Span
  right : Span

variable {m n k : ℕ}

/-- The designated span in W is turned to its corresponding span in W'. -/
def Side (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (p : ℕ) (W W' : Wd m) (I I' : Span) : Prop :=
  ∃ L U R a S X G Y : Wd m, Ready T D L U R a S ∧ Corresponds T D L R S X G Y ∧
    p = a.length ∧ W = L++U++R ∧ W' = X++G++Y ∧
    I.start = L.length ∧ I'.start = X.length ∧
    I.width = U.length ∧ I'.width = G.length

end Burnside253.Paths.Square
