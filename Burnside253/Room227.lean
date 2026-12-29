-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SharpEdit
import Burnside253.StrictOverlap
import Burnside253.Room
import Burnside253.Sheet

/-! The two-neighbour upper estimate at 227. A necessary condition
for failure is proved for actual edits, before constructing a cube.
The numerical example is only a table, not a word realization. -/
namespace Burnside253.Room227
open BurnsideOdd BurnsideOdd.Ind Geometry Paths Windows Adaptive
variable {m n k p q l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {D : RankData m} {U V W : ℤ}

def cap (p q : ℕ) : ℕ :=
  if 10*p ≤ q then 10*p-1 else p+q-Nat.gcd p q-1

theorem allowance :
    OverlapCap (nextRoots T hn).family p q (cap p q) := by
  unfold cap
  split
  · exact OverlapCap.large (by assumption)
  · intro x y s u hx hy eq eq' ne hxy
    subst p q
    have := next_overlap hx hy ne hxy
    omega

def gain (p q : ℕ) : ℤ := if q = 0 then 0 else 10*(p:ℤ)+cap p q-1

theorem cost (hp : 0 < p) (e : Edit (nextRoots T hn).family p q U V) :
    V ≤ U+gain p q ∧ U ≤ V+gain p q := by
  by_cases h : q = 0
  · rcases e with e|⟨_,_,_,y,_,_,_,_,_,_,_,_,_,_,ea,_⟩
    · simp [gain,h,e]
    · have := y.pos;omega
  have v := e.exact_cost hp allowance
  rw [gain,ite_eq_right h]
  omega

theorem gain_le (hp : 0 < p) :
    gain p q ≤ 21*(p:ℤ)-3 ∧
    (10*p ≤ q → gain p q ≤ 20*(p:ℤ)-2) ∧
    (q < 10*p → gain p q ≤ 11*(p:ℤ)+q-(Nat.gcd p q:ℤ)-2) := by
  have pos := Nat.gcd_pos_of_pos_left q hp
  have le := Nat.gcd_le_left q hp
  unfold gain cap
  split_ifs <;> omega

def Critical (p l r : ℕ) : Prop :=
  11 ≤ p ∧ 9*p+10 ≤ l ∧ l < 10*p ∧ 9*p+10 ≤ r ∧ r < 10*p ∧
  19*p+6+Nat.gcd p l+Nat.gcd p r < l+r

theorem necessary (hp : 0 < p) (initial : U ≤ 155*(p:ℤ))
    (left : V ≤ U+gain p l) (right : W ≤ V+gain p r)
    (bad : 227*(p:ℤ)+2 < W+31*(p:ℤ)) :
    Critical p l r ∧ 154*(p:ℤ)+8 < U := by
  obtain ⟨a,b,c⟩ := gain_le (q:=l) hp
  obtain ⟨d,e,f⟩ := gain_le (q:=r) hp
  have ll : l < 10*p := by by_contra! h; have := b h;omega
  have rr : r < 10*p := by by_contra! h; have := e h;omega
  have gl := Nat.gcd_pos_of_pos_left l hp
  have gr := Nat.gcd_pos_of_pos_left r hp
  have := c ll
  have := f rr
  unfold Critical
  omega

theorem corner (h : Critical 11 l r) : l = 109 ∧ r = 109 := by
  unfold Critical at h; omega

theorem edits (hp : 0 < p) (initial : U ≤ 155*(p:ℤ))
    (left : Edit (nextRoots T hn).family p l U V)
    (right : Edit (nextRoots T hn).family p r V W)
    (bad : 227*(p:ℤ)+2 < W+31*(p:ℤ)) :
    Critical p l r ∧ 154*(p:ℤ)+8 < U :=
  necessary hp initial (cost hp left).1 (cost hp right).1 bad

theorem two_neighbors (sel : D.Rel = Selection.nextRel T k)
    (hp : 0 < p) (initial : U ≤ 155*(p:ℤ))
    (left : Neighbors T D hn p l U V) (right : Neighbors T D hn p r V W)
    (safe : ¬Critical p l r) : W+31*(p:ℤ) ≤ 227*(p:ℤ)+2 :=
  le_of_not_gt fun bad => safe (edits hp initial (left.edit sel) (right.edit sel) bad).1

theorem exact_corner (initial : U ≤ 155*11)
    (left : V ≤ U+gain 11 l) (right : W ≤ V+gain 11 r)
    (bad : 227*11+2 < W+31*11) :
    l = 109 ∧ r = 109 ∧ U = 1705 ∧ V = 1932 ∧ W = 2159 := by
  obtain ⟨rfl,rfl⟩ := corner (necessary (by decide : 0 < 11) initial left right bad).1
  have : gain 11 109 = 227 := by decide
  omega

def exampleSite : Site :=
  ⟨11,109,fun l s r =>
    let x : ℤ := 1705 + (if l then 227 else 0) + (if r then 227 else 0)
    if s then 2279-x else x⟩

theorem good : exampleSite.Good 227 := by
  constructor
  · decide
  · intro l s r;cases l <;> cases s <;> cases r <;> decide
  · intro l l' s b;cases l <;> cases l' <;> cases s <;> cases b <;> decide
  · intro l s b b';cases l <;> cases s <;> cases b <;> cases b' <;> decide
  · intro h; exact (by decide : ¬exampleSite.q ≤ exampleSite.p) h |>.elim

theorem arithmetic_obstruction :
    2*exampleSite.F false false false = (227+83:ℤ)*exampleSite.p ∧
    exampleSite.F true false false = exampleSite.F false false false + gain 11 109 ∧
    exampleSite.F true false true = exampleSite.F true false false + gain 11 109 ∧
    exampleSite.F true true true = 120 ∧ ¬Room.Fits exampleSite 227 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro h
  exact (by decide : ¬exampleSite.F true false true + 31*exampleSite.p ≤
    (227:ℤ)*exampleSite.p+2) (h true true)
end Burnside253.Room227
