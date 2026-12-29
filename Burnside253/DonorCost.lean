-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftLast

/-! A current line meeting one full mark with a different period
contains a tenfold separator in every three of its periods. -/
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
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

theorem unequal_cost (mark : CyclicMark T one W a P Q i)
    (rd : Reads X x₀ l r) (ne : x₀.p ≠ a.length)
    (lo : l ≤ u) (hi : u+P.length ≤ r)
    (cell : ∀ j, j < P.length → X[u+j]? = P[j]?) :
    9*a.length < x₀.p ∧
    ∀ s t, l ≤ s → t ≤ r → Geometry.Side (nextRoots T one).family X s t → 2*t ≤ 2*s+5*x₀.p := by
  obtain ⟨q,hp⟩ := mark.power.letters
  let y := lineOf a ((nextRoots T one).primitive _ mark.root) q
  have cy : (nextRoots T one).family.current y := ⟨a,mark.root,q,rfl⟩
  obtain ⟨w,cw,per,letter⟩ := (nextRoots T one).translate cy 0 u
  change w.p = a.length at per
  have match₀ : Match x₀ w u P.length := by
    intro b le lt
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [letter,Nat.zero_add]
    apply Option.some.inj
    unfold y
    rw [←rd.at_pos _ (by omega) (by omega),cell _ (by omega),lineOf_pw,hp j (by omega)]
  have start := mark.start
  have large : 9*a.length < x₀.p := by
    by_contra! bad
    have same := eq_of_sum match₀ (by omega)
    exact ne ((congrArg Line.p same).trans per)
  refine ⟨large,?_⟩
  intro s t ls tr side
  by_contra! bad
  obtain ⟨b,sb,bs,loc⟩ := shift x₀ u s
  apply side w cw b u sb (by omega)
  intro j hj
  rw [rd.at_pos _ (by omega) (by omega),loc,match₀ _ (by omega) (by omega)]

theorem GridSlice.mark_letters (sl : GridSlice D R c π L)
    (mark : CyclicMark T one W a P Q i) (eq : R=F++ten W++G)
    (src : U <+: D) (pre : U <+: X) (idx : j < (mark.sheet F.length).size)
    (low : c ≤ (mark.sheet F.length).lo j) (high : (mark.sheet F.length).hi j ≤ L)
    (fit : π+((mark.sheet F.length).hi j-c) ≤ U.length) :
    ∀ t, t < P.length → X[π+((mark.sheet F.length).lo j-c)+t]? = P[t]? := by
  intro t lt
  have width := (mark.cells eq).width
  have atcell := (mark.cells eq).at_pos j idx t lt
  obtain ⟨E,h₁⟩ := src
  obtain ⟨B,h₂⟩ := pre
  unfold Grid.hi at fit high
  have copy := sl.copy ((mark.sheet F.length).lo j-c+t) (by omega)
  rw [←h₂,List.getElem?_append_left (by omega),←List.getElem?_append_left
    (l₂:=E) (by omega),h₁,Nat.add_assoc,copy,show c+((mark.sheet F.length).lo j-c+t)=
      (mark.sheet F.length).lo j+t by omega,atcell]
end Burnside253.Paths.Track

