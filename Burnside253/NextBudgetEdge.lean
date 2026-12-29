-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextOneRange
import Burnside253.Gap231Flat

/-! Two consecutive separators translated one word period backwards
cut the interaction at the left edge of a strict interval. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss


private theorem edge_door (il : Index (nextRoots T one) K v Y)
    (eq : Y.w = F++ten W++G) (wide' : F.length+W.length+31*v t ≤ (Y.s t).stop)
    {d : ℕ} (hd : d + 10*v t ≤ 31*v t) :
    ∃ b : Wd m, Selection.Root T k b ∧
      (Y.w.drop (F.length+d)).take (10*v t) = ten b := by
  have lo := ss.lo
  have hi := ss.first.2.2
  obtain ⟨u,hu,atU,per⟩ := il.label ss.first.1
  have bar : Bar (nextRoots T one) Y.w (v t) (Y.s t) := by
    rw [atU,per]
    exact Square.marked_bar hu
  obtain ⟨P,b,R,hb,pb,e,w⟩ := Bridge.block (d:=F.length+(d+W.length)-(Y.s t).start)
      (e:=0) bar (by unfold Span.stop at wide';omega)
  have shift := block_window (q:=10) (z:=d) (d:=10*v t) eq (by omega)
  have sz : P.length = F.length+(d+W.length) := by omega
  change Y.w = P++ten b++R at w
  have size : (ten b).length = 10*v t := by rw [ten,length_flatten_replicate,pb]
  refine ⟨b,hb,?_⟩
  rw [shift,←sz,w,List.append_assoc,List.drop_left,←size,List.take_left]

theorem edge_silent (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (eq : Y.w = F++ten W++G) (prev : On K (t-1))
    (early : (Y.s (t-1)).stop < F.length+11*v t)
    (wide : F.length+31*v t ≤ (Y.s t).start)
    (wide' : F.length+W.length+31*v t ≤ (Y.s t).stop) :
    Descending.silent C (t-1) true := by
  obtain ⟨b,hb,cut⟩ := ss.edge_door il eq wide' (d:=11*v t) (by omega)
  obtain ⟨c,hc,cut'⟩ := ss.edge_door il eq wide' (d:=21*v t) (by omega)
  let a := F.length+11*v t
  let P := Y.w.take a
  let S := Y.w.drop a
  let R := S.drop (10*v t)
  have first : S = ten b ++ R := by
    rw [←cut]
    exact (List.take_append_drop _ _).symm
  have second : R = ten c ++ R.drop (10*v t) := by
    have right : R.take (10*v t) = ten c := by
      unfold R S a
      rw [List.drop_drop,show F.length+11*v t+10*v t=F.length+21*v t by omega]
      exact cut'
    rw [←right]
    exact (List.take_append_drop _ _).symm
  have split : Y.w = P++ten b++[]++ten c++R.drop (10*v t) := by
    rw [List.append_nil,List.append_assoc,List.append_assoc,←second,←first]
    exact (List.take_append_drop _ _).symm
  have cap := (l.pin_start.bar _ ss.first.1).bound
  unfold Span.stop at cap
  have start : P.length = F.length+11*v t := by
    unfold P a
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have sh : t-1+1=t := Nat.sub_add_cancel ss.first.1.1
  have post : (P++ten b++[]++ten c).length ≤ (Y.s (t-1+1)).start := by
    have m := List.length_take_le (10*v t) (Y.w.drop (F.length+11*v t))
    have n' := List.length_take_le (10*v t) (Y.w.drop (F.length+21*v t))
    rw [cut] at m
    rw [cut'] at n'
    rw [sh,List.append_nil,List.length_append,List.length_append]
    omega
  exact (hl.silent_pair prev (by rw [sh];exact ss.first.1) split hb hc
    (by omega) post).1

end StrictShift
end Burnside253.Paths.Track
