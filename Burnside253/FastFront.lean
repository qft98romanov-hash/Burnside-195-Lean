-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastShield

/-! Prefixes retaining part of a turned shoulder inherit protection
from the preceding chart. Once only the free tail remains, its own
width bound suffices. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A X U D C G H : Wd m} {I : Span}

theorem front209 [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 195 ≤ n) (hx : X ∈ Decided.fixedWords T)
    (e : X=U++D++C) (fd : Fits (nextRoots T hn).set 20 D)
    (bar : Bar (nextRoots T hn) X q I) (wide : 24*q ≤ I.width)
    (st : I.start = U.length+D.length) (same : A <+: X)
    (fit : Fits (roots (withRoots T) n) 42 G) (tail : Fits (roots (withRoots T) n) 20 H)
    (echo : Echo T X (U++G) I.start) : Front209 T A U (G++H) := by
  intro P E pa eq low
  rw [←List.append_assoc] at eq
  rcases le_total E.length H.length with small|large
  · exact .inl (tail.infix (List.suffix_of_suffix_length_le
      (show E <:+ U++G++H from ⟨P,eq⟩) (List.suffix_append _ _) small).isInfix)
  have sz := congrArg List.length eq
  rw [List.length_append,List.length_append] at sz
  have pg : P <+: U++G := List.prefix_of_prefix_length_le
    (show P <+: U++G++H from ⟨E,eq⟩) (List.prefix_append _ _) (by omega)
  have px := pa.trans same
  refine .inr (protected_of_bar mix lb hx e fd bar wide st px low ?_
    (fun side h => pg.trans (echo side h)))
  by_contra! long
  obtain ⟨_,x,cx,per,run⟩ := bar
  let j := min I.stop P.length
  have share : SamePrefix X (U++G) P.length := by
    obtain ⟨a,ha⟩ := px
    obtain ⟨b,hb⟩ := pg
    intro i hi
    rw [←ha,←hb,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have part := (run.toReads.restrict (a:=I.start) (b:=j) le_rfl
    (by unfold j Span.stop;omega) (min_le_left ..)).copy share (min_le_right ..) pg.length_le
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit
  have cap := inside fit cx (P:=U) (Q:=[]) (by rw [List.append_nil];exact part)
  rw [per] at cap
  have pos := x.pos
  have len := pg.length_le
  rw [List.length_append] at len
  unfold j Span.stop at cap
  omega

end Burnside253.Paths.WindowTurn
