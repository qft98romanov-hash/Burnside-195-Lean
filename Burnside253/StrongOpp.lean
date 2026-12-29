-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongMark
import Burnside253.FastWidth
import Burnside253.ChooseRotate
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b F X D Z L R U V c Y J K W E : Wd m}

theorem cycle_prior (fr : FracPower b (invRev J++W)) (fw : FracPower a W)
    (wide : b.length ≤ W.length) (len : b.length ≤ J.length) :
    FracPower (invRev a) (J.take b.length) := by
  let t := b.length
  have l : (J.take t).length = t := by rw [List.length_take]; unfold t;omega
  have e : invRev (J.take t) = W.take t := by
    apply List.ext_getElem?
    intro j
    by_cases hit : j < t
    swap
    · rw [List.getElem?_eq_none (by rw [FreeGroup.invRev_length,l];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
    let P := invRev (J.drop t)
    let Q := invRev (J.take t)
    have split : P++Q = invRev J := by
      unfold P Q
      rw [←FreeGroup.invRev_append,List.take_append_drop]
    have sq : Q.length=t := by unfold Q;rw [FreeGroup.invRev_length,l]
    rw [←split] at fr
    have p := fr.period (P.length+j) (by rw [List.length_append,List.length_append]; unfold t at *;omega)
    rw [List.getElem?_append_left (by rw [List.length_append];omega),
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [List.length_append];unfold t at *;omega),
      show P.length+j+b.length-(P++Q).length=j by rw [List.length_append]; unfold t at *;omega] at p
    rw [List.getElem?_take_of_lt hit]
    exact p
  have part := fracPower_invRev (Sec72.fracPower_infix fw (List.take_prefix t W).isInfix)
  rw [←e,FreeGroup.invRev_invRev] at part
  exact part

theorem left_line (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z) (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower a V) (long : 4*a.length ≤ V.length) (src : V <:+ L++D)
    (hc : c ∈ roots (withRoots T) n) (xs : X <:+ L) (run : FracPower c X) :
    FracPower a X := by
  have dl : D.length < V.length := by
    by_contra! le
    have sub := List.suffix_of_suffix_length_le src (List.suffix_append _ _) le
    have := buffer_free one ha old hit free fr sub.isInfix
    omega
  obtain ⟨Y,eq⟩ := List.suffix_of_suffix_length_le (List.suffix_append L D) src dl.le
  rw [←eq] at fr src long
  have pre := Sec72.fracPower_infix fr List.infix_append_left
  have post := Sec72.fracPower_infix fr List.infix_append_right
  have size := buffer_free one ha old hit free post (List.infix_refl _)
  rw [List.length_append] at long
  obtain ⟨P,hP⟩ := src
  rw [←List.append_assoc] at hP
  have tail : Y <:+ L := ⟨P,List.append_cancel_right hP⟩
  rcases le_total X.length Y.length with le|le
  · exact Sec72.fracPower_infix pre (List.suffix_of_suffix_length_le xs tail le).isInfix
  have yr := Sec72.fracPower_infix run (List.suffix_of_suffix_length_le tail xs le).isInfix
  have := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc pre yr
  omega

theorem right_line (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z) (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower (invRev a) V) (long : 4*a.length ≤ V.length) (src : V <+: D++R)
    (hc : c ∈ roots (withRoots T) n) (xs : X <+: R) (run : FracPower c X) :
    FracPower a (invRev X) := by
  have cf : Selection.Root T k c := (Selection.root_iff one).mp hc
  have hi : invRev c ∈ roots (withRoots T) n := (Selection.root_iff one).mpr (cf.inverse le_rfl)
  have fr' := fracPower_invRev fr
  rw [FreeGroup.invRev_invRev] at fr'
  obtain ⟨P,hP⟩ := src
  obtain ⟨Q,hQ⟩ := xs
  have sr : invRev V <:+ invRev R++invRev D := ⟨invRev P,by
    simpa only [FreeGroup.invRev_append] using congrArg invRev hP⟩
  have xr : invRev X <:+ invRev R := ⟨invRev Q,by
    simpa only [FreeGroup.invRev_append] using congrArg invRev hQ⟩
  exact left_line one ha old hit (T.toTower.freeMod_invRev le_rfl free)
    fr' (by rwa [FreeGroup.invRev_length]) sr hi xr (fracPower_invRev run)

def Opposed (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∃ c X Y, Selection.Root T k c ∧ FracPower c X ∧ FracPower c Y ∧
    FracPower a X ∧ FracPower a (invRev Y) ∧
    2*c.length < X.length ∧ 2*c.length < Y.length ∧
    113*c.length < X.length+Y.length
