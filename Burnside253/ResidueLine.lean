-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ResidueSeed
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b C W I Z c U V : Wd m}

private theorem count_two6 (limit : Sec72.Bnd c d a) (gap : ¬FracPower c a)
    (fr : FracPower a V) (run : FracPower c V) : V.length < 2*d := by
  obtain ⟨j,h⟩ := fr
  induction j generalizing V with
  | zero =>
    have len := h.length_le
    simp at len
    have := limit.pos
    simp [len];omega
  | succ j ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    rcases List.infix_append_iff.mp h with left|right|⟨X,Y,rfl,hx,hy⟩
    · have := limit _ left run;omega
    · exact ih run right
    have left := limit _ hx.isInfix (Sec72.fracPower_infix run List.infix_append_left)
    have right : Y <+: a := by
      cases j
      · simp at hy
        simp [hy]
      rw [List.replicate_succ,List.flatten_cons] at hy
      rcases le_total Y.length a.length with le|le
      · exact List.prefix_of_prefix_length_le hy (List.prefix_append _ _) le
      have sub := List.prefix_of_prefix_length_le (List.prefix_append _ _) hy le
      exact False.elim (gap (Sec72.fracPower_infix run (sub.isInfix.trans List.infix_append_right)))
    have z := limit _ right.isInfix (Sec72.fracPower_infix run List.infix_append_right)
    rw [List.length_append];omega

theorem count_first6 (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : Sec72.Free (nextRoots T one).set 6 a)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower a V) (run : FracPower c V) :
    V.length < 12*c.length := by
  have short := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc fr run
  have hc' := hc
  rw [← nextRoots_eq T (withRoots T) one rfl] at hc'
  have small := Sec72.Free.bnd (nextRoots T one).rotate hc' free
  by_contra! long
  have gap : ¬FracPower c a := fun h => by
    have := small _ (List.infix_refl _) h
    omega
  have := count_two6 small gap fr run
  omega


open Decided (fixedWords)

def ResidualLine (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  QuietPowers T a 12 ∨
    ∃ z, Selection.Root T k z ∧ FracPower z a ∧ a.length < 103*z.length

theorem cap_of_no_line [Stable T] [Splice6 T] (hn : n=195) (sel : Selection.UpTo T k)
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (ha : Selection.Root T' (k+1) a) (none : ¬ResidualLine T a) : OneCap T' a := by
  intro I L R P Q root x y
  have one : 1 ≤ n := by omega
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  rw [can] at za
  have old := (TailChart.fixed_strip (by omega) za).1
  have mark : ∃ c, Selection.Root T k c ∧ (List.replicate 6 c).flatten <:+: a := by
    by_contra! miss
    apply none
    left
    have free : Sec72.Free (nextRoots T one).set 6 a := fun c hc => miss c hc
    intro c hc Y fr run
    exact count_first6 one na old hit free hc fr run
  obtain ⟨c,hc,inside⟩ := mark
  have lit := inside.trans root.isInfix
  rw [can] at x y
  have x0 := TailChart.fixed_strip35 (Stable.mix (T:=T)) (by omega) (by omega) x
  have y0 := TailChart.fixed_strip35 (Stable.mix (T:=T)) (by omega) (by omega) y
  have oldcan : L++I++Q ∈ T.Can k := by
    obtain ⟨A,B,w⟩ := lit
    obtain ⟨E,mem,occur⟩ := hc.short one
    have x1 : L++A++(List.replicate 6 c).flatten++(B++R) ∈ T.Can k := by
      have src := x0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    have y1 : P++A++(List.replicate 6 c).flatten++(B++Q) ∈ T.Can k := by
      have src := y0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    rw [←w]
    simpa only [joinAt,List.append_assoc] using Splice6.get (T:=T)
      (L:=L++A) (R:=B++R) (P:=P++A) (Q:=B++Q) hc.prim hc.red hc.fresh mem occur x1 y1
  have fit : Fits (roots (withRoots T) n) (n+44) (L++I++Q) := by
    intro z hz V occ fv
    have l := x0.2.mono (show n+27 ≤ n+44 by omega)
    have r := y0.2.mono (show n+27 ≤ n+44 by omega)
    rcases List.infix_append_iff.mp occ with fst | snd | ⟨Y,U,rfl,hy,hu⟩
    · exact l _ hz _ (fst.trans List.infix_append_left) fv
    · exact r _ hz _ (snd.trans List.infix_append_right) fv
    have tail := List.suffix_append L I
    rcases le_total Y.length I.length with le|le
    · have part := List.suffix_of_suffix_length_le hy tail le
      have vu : Y++U <:+: I++Q :=
        List.infix_append_iff.mpr (.inr (.inr ⟨Y,U,rfl,part,hu⟩))
      apply r _ hz _ _ fv
      rw [List.append_assoc]
      exact vu.trans List.infix_append_right
    have cross := List.suffix_of_suffix_length_le tail hy le
    have fi := Sec72.fracPower_infix fv (cross.isInfix.trans List.infix_append_left)
    have zw : 103*z.length ≤ a.length := le_of_not_gt fun small =>
      none (.inr ⟨z,(Selection.root_iff one).mp hz,Sec72.fracPower_infix fi root.isInfix,small⟩)
    have xx := x0.2 z hz Y (hy.isInfix.trans List.infix_append_left)
      (Sec72.fracPower_infix fv List.infix_append_left)
    have iu : I++U <:+: P++I++Q := by
      rw [List.append_assoc]
      obtain ⟨J,hJ⟩ := hu
      exact ⟨P,J,by simp only [List.append_assoc,hJ]⟩
    have yy := y0.2 z hz (I++U) iu
      (Sec72.fracPower_infix fv (List.infix_append_iff.mpr (.inr (.inr ⟨I,U,rfl,cross,List.prefix_refl _⟩))))
    have w := root.length_le
    simp only [List.length_append,hn] at xx yy ⊢
    omega
  rw [same_kernel rels]
  apply Bridge.subword (by omega) rfl sel (widen (p:=44) ⟨oldcan,fit⟩ (by decide)) (List.infix_refl _)
  intro e
  have sz := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_nil] at sz
  have width := root.length_le
  have := ha.prim.length_pos;omega

#print axioms cap_of_no_line
end Burnside253.Paths.WindowTurn
