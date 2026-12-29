-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearTrace
import Burnside253.Products227
import Burnside253.Lower227Join
import Burnside253.FastMix
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c L R P Q : Wd m}

theorem dense_mix (lb : 195 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (ha : Selection.Root T' (k+1) a)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (sub : C++W <+: (List.replicate n a).flatten)
    (late : 115*a.length < C.length+W.length) (fr : FracPower b W)
    (ip : I <+: (List.replicate n a).flatten)
    (short : I.length < 2*a.length) (early : C.length < I.length+103*a.length)
    (na : NewFree T a) (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (hc : Selection.Root T k c) (inside : ten c <:+: a)
    (x : L++I++R ∈ T'.Can (k+1)) (y : P++I++Q ∈ T'.Can (k+1)) :
    FreeGroup.mk (L++I++Q) ∉ relN T'.Rel (k+1) := by
  have one : 1 ≤ n := by omega
  have cap := near_limit one ha hb lt (show FracPower a W from
    ⟨n,List.infix_append_right.trans sub.isInfix⟩) fr
  have root : a <+: I := List.prefix_of_prefix_length_le (by
    have := S41.pow_prefix_pow a one
    rwa [S41.pow_one] at this) ip (by omega)
  have lit := inside.trans root.isInfix
  rw [can] at x y
  have x0 := TailChart.fixed_strip (by omega) x
  have y0 := TailChart.fixed_strip (by omega) y
  have oldcan : L++I++Q ∈ T.Can k := by
    obtain ⟨A,B,w⟩ := lit
    have x1 : L++A++ten c++(B++R) ∈ T.Can k := by
      have src := x0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    have y1 : P++A++ten c++(B++Q) ∈ T.Can k := by
      have src := y0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    rw [←w]
    simpa only [ten,List.append_assoc] using T.ih11 k le_rfl c _ _ _ _ hc.prim hc.red hc.fresh x1 y1 10 le_rfl
  have fit : Fits (roots (withRoots T) n) (n+44) (L++I++Q) := by
    intro z hz V occ fv
    rcases List.infix_append_iff.mp occ with fst | snd | ⟨Y,U,rfl,hy,hu⟩
    · exact x0.2 _ hz _ (fst.trans List.infix_append_left) fv
    · exact y0.2 _ hz _ (snd.trans List.infix_append_right) fv
    have tail := List.suffix_append L I
    have le : Y.length ≤ I.length := by
      by_contra! large
      have cross := List.suffix_of_suffix_length_le tail hy large.le
      have fi := Sec72.fracPower_infix fv (cross.isInfix.trans List.infix_append_left)
      have big := old_long lb ha hb lt sub late fr ip short early na old hit hz fi
      have rz : Selection.Root T k z := (Selection.root_iff one).mp hz
      obtain ⟨j,pref⟩ := S41.fracPower_cycle (Sec72.fracPower_infix fi lit)
        (inside.length_le.trans big.le)
      exact hc.excludes rz ⟨j,pref.isInfix⟩
    have part := List.suffix_of_suffix_length_le hy tail le
    have vu : Y++U <:+: I++Q :=
      List.infix_append_iff.mpr (.inr (.inr ⟨Y,U,rfl,part,hu⟩))
    apply y0.2 _ hz _ _ fv
    rw [List.append_assoc]
    exact vu.trans List.infix_append_right
  rw [same_kernel rels]
  apply Bridge.subword (by omega) rfl sel (widen (p:=44) ⟨oldcan,fit⟩ (by decide)) (List.infix_refl _)
  intro e
  have sz := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_nil] at sz
  have := ha.prim.length_pos;omega

#print axioms dense_mix
end Burnside253.Paths.WindowTurn
