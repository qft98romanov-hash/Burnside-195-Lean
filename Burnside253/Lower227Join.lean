-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastMix
import Burnside253.FastWidth

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain live entry)
open Decided (fixedWords)
variable {m n k N M i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {X Y Z L R P Q a U : Wd m} {A B : Chain}
    {g : Cube T (withRoots T) hn N p O}

theorem prefix_ten (hd : 10 ≤ d) (ex : X = joinAt a d L Q) :
    ∃ U, X = L++(List.replicate 10 a).flatten++U := by
  refine ⟨(List.replicate (d-10) a).flatten++Q,?_⟩
  rw [ex,joinAt]
  conv => lhs;arg 1;arg 2;rw [show d = 10+(d-10) by omega,flatten_replicate_add]
  simp only [List.append_assoc]

theorem fixed_short_join227 [Stable T] [mix : Splice6 T] (bound : 195 ≤ n) (ha : NewFree T a)
    (hx : joinAt a 10 L R ∈ fixedWords T) (hy : joinAt a 10 P Q ∈ fixedWords T)
    (hd : 10 ≤ d) (le : d ≤ 11) : joinAt a d L Q ∈ fixedWords T := by
  have x : joinAt a 6 (L++(List.replicate 2 a).flatten) ((List.replicate 2 a).flatten++R) ∈ fixedWords T := by
    have e : 10 = 2+6+2 := by decide
    simp only [joinAt,e,flatten_replicate_add,List.append_assoc] at hx ⊢
    exact hx
  have y : joinAt a 6 (P++(List.replicate (12-d) a).flatten) ((List.replicate (d-8) a).flatten++Q) ∈ fixedWords T := by
    have e : 10 = (12-d)+6+(d-8) := by omega
    simp only [joinAt,e,flatten_replicate_add,List.append_assoc] at hy ⊢
    exact hy
  have splice := mix.fixed bound ha hx (show ten a <:+: joinAt a 10 L R from List.infix_append _ _ _) x y
  rw [joinAt,show d=2+6+(d-8) by omega,flatten_replicate_add,flatten_replicate_add]
  simpa only [joinAt,List.append_assoc] using splice

theorem fixed_join227 [Stable T] [mix : Splice6 T] (bound : 195 ≤ n) (ha : NewFree T a)
    (hx : joinAt a 10 L R ∈ fixedWords T) (hy : joinAt a 10 P Q ∈ fixedWords T)
    (hd : 10 ≤ d) : joinAt a d L Q ∈ fixedWords T := by
  induction d,hd using Nat.le_induction with
  | base => exact fixed_short_join227 bound ha hx hy le_rfl (by decide)
  | succ d hd ih =>
    obtain ⟨V,pref⟩ := prefix_ten hd (rfl : joinAt a d L Q = _)
    have add : joinAt a (d+1) L Q = joinAt a 11 L V := by
      have rest : (List.replicate d a).flatten++Q = (List.replicate 10 a).flatten++V := by
        rw [joinAt,List.append_assoc,List.append_assoc] at pref
        exact List.append_cancel_left pref
      simp only [joinAt,List.replicate_succ,List.flatten_cons,List.append_assoc]
      simpa only [List.replicate_succ,List.flatten_cons,List.append_assoc] using
        congrArg (fun t => L++(a++t)) rest
    rw [pref] at ih
    have ok := fixed_short_join227 (d:=11) (L:=L) (R:=V) (P:=L) (Q:=V) bound ha ih ih
      (by decide) le_rfl
    rw [add]
    exact ok

variable {F G V : Wd m}

namespace TailChart
theorem mixed_band [Stable T] (t : TailChart T P L U V) (lb : 195 ≤ n)
    (mem : P++Q ∈ fixedWords T) (gate : Mix T ∨ 210 ≤ n) :
    Strip T (withRoots T) (n-144) (T.can k P) := by
  rcases gate with mix|large
  · have hx := fixed_strip38 mix (by omega) mem
    refine ⟨t.strip.1,?_⟩
    rw [t.target]
    have sub := t.source_prefix.trans (List.prefix_append P Q)
    exact ((hx.2.infix sub.isInfix).append t.short_right).mono (by omega)
  exact t.band large

theorem output227 [Stable T] (t : TailChart T P L U V) (lb : 195 ≤ n)
    (odd : n%2=1) (sel : Selection.UpTo T k) (pos : 0 < k)
    (mem : P++Q ∈ fixedWords T) (gate : Mix T ∨ 210 ≤ n) :
    Computed T (T.can k P) (Decided.rule227 lb T P) := by
  apply (Decided.band227 lb odd sel pos).mpr
  refine ⟨Track.Flexible.of_strip (by omega) (t.mixed_band (by omega) mem gate),?_⟩
  have can := (Decided.fixed_spec227 lb odd sel pos).1.can_ext P
  exact can.symm

end TailChart

#print axioms fixed_join227
end Burnside253.Paths.Hub
