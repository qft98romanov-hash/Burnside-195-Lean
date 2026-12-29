-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lower227Join
import Burnside253.FastBase
import Burnside253.FastMix
import Burnside253.GlueHidden
import Burnside253.SpliceFit
import Burnside253.Products227
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track First BurnsideOdd.S71d Burnside253.Stage
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

theorem mix_seed (hn : 3 ≤ n) (ho : n%2=1) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), Selection.UpTo U 1 ∧ Mix U := by
  obtain ⟨U,hs,_,_,_,nf⟩ := First.initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  refine ⟨U,⟨fun _ => hs 1 le_rfl, fun j hj h => False.elim (by omega)⟩,?_⟩
  intro a Z L R P Q pa ca fresh _ _ x y
  rcases run_or_break (FreeGroup.IsReduced.infix ca List.infix_append_left)
    (List.length_pos_iff.mp pa.length_pos) with ⟨e,c,ec⟩|⟨c,d,sub,ne⟩
  · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
    have one := pa _ _ h
    rw [one,S41.pow_one] at h
    exfalso
    apply fresh 1 le_rfl
    rw [(hs 1 le_rfl).1 rfl,h]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,← List.replicate_add]
    exact isReduced_rep _ _
  unfold joinAt at x y ⊢
  have u := (nf _).mp x
  have v := (nf _).mp y
  refine U.ih9 _ le_rfl _ _ ?_ (List.infix_refl _) ?_
  swap
  · intro e
    have sz := congrArg List.length e
    simp only [List.length_append,length_flatten_replicate,List.length_nil] at sz
    have := pa.length_pos;omega
  apply (nf _).mpr
  exact NF.glue (u.infix List.infix_append_left)
    (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
    (sub.trans (show a <:+: (List.replicate 2 a).flatten by
      have s:= S41.pow_prefix_pow a (by decide : 1 ≤ 2)
      rw [S41.pow_one] at s;exact s.isInfix)) ne

theorem Mix.promote (mix : Mix T) (lb : 195 ≤ n) (ho : n%2=1)
    (_hs : Selection.UpTo T k) (_hk : 0 < k)
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) : Mix T' := by
  intro a Z L R P Q pa ca fresh old ten x y
  rw [can] at old x y
  have ha : NewFree T a := ⟨pa,ca,fun j hj => by rw [← rels j hj];exact fresh j hj⟩
  have x0 := TailChart.fixed_strip (by omega) x
  have y0 := TailChart.fixed_strip (by omega) y
  have z0 := (TailChart.fixed_strip (by omega) old).1
  have z1 := x0.1
  have z2 := y0.1
  obtain ⟨b,hb,cyc,_⟩ := ha.hidden_root (by omega) z0 ten
  have cyc2 := cyc.infix_double
  rw [←S41.pow_two] at cyc2
  obtain ⟨I,J,splice⟩ := cyc2
  have oldcan : joinAt a 2 L Q ∈ T.Can k := by
    have eq (A B : Wd m) : joinAt a 2 A B = (A++I)++(List.replicate 10 b).flatten++(J++B) := by
      rw [joinAt,←splice];simp only [List.append_assoc,Paths.ten]
    rw [eq] at z1 z2 ⊢
    exact T.ih11 k le_rfl b _ _ _ _ hb.prim hb.red hb.fresh z1 z2 10 le_rfl
  have fit : Fits (roots (withRoots T) n) (n+44) (joinAt a 2 L Q) := by
    intro b hb V sub fv
    unfold joinAt at sub
    rcases List.infix_append_iff.mp sub with fst | snd | ⟨Y,Z,rfl,hy,hz⟩
    · exact x0.2 _ hb _ (fst.trans List.infix_append_left) fv
    · exact y0.2 _ hb _ (snd.trans List.infix_append_right) fv
    have tail := List.suffix_append L (List.replicate 2 a).flatten
    have le : Y.length ≤ (List.replicate 2 a).flatten.length := by
      by_contra! lt
      have cross := List.suffix_of_suffix_length_le tail hy lt.le
      have bad := splice_overlap (by omega) (D:=withRoots T) rfl pa ha.2.2 z0 ten hb
        (show FracPower a (List.replicate 2 a).flatten from ⟨2,List.infix_rfl⟩)
        (Sec72.fracPower_infix fv (cross.isInfix.trans List.infix_append_left))
      rw [length_flatten_replicate] at bad
      omega
    have suf := List.suffix_of_suffix_length_le hy tail le
    have sub : Y++Z <:+: (List.replicate 2 a).flatten++Q :=
      List.infix_append_iff.mpr (.inr (.inr ⟨Y,Z,rfl,suf,hz⟩))
    apply y0.2 _ hb _ _ fv
    rw [joinAt,List.append_assoc]
    exact sub.trans List.infix_append_right
  rw [same_kernel rels]
  apply Bridge.subword (by omega) rfl _hs (widen (p:=44) ⟨oldcan,fit⟩ (by decide)) (List.infix_refl _)
  intro e
  have sz := congrArg List.length e
  simp only [joinAt,List.length_append,length_flatten_replicate,List.length_nil] at sz
  have := pa.length_pos;omega


theorem six_seed (hn : 3 ≤ n) (ho : n%2=1) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), Selection.UpTo U 1 ∧ Mix U ∧ Splice6 U := by
  obtain ⟨U,hs,_,_,_,nf⟩ := First.initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  refine ⟨U,⟨fun _ => hs 1 le_rfl, fun j hj h => False.elim (by omega)⟩,?_⟩
  constructor
  · intro a Z L R P Q pa ca fresh _ _ x y
    rcases run_or_break (FreeGroup.IsReduced.infix ca List.infix_append_left)
      (List.length_pos_iff.mp pa.length_pos) with ⟨e,c,ec⟩|⟨c,d,sub,ne⟩
    · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
      have one := pa _ _ h
      rw [one,S41.pow_one] at h
      exfalso
      apply fresh 1 le_rfl
      rw [(hs 1 le_rfl).1 rfl,h]
      refine ⟨[c],rfl,?_,rfl⟩
      change FreeGroup.IsReduced (_ ++ _)
      rw [List.flatten_replicate_singleton,← List.replicate_add]
      exact isReduced_rep _ _
    unfold joinAt at x y ⊢
    have u := (nf _).mp x
    have v := (nf _).mp y
    refine U.ih9 _ le_rfl _ _ ?_ (List.infix_refl _) ?_
    swap
    · intro e
      have sz := congrArg List.length e
      simp only [List.length_append,length_flatten_replicate,List.length_nil] at sz
      have := pa.length_pos;omega
    apply (nf _).mpr
    exact NF.glue (u.infix List.infix_append_left)
      (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
      (sub.trans (show a <:+: (List.replicate 2 a).flatten by
        have s:= S41.pow_prefix_pow a (by decide : 1 ≤ 2)
        rw [S41.pow_one] at s;exact s.isInfix)) ne
  constructor
  intro a Z L R P Q pa ca fresh _ _ x y
  rcases run_or_break (FreeGroup.IsReduced.infix ca List.infix_append_left)
    (List.length_pos_iff.mp pa.length_pos) with ⟨e,c,ec⟩|⟨c,d,sub,ne⟩
  · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
    have one := pa _ _ h
    rw [one,S41.pow_one] at h
    exfalso
    apply fresh 1 le_rfl
    rw [(hs 1 le_rfl).1 rfl,h]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,← List.replicate_add]
    exact isReduced_rep _ _
  unfold joinAt at x y ⊢
  have u := (nf _).mp x
  have v := (nf _).mp y
  apply (nf _).mpr
  exact NF.glue (u.infix List.infix_append_left)
    (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
    (sub.trans (show a <:+: (List.replicate 6 a).flatten by
      have s:= S41.pow_prefix_pow a (by decide : 1 ≤ 6)
      rw [S41.pow_one] at s;exact s.isInfix)) ne

theorem Splice6.promote [Burnside253.Paths.Hub.Stable T] (mix : Splice6 T) (lb : 195 ≤ n) (ho : n%2=1)
    (_hs : Selection.UpTo T k) (_hk : 0 < k)
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) : Splice6 T' := by
  constructor
  intro a Z L R P Q pa ca fresh old ten x y
  rw [can] at old x y ⊢
  have ha : NewFree T a := ⟨pa,ca,fun j hj => by rw [← rels j hj];exact fresh j hj⟩
  exact mix.fixed lb ha old ten x y

theorem via_six (lb : 195 ≤ n) (ho : n%2=1)
    (prod : ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
      Selection.UpTo T (j+1) → Mix T → Splice6 T → IH10At lb T) :
    Infinite (Burnside 2 n) := by
  obtain ⟨U,h,hu⟩ := six_seed (by omega) ho
  have par : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  refine infinite_of_next par (fun _ T => Mix T ∧ Splice6 T) ⟨U,h,hu⟩ ?_
  intro j u
  have hs := u.2.1
  obtain ⟨hmix,six⟩ := u.2.2
  letI : Stable u.1 := ⟨hmix,lb,ho,hs,by omega⟩
  letI : Splice6 u.1 := six
  have local_ok := (products_local_iff lb ho hs (by omega) (.inl hmix)).mp
    ((products_iff_ih10 lb ho hs (by omega)).mpr (prod j u.1 hs hmix six))
  rw [Decided.fixed_eq227 lb ho hs (by omega)] at local_ok
  obtain ⟨dec,d⟩ := (Decided.full_iff227 lb ho hs (by omega)).mp local_ok
  let D := {Decided.data227 lb u.1 with dec := dec}
  have inp : Step.Input u.1 D ((n+83)/2) := Inside.input_of_rows par _ _ d
  refine ⟨D,inp,hmix.promote lb ho hs (by omega) ?_ ?_,six.promote lb ho hs (by omega) ?_ ?_⟩
  · change (setData u.1 D).Can (j+1+1) = _
    rw [setData_Can_succ, Decided.fixed_eq227 lb ho hs (by omega)]
    rfl
  · intro i hi
    change (setData u.1 D).Rel i = _
    by_cases eq : i = j+1+1
    · subst i
      rw [setData_rel_succ,setData_rel_succ]
      rfl
    rw [setData_rel_of_le u.1 D (by omega),setData_rel_of_le u.1 (withRoots u.1) (by omega)]
  · change (setData u.1 D).Can (j+1+1) = _
    rw [setData_Can_succ, Decided.fixed_eq227 lb ho hs (by omega)]
    rfl
  · intro i hi
    change (setData u.1 D).Rel i = _
    by_cases eq : i = j+1+1
    · subst i
      rw [setData_rel_succ,setData_rel_succ]
      rfl
    rw [setData_rel_of_le u.1 D (by omega),setData_rel_of_le u.1 (withRoots u.1) (by omega)]
#print axioms via_six
end Burnside253.Paths.Hub

