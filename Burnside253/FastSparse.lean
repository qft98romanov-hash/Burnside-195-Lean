-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastDense
import Burnside253.FastAlign

/-! A long dense reading spends at most three of its periods
in each free shoulder and in the part between the two shoulders. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {P Q a b U V W L R D E : Wd m}

private theorem inside_piece {s t : ℕ} (l : P.length ≤ s) (h : t ≤ P.length+U.length) :
    Transport.part (P++U++Q) s t <:+: U := by
  by_cases lo : s ≤ t
  swap
  · rw [Transport.part,Nat.sub_eq_zero_of_le (by omega),List.take_zero]
    exact List.nil_prefix.isInfix
  have eq : Transport.part (P++U++Q) P.length (P.length+U.length) = U := by
    rw [Transport.part,Nat.add_sub_cancel_left,List.append_assoc,List.drop_left,List.take_left]
  rw [Transport.part,Transport.phase_eq _ l
      (show s+(t-s) ≤ P.length+U.length by omega),eq]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private theorem common_piece (eq : L++W++R = P++U++Q) :
    ∃ S, S <:+: U ∧ S <:+: W ∧ S.length =
      min (P.length+U.length) (L.length+W.length) - max P.length L.length := by
  let l := max P.length L.length
  let t := min (P.length+U.length) (L.length+W.length)
  refine ⟨Transport.part (P++U++Q) l t,
    inside_piece (le_max_left ..) (min_le_left ..),?_,Transport.size ?_⟩
  · rw [←eq]
    exact inside_piece (le_max_right ..) (min_le_right ..)
  · rw [List.length_append,List.length_append]
    unfold t;omega

private theorem sparse_side (hn : 1 ≤ n) (rt : Selection.Root T k a) (dense : Dense T a)
    (eq : L++D++R = P++U++Q) (fu : FracPower a U) (fd : Fits (nextRoots T hn).set 20 D) :
    2*(min (P.length+U.length) (L.length+D.length) - max P.length L.length) ≤ 5*a.length := by
  obtain ⟨S,sub,inside,len⟩ := common_piece eq
  rw [←len]
  exact dense.short hn rt (Sec72.fracPower_infix fu sub) (fd.infix inside)

private theorem sparse_same (hn : 1 ≤ n) (rt : Selection.Root T k a)
    (eq : L++W++R = P++U++Q) (fu : FracPower a U)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : 127*a.length ≤ U.length)
    (hb : Selection.Root T k b) (same : b.length=a.length) (fb : FracPower b W)
    (fw : Fits (nextRoots T hn).set 22 W)
    (guard : OneGuard (nextRoots T hn) L W a.length ∧
      OneGuard (nextRoots T hn) (invRev R) (invRev W) a.length) :
    min (P.length+U.length) (L.length+W.length) - max P.length L.length ≤ 3*a.length := by
  by_contra! high
  obtain ⟨x,_,px,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) hn rfl)
    occ ((at_root (D:=withRoots T) rfl hn).mpr rt) fu
  obtain ⟨j,see⟩ := (frac_iff hb.prim L W R).mp fb
  rw [eq] at see
  have mt := run.toReads.common see (l:=max P.length L.length)
    (r:=min (P.length+U.length) (L.length+W.length))
    (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  have line := eq_of_one mt (show x.p = b.length from px.trans same.symm) (by omega)
  rw [←line] at see
  obtain ⟨lo,hi⟩ := run.contains see (by omega) (by omega)
  have pre : P <+: L++W++R := ⟨U++Q,by rw [eq,List.append_assoc]⟩
  obtain ⟨A,pa⟩ := List.prefix_of_prefix_length_le pre
    (show L <+: L++W++R from ⟨W++R,by rw [List.append_assoc]⟩) lo
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  have suf : Q <:+ L++W++R := ⟨P++U,eq.symm⟩
  obtain ⟨B,bq⟩ := List.suffix_of_suffix_length_le suf (List.suffix_append _ R) (by omega)
  have mid : A++W++B = U := by
    rw [←pa,←bq] at eq
    apply List.append_cancel_left (as:=P)
    apply List.append_cancel_right (bs:=Q)
    simpa only [List.append_assoc] using eq
  have left : A.length < 10*a.length := by
    apply guard.1 (by omega) a rt rfl A ⟨P,pa⟩
    apply Sec72.fracPower_infix fu
    rw [←mid];exact List.infix_append_left
  have right : (invRev B).length < 10*a.length := by
    apply guard.2 (by rw [FreeGroup.invRev_length];omega) (invRev a) (rt.inverse le_rfl)
      FreeGroup.invRev_length (invRev B) (S71d.invRev_suffix_of_prefix (show B <+: R from ⟨Q,bq⟩))
    apply Sec72.fracPower_infix (fracPower_invRev fu)
    rw [←mid,FreeGroup.invRev_append,FreeGroup.invRev_append,←List.append_assoc]
    exact List.infix_append_left
  have width := fw _ hb W (List.infix_refl _) fb
  rw [FreeGroup.invRev_length] at right
  rw [←mid,List.length_append,List.length_append] at long
  omega

theorem sparse (hn : 1 ≤ n) (rt : Selection.Root T k a) (dense : Dense T a)
    (eq : L++D++W++E++R = P++U++Q) (fu : FracPower a U)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : 127*a.length ≤ U.length) (fd : Fits (nextRoots T hn).set 20 D)
    (fe : Fits (nextRoots T hn).set 20 E)
    (word : ∃ b ∈ (nextRoots T hn).set, b.length=q ∧ FracPower b W)
    (fw : Fits (nextRoots T hn).set 22 W)
    (guard : OneGuard (nextRoots T hn) (L++D) W q ∧
      OneGuard (nextRoots T hn) (invRev R++invRev E) (invRev W) q) :
    min (P.length+U.length) (L.length+(D++W++E).length) - max P.length L.length ≤ 8*a.length := by
  have left := sparse_side (L:=L) (R:=W++E++R) hn rt dense
    (by simpa only [List.append_assoc] using eq) fu fd
  have right := sparse_side hn rt dense eq fu fe
  have mid : L++D++W++(E++R) = P++U++Q := by simpa only [List.append_assoc] using eq
  have gap : min (P.length+U.length) ((L++D).length+W.length) -
      max P.length (L++D).length ≤ 3*a.length := by
    obtain ⟨b,hb,per,fb⟩ := word
    by_cases same : b.length=a.length
    · apply sparse_same hn rt mid fu occ long hb same fb fw
      rw [FreeGroup.invRev_append,←same,per]
      exact guard
    obtain ⟨S,sub,inside,len⟩ := common_piece mid
    rw [←len]
    exact dense.other hn rt (Sec72.fracPower_infix fu sub) hb (Sec72.fracPower_infix fb inside) same
  simp only [List.length_append] at right gap ⊢
  omega

theorem sparse_pair6 (hn : 1 ≤ n) (rt : Selection.Root T k a) (dense : Dense T a)
    (eq : L++D++E++R = P++U++Q) (fu : FracPower a U)
    (fd : Fits (nextRoots T hn).set 20 D) (fe : Fits (nextRoots T hn).set 20 E) :
    min (P.length+U.length) (L.length+(D++E).length) - max P.length L.length ≤ 6*a.length := by
  have left := sparse_side (L:=L) (R:=E++R) hn rt dense
    (by simpa only [List.append_assoc] using eq) fu fd
  have right := sparse_side hn rt dense eq fu fe
  simp only [List.length_append] at right ⊢
  omega

theorem sparse_pair (hn : 1 ≤ n) (rt : Selection.Root T k a) (dense : Dense T a)
    (eq : L++D++E++R = P++U++Q) (fu : FracPower a U)
    (_occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (_long : 127*a.length ≤ U.length)
    (fd : Fits (nextRoots T hn).set 20 D) (fe : Fits (nextRoots T hn).set 20 E) :
    min (P.length+U.length) (L.length+(D++E).length) - max P.length L.length ≤ 8*a.length := by
  have := sparse_pair6 hn rt dense eq fu fd fe
  omega

end Burnside253.Paths.WindowTurn
