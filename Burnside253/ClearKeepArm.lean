-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearArmRight
import Burnside253.ClearKeepSix

/-! Arm bounds for a kept interval. An active predecessor allows the
two-separator argument. When the predecessor is absent the prefix itself
is unchanged, so the common arm cannot even enter the window. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N j c w s a d B z e f : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U M V W X Z : Wd m}

namespace ClearCopy
variable {S : Finset ℕ}

theorem no_previous (cp : ClearCopy O Y S j c w s)
    (missing : ∀ i ∈ S, j < i) (in_word : U <+: O.w)
    (ml : ¬ ReachesLeft Y.w U F) (inside : F.length ≤ c+w) :
    U.length ≤ F.length := by
  by_contra! long
  have copy := cp.prefix_same missing
  have left := List.take_prefix (c+w+1) Y.w
  have right : Y.w.take (c+w+1) <+: O.w := by rw [copy];exact List.take_prefix _ _
  have bound := cp.bound
  have hi : F.length < (Y.w.take (c+w+1)).length := by rw [List.length_take];omega
  apply ml
  rcases le_total U.length (Y.w.take (c+w+1)).length with le|ge
  · exact ⟨U,(List.prefix_of_prefix_length_le in_word right le).trans left,
      List.prefix_refl _,long⟩
  exact ⟨_,left,List.prefix_of_prefix_length_le right in_word ge,hi⟩

theorem no_next (cp : ClearCopy O Y S j c w s)
    (missing : ∀ i ∈ S, i ≤ j) (in_word : V <:+ O.w)
    (mr : ¬ ReachesRight Y.w V G) (inside : c + G.length ≤ Y.w.length) :
    V.length ≤ G.length := by
  by_contra! long
  have copy := cp.suffix_same missing
  have left := List.drop_suffix (c-1) Y.w
  have right : Y.w.drop (c-1) <:+ O.w := by rw [copy];exact List.drop_suffix _ _
  have pos := cp.pos
  have hi : G.length < (Y.w.drop (c-1)).length := by rw [List.length_drop];omega
  apply mr
  rcases le_total V.length (Y.w.drop (c-1)).length with le|ge
  · exact ⟨V,(List.suffix_of_suffix_length_le in_word right le).trans left,
      List.suffix_refl _,long⟩
  exact ⟨_,left,List.suffix_of_suffix_length_le right in_word ge,hi⟩

end ClearCopy

namespace Records

theorem kept_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream53 T one W) (eq : Y.w = F++ten W++G)
    (ml : ¬ ReachesLeft Y.w U F)
    (cut : AtCut T one Y (active N (Incoming.solve A n)) F.length W.length j a d B z)
    (hz : 2 ≤ z)
    (tr : Trims T one Y a (a+z*W.length) B d e f)
    (cp : ClearCopy O Y (active N (Incoming.solve A n)) j (a+e) (z*W.length+B-(e+f)) s) :
    U.length < s+(min (z*W.length+B-(e+f)) (2*W.length+B-22*d)) := by
  have lo := cut.lo
  have ⟨el,eh⟩ := tr.lo
  have ⟨fl,fh⟩ := tr.hi
  have big := cut.wide
  have gap := cut.step
  have space := Nat.mul_le_mul_right W.length hz
  by_cases act : ∃ i ∈ active N (Incoming.solve A n), i ≤ j
  · obtain ⟨i,hi,before⟩ := act
    have fst := cut.bars 0 (by omega)
    have mid := cut.bars 1 (by omega)
    simp only [zero_mul,one_mul,add_zero] at fst mid
    have space := Nat.mul_le_mul_right W.length hz
    have high := cut.hi
    by_cases two : z = 2
    · subst z
      have res := h.three_left ix tg fixed pre src stream eq cp hi
        before fst mid (cut.bars 2 hz) lo high eh fh tr.front tr.back big gap le_rfl
      omega
    have move := Nat.mul_le_mul_right W.length (show 3 ≤ z by omega)
    have rev : Bar (nextRoots T one) (FreeGroup.invRev Y.w) d
        ⟨Y.w.length-(a+2*W.length+B),B⟩ := (cut.bars 2 hz).mirror (D:=withRoots T) rfl
    have res := h.three_left ix tg fixed pre src stream eq cp hi before fst mid
      (cut.bars 2 hz) lo (by omega) eh (f:=11*d) (by omega)
      tr.front (noSpill_eighteen rev big) big gap (by omega)
    omega
  have miss : ∀ i ∈ active N (Incoming.solve A n), j < i :=
    fun i hi => lt_of_not_ge (fun ij => act ⟨i,hi,ij⟩)
  have short := cp.no_previous miss src ml (by omega)
  have := cp.first miss
  omega

theorem kept_right [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : Z ∈ Decided.fixedWords T) (suf : V <:+ Z) (src : V <:+ O.w)
    (stream : Stream53 T one W) (eq : Y.w = F++ten W++G)
    (mr : ¬ ReachesRight Y.w V G)
    (cut : AtCut T one Y (active N (Incoming.solve A n)) F.length W.length j a d B z)
    (hz : 2 ≤ z)
    (tr : Trims T one Y a (a+z*W.length) B d e f)
    (cp : ClearCopy O Y (active N (Incoming.solve A n)) j (a+e) (z*W.length+B-(e+f)) s) :
    s+(z*W.length+B-(e+f)) < (O.w.length-V.length)+(min (z*W.length+B-(e+f)) (2*W.length+B-22*d)) := by
  have high := cut.hi
  have big := cut.wide
  have gap := cut.step
  have space := Nat.mul_le_mul_right W.length hz
  have ⟨el,eh⟩ := tr.lo
  have ⟨fl,fh⟩ := tr.hi
  have big := cut.wide
  have gap := cut.step
  have space := Nat.mul_le_mul_right W.length hz
  by_cases act : ∃ i ∈ active N (Incoming.solve A n), j < i
  · obtain ⟨i,hi,after⟩ := act
    let t := z-2
    have et : t+2=z := by unfold t;omega
    have ez : z*W.length = t*W.length+2*W.length := by rw [←Nat.add_mul,et]
    have mid := cut.bars (t+1) (by omega)
    rw [Nat.succ_mul,← Nat.add_assoc] at mid
    have last := cut.bars z le_rfl
    rw [ez,← Nat.add_assoc] at last
    have lo := cut.lo
    have back := tr.back
    rw [ez,← Nat.add_assoc] at back
    by_cases two : z = 2
    · have te : t*W.length=0 := by rw [show t=0 by unfold t;omega,zero_mul]
      have front : NoSpill (nextRoots T one) Y.w (a+t*W.length) B e := by
        rw [te,add_zero]
        exact tr.front
      have res := h.three_right ix tg lb fixed suf src stream eq cp hi after (cut.bars t (by omega))
        mid last (by omega) (by omega) eh fh front back big gap (by omega) (by omega)
      omega
    have move := Nat.mul_le_mul_right W.length (show 3 ≤ z by omega)
    have res := h.three_right ix tg lb fixed suf src stream eq cp hi after (cut.bars t (by omega))
      mid last (by omega) (by omega) (e:=11*d) (by omega) fh
      (noSpill_eighteen (cut.bars t (by omega)) big) back big gap (by omega) (by omega)
    omega
  have miss : ∀ i ∈ active N (Incoming.solve A n), i ≤ j :=
    fun i hi => Nat.le_of_not_gt (fun ji => act ⟨i,hi,ji⟩)
  have len : Y.w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have short := cp.no_next miss src mr (by omega)
  have := cp.last miss
  have old := cp.oldBound
  omega

end Records
end Burnside253.Paths.Track
