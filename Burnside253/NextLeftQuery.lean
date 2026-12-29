-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeftChart
import Burnside253.ViewNeutral
import Burnside253.ViewPath

/-! In the trimmed case the final unchanged column still determines
requests until the first continuing query. A head whose winner changed
there has a large opposite entry in the old minimum column. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i j u : ℕ}

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem head_column (fixed : ZeroTest B n) (lo : 0 < i) (hi : i+1 = u)
    (sil : silent A i true ↔ silent B i true)
    (ch : HeadChange A n i) :
    ¬silent A i true ∧
      (((entry A i).p < (entry A (i+1)).p ∧ HeadChange A n (i+1)) ∨
        TestChange A B n (i+1)) := by
  have lft : silent A i false ↔ silent B i false := by
    have ha := h.lastA.2
    have hb := h.lastB.2
    have both : live A (next i false) ↔ live B (next i false) := by simp [next,live];omega
    simp only [silent,flat,site,both,h.read (i:=i) (by omega),h.read (i:=next i false) (by simp [next];omega)]
  have left : allow A n (solve A n) i false = allow B n zero i false := by
    have prev : next i false < u := by simp [next];omega
    funext s
    rw [allow_zero,allow]
    simp only [lft,h.left prev,← h.read prev,← h.read (by omega : i < u)]
    rw [show next i false = i-1 from rfl]
    split
    · rfl
    split
    · next gt => rw [ch.2.resolve_left gt.not_ge];cases s <;> rfl
    · rfl
  have diff : allow A n (solve A n) i true ≠ allow B n zero i true := by
    intro eq
    have opp : step A n (solve A n) i = step B n zero i := by
      simp only [step,h.liveA lo (by omega),h.liveB lo (by omega),↓reduceIte,left,eq,
        pick,optimal,basis,site,h.paidAt (i:=i) (by omega),h.read (i:=i) (by omega)]
    rw [← solve_eq,ch.1,fixed _ (h.liveB lo (by omega))] at opp
    contradiction
  have cmp (b : Bool) : allow B n zero i true b = if silent A i true then !b
      else if (entry A i).p < (entry A (i+1)).p then !b else
        request n (walk B (i+1) true) 0 b := by
    simp only [allow_zero,← sil,← h.read (i:=i) (by omega),← h.period (i:=next i true) hi.le]
    rfl
  have snd : ¬silent A i true := by
    intro e
    apply diff
    funext b
    rw [cmp,allow,ite_eq_left e,ite_eq_left e]
  refine ⟨snd,?_⟩
  by_cases gt : (entry A i).p < (entry A (i+1)).p
  · left
    refine ⟨gt,?_,.inl (by simpa only [Nat.add_sub_cancel] using gt.le)⟩
    apply Bool.eq_true_of_not_eq_false
    intro no
    apply diff
    funext b
    rw [cmp,allow,ite_eq_right snd,ite_eq_right snd,show next i true = i+1 from rfl,ite_eq_left gt,ite_eq_left gt,no]
    cases b <;> rfl
  · right
    by_contra none
    apply diff
    funext b
    rw [cmp,allow,ite_eq_right snd,ite_eq_right snd,show next i true = i+1 from rfl,ite_eq_right gt,ite_eq_right gt]
    exact not_ne_iff.mp fun ne => none ⟨0,b,ne⟩


end PrefixMatch
end Burnside253.Incoming

namespace Burnside253.Paths.Track.Records.Trimmed
open Descending Adaptive Incoming
variable {A B : Chain} {n : ℤ} {i j u : ℕ}
variable (t : Trimmed A B u)
include t

theorem seen (lin : linearly A) (lin' : linearly B) (fixed : ZeroTest B n)
    (lo : 0 < i) (head : HeadChange A n i) (start : i ≤ u) :
    Seen A B n u := by
  rcases start.eq_or_lt with rfl|lt
  · exact .inl head
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.pref.lastA.1.ne'
  have seen := t.pref.seen_all fixed lo head (show i ≤ j by omega) (by omega)
  rcases seen with head'|test
  · have sil : silent A j true ↔ silent B j true := by
      have both : live A (j+1) ↔ live B (j+1) := iff_of_true t.pref.lastA t.pref.lastB
      have left : flat (site A j true) ↔ flat (site B j true) := by
        simp only [flat,site,t.pref.read (i:=j) (by omega)]
      simp only [silent,both,left,Bool.not_true,show next j true = j+1 from rfl,
        t.pref.end_left t.col lin lin']
    rcases (t.pref.head_column fixed (by omega) rfl sil head').2 with ⟨_,ch⟩|ch
    · exact .inl ch
    · exact .inr ch
  exact .inr (t.pref.test_more (by omega) (by omega) test).2.1

theorem continues (test : TestChange A B n u) :
    ∃ k s, (atSite A u true).calc.Continues n (phase (atSite A u true) k) s := by
  obtain ⟨k,s,diff⟩ := test
  refine ⟨k,s,?_⟩
  intro same
  have cmp := t.pref.shared_test t.payCol n k s
  have f : flat (atSite B u true).t := t.payFlat
  have eq := calc_flat (n:=n) (c:=atSite B u true) f (phase (atSite B u true) k) s
  apply diff
  rw [walk_eq t.pref.lastA,walk_eq t.pref.lastB,request_flat (c:=atSite B u true) f,
    request,ite_eq_left same]
  exact cmp.trans eq

theorem sound (v : Incoming.Valid A n) (w : Incoming.Valid B n)
    (fixed : ZeroTest B n) (hu : live A (u+1))
    (lo : 0 < i) (bit : Incoming.solve A n i = true) (start : i ≤ u) :
    ¬ silent A u true := by
  intro stop
  have flatA := (stop.resolve_left (not_not.mpr hu)).1
  have eq : (entry A u).F = (entry B u).F := by
    funext l b r
    cases r
    · exact t.col l b
    exact (flatA l b).symm.trans ((t.col l b).trans (t.flatB l b))
  have paid : (paySite A u true).F = (paySite B u true).F := by
    funext l b r
    cases r
    · exact t.payCol l b
    exact (paid_of_flat flatA l b).symm.trans ((t.payCol l b).trans (t.payFlat l b))
  have test (z : ℕ) (lz : 0 < z) (le : z ≤ u) : Incoming.step A n zero z = false :=
    (t.pref.flat_step v w eq paid flatA (fun l r v _ _ _ => t.tie l r v) lz le).trans
      (fixed z (t.pref.liveB lz le))
  have no := segment_zero t.pref.lastA test (.inl stop) lo start
  exact Bool.noConfusion (no.symm.trans bit)

end Burnside253.Paths.Track.Records.Trimmed

