-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.RepeatStep

/-! Amortizing successive turns over arbitrarily many copies. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

/-- Fixed exterior words witnessing all sufficiently long old powers.
Any excluded initial copies can be moved to the first exterior word. -/
def Recurs (T : TowerFull m n 10 0 (i : ℕ∞)) (W : Wd m) : Prop :=
  ∃ L R : Wd m, ∀ j, L++prod W j++R ∈ T.Can i

/-- A uniform additive constant, depending on the word but not the power. -/
def Slope (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (W : Wd m) (h : ℕ) : Prop :=
  ∃ C, ∀ j, score (current T D) (T.can i (prod W j)) ≤ j*h+C

theorem Recurs.rotate (h : Recurs T A) (q : ℕ) : Recurs T (A.rotate q) := by
  obtain ⟨L,R,g⟩ := h
  let t := q % A.length
  refine ⟨L++A.take t,A.drop t++R,fun j => ?_⟩
  specialize g (j+1)
  rw [List.rotate_eq_drop_append_take_mod]
  have e := Sec72.pow_split (A.take t) (A.drop t) j
  rw [List.take_append_drop] at e
  unfold prod at g ⊢
  rw [e] at g
  simpa only [t,List.append_assoc] using g

variable (sel : D.Rel = Selection.nextRel T i) (hn : 110 ≤ n)

include sel hn in
theorem peel (V W : Wd m) :
    ∃ C, ∀ Y, score (current T D) (T.can i Y) ≤ score (current T D) (T.can i (V++Y++W)) + C := by
  have pos : 1 ≤ n := by omega
  have h3 := Selection.next_ih3 (Vw T D) pos le_rfl (fun _ hj => setData_rel_of_le T D hj)
    ((setData_rel_succ T D).trans sel)
  let S := current T D
  have sum (X Y : Wd m) : score S (T.can i (X++Y)) ≤ score S (T.can i X)+score S (T.can i Y)+20 := by
    have h := product_bound (Vw T D) le_rfl h3 (score S) (mono _) (cut (rt_rot _ h3))
      (fun f => Pack10.right (rt_rot _ h3) f) X Y
    change score S ((setData T D).can i _) ≤ score S ((setData T D).can i _) +
      score S ((setData T D).can i _) + 20 at h
    rw [setData_can_of_le T D le_rfl] at h
    exact h
  refine ⟨score S (T.can i (invRev V)) + score S (T.can i (invRev W)) + 42,fun Y => ?_⟩
  have a := sum (invRev V) (V++Y++W)
  have b := sum (invRev V++(V++Y++W)) (invRev W)
  have same : T.can i (invRev V++(V++Y++W)++invRev W) = T.can i Y := by
    apply (T.toTower.cls_eq_iff le_rfl).mp
    simp only [T.toTower.cls_append,T.toTower.cls_invRev]
    group
  rw [same] at b
  change score S _ ≤ score S _ + _
  omega

namespace Frame

variable (w : Frame T D b H U Z k d)
include w

theorem copies (j : ℕ) (p : Protected (current T D) b H U Z P budget)
    (can : P++prod (U++Z++H) j++(U++Z++F) ∈ T.Can i) :
    score (current T D)
        (T.can i (P++prod (invRev (prod b n)++(U++Z++H)) j++(U++Z++F))) ≤
      budget + j*toll (current T D) Z d +
        (score (current T D) H + score (current T D) (U++Z++F) + 22) := by
  induction j generalizing P budget with
  | zero =>
    simp only [prod,List.replicate_zero,List.flatten_nil,List.append_nil,Nat.zero_mul,Nat.add_zero] at can ⊢
    rw [T.ih6 i le_rfl _ can]
    obtain ⟨_,L,J,rfl,hj,_,sc⟩ := p
    have z := mono (current T D) hj.isInfix
    have a := cut w.rot L J
    have b := cut w.rot (L++J) (U++Z++F)
    omega
  | succ j ih =>
    let E := prod (U++Z++H) j ++ (U++Z++F)
    have c : P++U++(Z++H++E) ∈ T.Can i := by
      simpa only [E,prod,List.replicate_succ,List.flatten_cons,List.append_assoc] using can
    obtain ⟨P',h,cls,g⟩ := w.step p c
    have obtained := ih g (by simpa only [E,List.append_assoc] using h)
    have e : T.can i (P++prod (invRev (prod b n)++(U++Z++H)) (j+1)++(U++Z++F)) =
        T.can i (P'++prod (invRev (prod b n)++(U++Z++H)) j++(U++Z++F)) := by
      apply (T.toTower.cls_eq_iff le_rfl).mp
      simp only [prod,List.replicate_succ,List.flatten_cons,T.toTower.cls_append,←cls,mul_assoc]
    rw [e,Nat.succ_mul]
    omega

theorem repeated (h : Recurs T (H++U++Z)) :
    Slope T D (invRev (prod b n)++(U++Z++H)) (toll (current T D) Z d) := by
  obtain ⟨L,R,g⟩ := h
  let P := L++(H++U++Z)++H
  have h0 := w.start L
  let a := score (current T D) (L++(H++U++Z))
  let b0 := score (current T D) H + score (current T D) (U++Z++R) + 22
  obtain ⟨c,peel'⟩ := peel w.sel (by have := w.lower;omega) P (U++Z++R)
  refine ⟨a+b0+c,fun j => ?_⟩
  have old : P++prod (U++Z++H) j++(U++Z++R) ∈ T.Can i := by
    specialize g (j+2)
    let A := H++U++Z
    have e : prod A (j+2) = A++(H++prod (U++Z++H) j++(U++Z)) := by
      change (List.replicate (j+1+1) A).flatten = _
      rw [List.replicate_succ,List.flatten_cons,prod,←Sec72.pow_split]
      simp only [A,List.append_assoc]
    change L++prod A (j+2)++R ∈ T.Can i at g
    rw [e] at g
    simpa only [A,P,List.append_assoc] using g
  have bound := w.copies j h0 (F:=R) old
  change score _ (T.can i (P++_++_)) ≤ a+_+b0 at bound
  exact (peel' _).trans (by omega)

theorem translated :
    Conj (relN (Vw T D).Rel (i+1)) (H++U++Z) (invRev (prod b n)++(U++Z++H)) := by
  have e : Conj (relN (Vw T D).Rel (i+1)) (H++U++Z) (U++Z++H) := by
    have r := conj_rot (N:=relN (Vw T D).Rel (i+1)) (H++(U++Z)) H.length
    rw [List.rotate_append_length_eq,← List.append_assoc H] at r
    exact r
  refine conj_trans e ?_
  simpa only [List.nil_append] using turn_conj (Vw T D) w.member
    (show []++prod b n=prod b n from rfl) (U++Z++H)

end Frame
end Burnside253.Repeat
