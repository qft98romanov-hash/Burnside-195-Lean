-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GlueBarrier

/-! Two disjoint tenth powers close both directions of a gap.
The argument also covers cubes with no index for the other marks. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open FreeGroup (invRev)
open Descending (State Chain flat site silent entry)
open Cube (patch)
open Square (Span Bar)
variable {m n k M t j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {q : ℕ → ℕ} {P Q U b c : Wd m}
    {Y Z : Config m} {B : Chain}

theorem Step.keeps_width (ed : Step T D hn M q t Y Z)
    (sel : D.Rel = Selection.nextRel T k)
    (o : Ordered (nextRoots T hn) M q Y) (y : Ordered (nextRoots T hn) M q Z)
    (e : Y.w = P++ten b++Q) (hb : Selection.Root T k b)
    (before : (Y.s t).stop ≤ P.length)
    (hj : On M j) (lt : t < j)
    (after : (P++ten b).length ≤ (Y.s j).start) :
    (Y.s j).width = (Z.s j).width := by
  have eq : invRev Y.w = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have old := o.bar _ hj
  have other := (ed.side.mirror sel).keep_before sel eq (hb.inverse le_rfl) (by
      simp only [Span.reflect,e,List.length_append,FreeGroup.invRev_length,ten,
        length_flatten_replicate];omega)
    (old.mirror sel) (by
      rw [Span.end_refl old.bound,e,List.length_append,FreeGroup.invRev_length]
      omega)
  have same := (other.inject ((y.bar _ hj).mirror sel) (ed.right _ hj lt).same).1
  simpa only [Span.width_reflect] using congrArg Span.width same

theorem Cube.barrier_left (f : Cube T D hn M q Y) (ht : On M t) (hj : On M (t+1))
    (e : Y.w = P++ten b++Q++ten c++U)
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (Y.s t).stop ≤ P.length)
    (after : (P++ten b++Q++ten c).length ≤ (Y.s (t+1)).start) (s r : Bool) :
    f.w (patch (t+1) false s r) (t+1) = f.w (patch (t+1) true s r) (t+1) := by
  have init : Valid T hn M q ∅ Y := by
    have u := f.valid zero
    rwa [f.start,active_zero] at u
  have cut :
      ∃ W, (f.v (patch (t+1) false s false)).w = P++ten b++W ∧
        ((f.v (patch (t+1) false s false)).s t).stop ≤ P.length ∧
        (P++ten b).length ≤ ((f.v (patch (t+1) false s false)).s (t+1)).start := by
    cases s
    · rw [base_patch,f.start]
      exact ⟨Q++ten c++U,by simp only [e,List.append_assoc],before,by
        simp only [List.length_append] at after ⊢;omega⟩
    have turn := f.next (x:=zero) hj rfl
    have patch_eq : patch (t+1) false true false = Function.update zero (t+1) true := by
      funext i
      by_cases h : i=t+1
      · simp [patch,h]
      · simp [patch,h,zero]
    rw [f.start,← patch_eq] at turn
    have large := init.low _ hj
    simp [debt] at large
    obtain ⟨W,out,lo⟩ := turn.side.prefix_barrier f.rules.selected (by omega) e hc after
    have same := turn.keeps_prefix f.rules.selected init.toOrdered (f.valid _).toOrdered
      e hc after ht (by omega) (by simp only [List.length_append];omega)
    exact ⟨Q++W,by rw [out,List.append_assoc (P++ten b)],by rwa [← same],
      by rw [List.length_append] at lo;omega⟩
  obtain ⟨W,eq,pre,post⟩ := cut
  have step := f.next (x:=patch (t+1) false s false) ht (by simp [patch])
  have up := Cube.updL hj false s false true
  rw [Nat.add_sub_cancel] at up
  rw [up] at step
  have base : f.w (patch (t+1) false s false) (t+1) = f.w (patch (t+1) true s false) (t+1) :=
    step.keeps_width f.rules.selected (f.valid _).toOrdered (f.valid _).toOrdered
      eq hb pre hj (by omega) post
  have add := f.additive hj s
  cases r <;> omega

theorem Records.silent_pair {f : Cube T D hn M q Y}
    (h : Records f B) (ht : On M t) (hj : On M (t+1))
    (e : Y.w = P++ten b++Q++ten c++U)
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (Y.s t).stop ≤ P.length)
    (after : (P++ten b++Q++ten c).length ≤ (Y.s (t+1)).start) :
    silent B t true ∧ silent B (t+1) false := by
  have left : flat (site B t true) := by
    intro l s
    change (entry B t).F l s false = (entry B t).F l s true
    rw [h.reading _ (h.isOn.mpr ht),h.reading _ (h.isOn.mpr ht),
      f.barrier_flat ht e hb hc before (fun _ => after)]
  have right : flat (site B (t+1) false) := by
    intro r s
    change (entry B (t+1)).F false s r = (entry B (t+1)).F true s r
    rw [h.reading _ (h.isOn.mpr hj),h.reading _ (h.isOn.mpr hj),
      f.barrier_left ht hj e hb hc before after]
  exact ⟨.inr ⟨left,right⟩,.inr ⟨right,left⟩⟩

end Burnside253.Paths.Track

