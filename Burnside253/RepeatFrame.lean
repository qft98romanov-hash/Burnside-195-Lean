-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.RepeatSubword
import Burnside253.Root
import Burnside253.Extend
import Burnside253.Extension
import Burnside253.ChooseRotate

namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}

/-!
A descent argument on repeated old periods.  We reserve H = b^10
before the part U = b^(k-10) that is always turned.  Once the old
periods longer than n-42 have been excluded, these turns all have
type 2. The two resulting ends cost 10 each and two cuts cost 10
each. Up to ten unused periods are allowed at the next turn.

All lifts of words, including the intermediates, are taken in the
old rank. Neither the next canonicalization nor IH 13 of the next rank
is used in the descent.
-/
variable {k d : ℕ}

abbrev Vw (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) :=
  (setData T D).toTower
abbrev current (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) :=
  Rt (Vw T D) (i+1)

abbrev prod (W : Wd m) (j : ℕ) := (List.replicate j W).flatten

/-- The prepared periodic window H U Z and its old root b. -/
structure Frame (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (b H U Z : Wd m) (k d : ℕ) : Prop where
  lower : 188 ≤ n
  sel : D.Rel = Selection.nextRel T i
  root : Selection.Root T i b
  sum : k+d=n
  spare : 42 ≤ d
  gap : d+50 < k
  front : H = prod b 10
  body : U = prod b (k-10)
  not_full : ¬ FracPower b (H++U++Z)
  live : FreeGroup.mk (H++U++Z) ^ n ∉ relN (Vw T D).Rel (i+1)
  bound : ∀ j, Bounded (Vw T D) (i+1) (n-42) (prod (H++U++Z) j)

theorem root_independent {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
    (one : 1 ≤ n) (sel : D.Rel = Selection.nextRel T i) :
    Independent (Vw T D) i := by
  intro a ha b hb sub
  have root {x : Wd m} (hx : x ∈ current T D) : Selection.Root T i x := by
    change prod x n ∈ (setData T D).Rel (i+1) at hx
    rwa [setData_rel_succ T D,sel,Selection.root_iff one] at hx
  exact (root hb).excludes (root ha) ⟨0,by rw [List.rotate_zero];exact sub⟩

namespace Frame

variable (w : Frame T D b H U Z k d)
include w

theorem rel : (Vw T D).Rel (i+1) = Selection.nextRel T i :=
  (setData_rel_succ T D).trans w.sel

theorem one : 1 ≤ n := by have := w.lower; omega

theorem ih3 : (Vw T D).IH3At (i+1) :=
  Selection.next_ih3 _ w.one le_rfl (fun _ hj => setData_rel_of_le T D hj) w.rel

theorem rot : ∀ a ∈ current T D, ∀ j, a.rotate j ∈ current T D :=
  rt_rot _ w.ih3

theorem member : b ∈ current T D := by
  change prod b n ∈ (Vw T D).Rel (i+1)
  rw [w.rel]
  exact ⟨b,w.root,rfl⟩

theorem whole : H++U = prod b k := by
  have := w.gap
  rw [w.front,w.body]
  unfold prod
  rw [← flatten_replicate_add, show 10+(k-10)=k by omega]

theorem h_size : H.length = 10*b.length := by
  rw [w.front,length_flatten_replicate]

theorem u_size : U.length + 10*b.length = k*b.length := by
  have := w.gap
  rw [w.body,length_flatten_replicate,← Nat.add_mul,show k-10+10=k by omega]

theorem u_long : 11*b.length ≤ U.length := by
  have := w.u_size
  have big := Nat.mul_le_mul_right b.length (show 22 ≤ k by have := w.gap; omega)
  omega

theorem h_start : b <+: H := by
  rw [w.front]
  simpa only [List.replicate_one,List.flatten_singleton] using S41.pow_prefix_pow b (by decide : 1≤10)

theorem u_start : b <+: U := by
  rw [w.body]
  have := w.gap
  simpa only [List.replicate_one,List.flatten_singleton] using S41.pow_prefix_pow b (by omega : 1≤k-10)

theorem no_lap {j : ℕ} (read : FracPower b X) (sub : X <:+: prod (H++U++Z) j) :
    X.length < (H++U++Z).length + b.length := by
  by_contra! bad
  obtain ⟨c,s,e⟩ := fw_power w.root.prim (ne_nil_of_pow_not_mem w.live) read sub bad
  apply w.live
  rw [e]
  exact pow_mem_of_root le_rfl (w.rot b w.member c)

/-- Since U starts in the fixed phase, any b-reading extending U to
the right can be prepended by the eleven periods of H. -/
theorem add_front (read : FracPower b (U++Y)) : FracPower b (H++U++Y) := by
  obtain ⟨j,t,pre⟩ := S44b.frac_prefix_rot w.root.prim.length_pos read
  have h := (w.u_start.trans (List.prefix_append _ _)).trans pre
  have eq : b = b.rotate j := by
    have g : b.rotate j <+: prod (b.rotate j) (t+1) := by
      simpa only [List.replicate_one,List.flatten_singleton] using
        S41.pow_prefix_pow (b.rotate j) (by omega : 1 ≤ t+1)
    exact (List.prefix_of_prefix_length_le (h.trans (S41.pow_prefix_pow _ (Nat.le_succ _))) g
      (by simp only [List.length_rotate,Nat.le_refl])).eq_of_length (by rw [List.length_rotate])
  rw [←eq] at pre
  obtain ⟨R,hr⟩ := pre
  exact ⟨10+t,[],R,by rw [List.nil_append,List.append_assoc _ U Y,
    List.append_assoc,hr,w.front,flatten_replicate_add]⟩

/-- A reading reaching into the next reserve would cover the
entire rotation. The separate wrap argument excludes that event. -/
theorem right_room (read : FracPower b (U++Y)) (pre : Y <+: Z++H++F) :
    Y.length < Z.length := by
  by_contra! bad
  have f : Z <+: Y := List.prefix_of_prefix_length_le
    ((List.prefix_append Z H).trans (List.prefix_append _ _)) pre bad
  obtain ⟨Q,hq⟩ := f
  exact w.not_full (Sec72.fracPower_infix (w.add_front read)
    (show H++U++Z <+: H++U++Y from ⟨Q,by simp only [List.append_assoc, ← hq]⟩).isInfix)

end Frame
end Burnside253.Repeat
