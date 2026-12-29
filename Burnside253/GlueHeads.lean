-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubZero
import Burnside253.IncomingShort

/-! One-sided tests for a common prefix of complete charts. Interior
starts at the head itself require the clock only at zero. Earlier
starts can enter the periodic interval at arbitrary clock values.
The very last site is used only for its period. -/
namespace Burnside253.Incoming
open Descending
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i j t r u : ℕ}

structure PrefixMatch (A B : Chain) (u : ℕ) : Prop where
  lastA : live A u
  lastB : live B u
  per : ∀ j, 0 < j → j ≤ u → (entry A j).p = (entry B j).p
  eq : ∀ j, 0 < j → j < u → entry A j = entry B j

structure Repeated (A : Chain) (t u r : ℕ) : Prop where
  start : 0 < t
  pos : 0 < r
  per : ∀ j, t ≤ j → j+r ≤ u → (entry A (j+r)).p = (entry A j).p
  eq : ∀ j, t < j → j+r < u → entry A (j+r) = entry A j

private theorem pd (i : ℕ) (d : Bool) : next i d ≤ i+1 ∧ i ≤ next i d + 1 := by
  cases d <;> simp [next] <;> omega

theorem payment_same (eq : entry A i = entry B j)
    (nb : ∀ d, (entry A (next i d)).p = (entry B (next j d)).p) (d : Bool) :
    paySite A i d = paySite B j d := by
  have sites (v : Bool) : site A i v = site B j v := by
    simp only [site,eq,nb]
  have iff : eligible A i ↔ eligible B j := by
    simp only [eligible,proposed,sites,orientedTag,eq]
  by_cases ok : eligible A i
  · unfold paySite
    simp only [ite_eq_left ok,ite_eq_left (iff.mp ok),proposed,sites,orientedTag,eq,nb]
  rw [pay_plain ok,pay_plain (mt iff.mpr ok),sites]

theorem Repeated.cell (b : Repeated A t u r) (lo : t < i) (hi : i+r < u) :
    atSite A (i+r) true = atSite A i true := by
  have nb (v : Bool) : (entry A (next (i+r) v)).p = (entry A (next i v)).p := by
    have := pd i v
    rw [show next (i+r) v = next i v+r by cases v <;> simp [next] <;> omega]
    exact b.per _ (by omega) (by omega)
  unfold atSite
  rw [payment_same (b.eq i lo hi) nb,nb]

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem liveA (lo : 0 < i) (hi : i ≤ u) : live A i := ⟨lo,hi.trans h.lastA.2⟩
theorem liveB (lo : 0 < i) (hi : i ≤ u) : live B i := ⟨lo,hi.trans h.lastB.2⟩

theorem read (hi : i < u) : entry A i = entry B i := by
  by_cases lo : 0 < i
  · exact h.eq _ lo hi
  simp [entry,live,lo]

theorem period (hi : i ≤ u) : (entry A i).p = (entry B i).p := by
  rcases hi.eq_or_lt with e|e
  · exact h.per _ (e.symm ▸ h.lastA.1) hi
  · rw [h.read e]

theorem cell (hi : i < u) (d : Bool) : atSite A i d = atSite B i d := by
  have := pd i d
  have := pd i (!d)
  have nb (v : Bool) : (entry A (next i v)).p = (entry B (next i v)).p :=
    h.period (by have := pd i v;omega)
  unfold atSite
  rw [payment_same (h.read hi) nb,nb]

theorem left (hi : i < u) : walk A i false = walk B i false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk_eq (h.liveA (by omega : 0 < i+1) hi.le),walk_eq (h.liveB (by omega) hi.le),
        h.cell hi,show next (i+1) false = i by simp [next],ih (by omega)]

theorem quiet (hi : i+1 < u) (d : Bool) : silent A i d ↔ silent B i d := by
  have le := pd i d
  have a := h.lastA.2
  have b := h.lastB.2
  have l : live A (next i d) ↔ live B (next i d) := by unfold live;omega
  unfold silent flat site
  rw [l,h.read (i:=i) (by omega),h.read (i:=next i d) (by omega)]


theorem head (lo : 0 < i) (hi : i+1 < u)
    (q : ∀ s, request n (walk A (i+1) true) 0 s = request n (walk B (i+1) true) 0 s) :
    EqualHead A B n i i := by
  have same := h.eq _ lo (by omega)
  have sets : ∀ d, allow A n zero i d = allow B n zero i d := by
    intro d
    funext s
    have test : request n (walk A (next i d) d) 0 s = request n (walk B (next i d) d) 0 s := by
      cases d
      · have := pd i false
        rw [h.left (i:=next i false) (by omega)]
      · exact q s
    have := pd i d
    simp only [allow_zero,h.quiet hi,same,h.read (i:=next i d) (by omega),test]
  exact ⟨h.liveA lo (by omega),h.liveB lo (by omega),sets,by rw [same],congrArg (fun c => c.t.F) (h.cell (i:=i) (by omega) true),by rw [same,sets,sets]⟩

theorem interior (v : Valid A n) (b : Repeated A t u r) (space : t+2*r < u) :
    EqualHead A B n t t := by
  have := b.pos
  apply h.head b.start (by omega)
  intro s
  apply v.request_two (d:=true) (e:=true) b.pos (fun j => t+j) (fun j => t+j)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro j lo hi
    exact ⟨h.liveA (by omega) (by omega),h.liveB (by omega) (by omega),h.cell (by omega) _⟩
  · intro j lo hi
    rw [← Nat.add_assoc]
    exact b.cell (by omega) (by omega)


theorem shield (v : Valid A n) (b : Repeated A t u r) (space : t+3*r < u)
    (idx : ℕ) (s : Bool) :
    request n (walk A (t+1) true) idx s = request n (walk B (t+1) true) idx s := by
  let z := fun i => t+1+i
  let F := fun i => atSite A (z i) true
  have hr := b.pos
  have per : ∀ j, j < 2*r → F (j+r) = F j := by
    intro j hj
    simp only [F,z,← Nat.add_assoc]
    exact b.cell (by omega) (by omega)
  have linked : Linked F r := by
    intro j _
    change (entry A (next (z j) true)).p = (entry A (z (j+1))).p ∧
      (entry A (next (z (j+1)) false)).p = (entry A (z j)).p
    simp [z,next,← Nat.add_assoc]
  have good : ∀ j, j < 2*r → (F j).t.Good n := by
    intro j hj
    exact pay_good v.toGood (i:=t+1+j) (h.liveA (by omega) (by omega)) true
  obtain ⟨l,hl⟩ := segment_at (A:=A) (d:=true) z F 0 (3*r) (fun _ _ _ => rfl) (by
    intro j _ hj
    exact ⟨h.liveA (by unfold z;omega) (by unfold z;omega),rfl⟩)
  obtain ⟨m,hm⟩ := segment_at (A:=B) (d:=true) z F 0 (3*r) (fun _ _ _ => rfl) (by
    intro j _ hj
    exact ⟨h.liveB (by unfold z;omega) (by unfold z;omega),
      (h.cell (i:=z j) (by unfold z;omega) _).symm⟩)
  change request n (walk A (z 0) true) idx s = request n (walk B (z 0) true) idx s
  rw [hl,hm]
  exact independent hr per linked good l m idx s


theorem back (hi : i ≤ t) (space : t+1 < u)
    (q : ∀ j s, request n (walk A (t+1) true) j s = request n (walk B (t+1) true) j s)
    (idx : ℕ) (s : Bool) :
    request n (walk A (i+1) true) idx s = request n (walk B (i+1) true) idx s := by
  induction hi using Nat.decreasingInduction generalizing idx s with
  | self => exact q idx s
  | of_succ i hi ih =>
    rw [walk_eq (h.liveA (by omega : 0 < i+1) (by omega)),walk_eq (h.liveB (by omega) (by omega)),
      h.cell (by omega),request,request,show next (i+1) true = i+1+1 from rfl,ih]

theorem before (v : Valid A n) (b : Repeated A t u r) (space : t+3*r < u)
    (lo : 0 < i) (hi : i ≤ t) : EqualHead A B n i i := by
  have hr := b.pos
  exact h.head lo (by omega) (h.back hi (by omega) (h.shield v b space) 0)

end PrefixMatch
end Burnside253.Incoming

