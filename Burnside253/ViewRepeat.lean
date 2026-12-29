-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewWidth
import Burnside253.PairedEdges

/-! Obstruction to a periodic subinterval, including periodicity
observed only after changing the names of the bits. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

theorem TestChange.rename (diff : TestChange A B n i) (x : State) :
    TestChange (relabel A x) (relabel B x) n i := by
  obtain ⟨k,s,ne⟩ := diff
  refine ⟨k,swap (x i) s,?_⟩
  rw [mirror_request (relabel_mirror A x),mirror_request (relabel_mirror B x)]
  simp only [swap_swap,swap_none,id_eq]
  exact ne

/-- A request that already differs cannot find three complete
identical blocks before the end of the common part. -/
theorem TestChange.no_blocks (diff : TestChange A B n i)
    (v : Valid A n) (hr : 0 < r)
    (shared : ∀ j, j < 3*r → live A (i+j) ∧ live B (i+j) ∧
      atSite A (i+j) true = atSite B (i+j) true)
    (per : ∀ j, j < 2*r → atSite A (i+(j+r)) true = atSite A (i+j) true) : False := by
  let z := fun j => i+j
  let F := fun j => atSite A (z j) true
  have link : Linked F r := by
    intro j _
    change (entry A (next (z j) true)).p = (entry A (z (j+1))).p ∧
      (entry A (next (z (j+1)) false)).p = (entry A (z j)).p
    simp [z,next,← Nat.add_assoc]
  have good (j) (hj : j < 2*r) : (F j).t.Good n :=
    pay_good v.toGood (shared j (by omega)).1 true
  obtain ⟨l,hl⟩ := segment_at (A:=A) (d:=true) z F 0 (3*r)
    (fun _ _ _ => rfl) (fun j _ hj => ⟨(shared j (by omega)).1,rfl⟩)
  obtain ⟨m,hm⟩ := segment_at (A:=B) (d:=true) z F 0 (3*r)
    (fun _ _ _ => rfl) (fun j _ hj => ⟨(shared j (by omega)).2.1,(shared j (by omega)).2.2.symm⟩)
  obtain ⟨k,s,ne⟩ := diff
  apply ne
  change request n (walk A (z 0) true) k s = request n (walk B (z 0) true) k s
  rw [hl,hm]
  exact independent hr per link good l m k s

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem shared_relabel (x : State) (lo : 0 < i) (hi : i < u) :
    live (relabel A x) i ∧ live (relabel B x) i ∧
      atSite (relabel A x) i true = atSite (relabel B x) i true := by
  have va := ((relabel_mirror A x).places i).mpr (h.liveA lo hi.le)
  have vb := ((relabel_mirror B x).places i).mpr (h.liveB lo hi.le)
  refine ⟨va,vb,?_⟩
  have cost : (paySite (relabel A x) i true).F = (paySite (relabel B x) i true).F := by
    funext l s b
    rw [(relabel_mirror A x).pay_words va,(relabel_mirror B x).pay_words vb]
    rw [show swap false true = true from rfl,id_eq,h.paidAt hi]
  change Cell.mk (Site.mk (entry (relabel A x) i).p (entry (relabel A x) (i+1)).p
    (paySite (relabel A x) i true).F) (entry (relabel A x) (i-1)).p =
    Cell.mk (Site.mk (entry (relabel B x) i).p (entry (relabel B x) (i+1)).p
    (paySite (relabel B x) i true).F) (entry (relabel B x) (i-1)).p
  simp only [cost,(relabel_mirror A x).periods,(relabel_mirror B x).periods,id_eq,
    h.period (i:=i+1) (by omega),h.period (i:=i-1) (by omega),h.period hi.le]

theorem no_repeat (v : Valid A n) (fixed : ZeroTest B n)
    (lo : 0 < i) (ch : HeadChange A n i)
    (x : State) (start : i ≤ t) (hr : 0 < r) (stop : t+4*r < u)
    (same : (entry A (t+r)).p = (entry A t).p)
    (per : ∀ j, t < j → j+r < t+4*r →
      atSite (relabel A x) (j+r) true = atSite (relabel A x) j true) : False := by
  obtain ⟨a,ha,lt,drop⟩ := drop_between (p:=fun s => (entry A s).p)
    (show t < t+r by omega) same
  have seen := h.seen_all fixed lo ch (show i ≤ a by omega) (by omega)
  have test := (h.seen_next fixed (by omega) (by omega) seen).2.2 drop
  apply (test.rename x).no_blocks (v.relabel x) hr
  · intro j hj
    exact h.shared_relabel x (by omega) (by omega)
  · intro j hj
    rw [← Nat.add_assoc]
    exact per _ (by omega) (by omega)

end PrefixMatch
end Burnside253.Incoming
