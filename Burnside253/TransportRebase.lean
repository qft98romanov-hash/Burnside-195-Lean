-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportReverse
import Burnside253.TrackSheet
import Burnside253.IncomingMirror
import Burnside253.Phase203

/-! # Rebase a marked cube without loss of sites

The second cube only needs to start at the specified vertex with the
same indexed marks. Neither equality of the two period tables nor any
compatibility of the choices made in constructing the cubes is assumed.
In particular no intermediate strip bound is required. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain live entry swap swap_swap)
variable {m n k i N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State}
    {F : Roots (Fin m × Bool)}

def renameBits (x y : State) : State := fun i => swap (x i) (y i)

private theorem change_bit (x y : State) (i : ℕ) (b : Bool) :
    renameBits x (Function.update y i b) =
      Function.update (renameBits x y) i (swap (x i) b) := by
  funext j
  by_cases h : j = i
  · subst j; simp [renameBits]
  simp [renameBits,h]

theorem Ordered.reindex (o : Ordered F N p' A) (eq : ∀ i, On N i → p i = p' i) :
    Ordered F N p A :=
  ⟨fun i hi => by rw [eq _ hi];exact o.bar _ hi,o.lt,o.off⟩

theorem Step.reindex (e : Step T D hn N p' i A B) (hi : On N i)
    (eq : ∀ i, On N i → p i = p' i) : Step T D hn N p i A B := by
  refine ⟨by rw [eq _ hi];exact e.side,?_,?_,?_⟩
  · intro j hj lt; rw [eq _ hj];exact e.left j hj lt
  · intro j hj gt; rw [eq _ hj];exact e.right j hj gt
  · intro j hj near;rw [eq _ hj,eq _ hi];exact e.near j hj near

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

include f in
theorem rebase_period (base : g.v x = Y) (hi : On N i) : p i = p' i := by
  have a := (g.valid x).bar _ hi
  rw [base,← f.start] at a
  exact (a.inject ((f.valid zero).bar i hi) rfl).2

/-- All letters and all intervals, also at states which lie outside
the range of words used to initialize a cube. -/
theorem rebase (base : g.v x = Y) (y : State) :
    f.v y = g.v (renameBits x y) := by
  by_cases h : ∃ i, i ∈ active N y
  · obtain ⟨j,mj⟩ := h
    obtain ⟨hj,bit⟩ := mem_active.mp mj
    have per := fun i hi => g.rebase_period f base (i:=i) hi
    have smaller := rebase base (Function.update y j false)
    rw [change_bit] at smaller
    have e := (f.pair hj y).reindex hj per
    rw [← bit,Function.update_eq_self,smaller] at e
    have other := g.pair hj (renameBits x y)
    have old := (f.valid y).toOrdered.reindex per
    cases z : x j
    · have hxy : renameBits x y j = true := by simp [renameBits,z,bit]
      rw [← hxy,Function.update_eq_self] at other
      rw [z] at e
      exact e.unique other g.rules.selected old (g.valid _).toOrdered
    · have hxy : renameBits x y j = false := by simp [renameBits,z,bit,swap]
      rw [← hxy,Function.update_eq_self] at other
      rw [z] at e
      exact (other.undo e g.rules.selected (g.valid _).toOrdered old).symm
  · have none : ∀ i, On N i → y i = false := by
      intro j hj
      cases e : y j
      · rfl
      exact (h ⟨j,mem_active.mpr ⟨hj,e⟩⟩).elim
    rw [f.agree (y:=zero) none,f.start,← base]
    apply g.agree
    intro j hj
    rw [renameBits,none j hj]
    cases x j <;> rfl
termination_by (active N y).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

end Cube



namespace Records
variable {g : Cube T D hn N p O} {f : Cube T D hn N p' Y} {R S : Chain}

/-- The actual second cube realizes the relabeled chain. This makes
the transported priority a concrete, admissible priority on this cube. -/
theorem relabel (h : Records g R) (f : Cube T D hn N p' Y)
    (base : g.v x = Y) : Records f (Incoming.relabel R x) := by
  have on {j : ℕ} (hj : live (Incoming.relabel R x) j) : live R j := by
    simpa only [Descending.live,Incoming.relabel_length] using hj
  refine ⟨(Incoming.relabel_length ..).trans h.length,?_,?_,?_,?_⟩
  · intro j hj
    rw [Incoming.relabel_entry hj]
    exact (h.period j (on hj)).trans (g.rebase_period f base (h.isOn.mp (on hj)))
  · intro j hj l c r
    rw [Incoming.relabel_entry hj]
    change (entry R j).F (swap (x (j-1)) l) (swap (x j) c) (swap (x (j+1)) r) = _
    have hi := h.isOn.mp (on hj)
    have pos := hi.1
    rw [h.reading _ (on hj),Cube.w,Cube.w,g.rebase f base]
    have e := g.reduce hi (renameBits x (Cube.patch j l c r))
    have left : Cube.patch j l c r (j-1) = l := by simp [Cube.patch,show j-1 ≠ j by omega]
    have middle : Cube.patch j l c r j = c := by simp [Cube.patch]
    have right : Cube.patch j l c r (j+1) = r := by simp [Cube.patch,show j+1 ≠ j-1 by omega]
    unfold renameBits at e
    rw [left,middle,right] at e
    exact congrArg Nat.cast e.symm
  case refine_4 => intro j hj; rw [Incoming.relabel_entry hj];exact h.boost _ (on hj)
  intro j hj l c r
  rw [Incoming.relabel_entry hj]
  change (entry R j).tag (swap (x (j-1)) l) (swap (x j) c) (swap (x (j+1)) r) = true ↔ _
  have hi := h.isOn.mp (on hj)
  have pos := hi.1
  rw [h.tags _ (on hj)]
  have e := g.mark_reduce hi (renameBits x (Cube.patch j l c r))
  have left : Cube.patch j l c r (j-1) = l := by simp [Cube.patch,show j-1 ≠ j by omega]
  have middle : Cube.patch j l c r j = c := by simp [Cube.patch]
  have right : Cube.patch j l c r (j+1) = r := by simp [Cube.patch,show j+1 ≠ j-1 by omega]
  unfold renameBits at e
  rw [left,middle,right] at e
  rw [← e,Cube.mark,Cube.mark,g.rebase f base,g.rebase_period f base hi]
  rfl

/-- If the second chain is built with a separately chosen priority,
only the local tied rectangles have to respect the bit relabeling. -/
theorem solve_rebase (h : Records g R) (h' : Records f S) (base : g.v x = Y)
    (good : Incoming.Valid R n) (tie : Descending.Tie R S id x false) :
    f.v (Incoming.solve S n) = g.v (Incoming.solve R n) := by
  have transport := h.relabel f base
  have live' (j) (hj : live S j) : live (Incoming.relabel R x) j :=
    transport.isOn.mpr (h'.isOn.mp hj)
  have bits (j) (hj : live S j) :
      Incoming.solve S n j = swap (x j) (Incoming.solve R n j) := by
    apply Incoming.xor_chain good (h'.length.trans h.length.symm) _ _ _ _ tie hj
    · intro i hi
      rw [h'.period _ hi,← transport.period _ (live' i hi),Incoming.relabel_entry (live' i hi)]
      rfl
    · intro i hi l z r
      rw [h'.reading _ hi,← transport.reading _ (live' i hi),Incoming.relabel_entry (live' i hi)]
      rfl
    · intro i hi;rw [h'.boost _ hi,h.boost _ (by simpa only [Descending.live,Incoming.relabel_length] using live' i hi)]
    · intro i hi l z r
      apply Bool.eq_iff_iff.mpr
      rw [h'.tags _ hi,← transport.tags _ (live' i hi),Incoming.relabel_entry (live' i hi)]
      rfl
  rw [g.rebase f base]
  apply g.agree
  intro j hj
  rw [renameBits,bits _ (h'.isOn.mpr hj),swap_swap]

/-- Using the pulled-back priorities gives the same chosen word and
all the same marks without a separate tie hypothesis. -/
theorem solve_relabel (h : Records g R) (f : Cube T D hn N p' Y) (base : g.v x = Y)
    (good : Incoming.Valid R n) :
    f.v (Incoming.solve (Incoming.relabel R x) n) = g.v (Incoming.solve R n) :=
  h.solve_rebase (h.relabel f base) base good (Incoming.relabel_tie R x)

end Records
end Burnside253.Paths.Track
