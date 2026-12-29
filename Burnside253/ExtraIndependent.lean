-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraEdge
import Burnside253.ExtraDouble

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site silent next)

variable {m n k N M i j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {code : Wd m → ℕ}

theorem Contact.edge_right208 (c : Contact g f x) (mix : PairMix T) (ix : Index (nextRoots T hn) N p O)
    (hf : Records f B) (lb : 195 ≤ n) :
    Incoming.EdgePinned B n (fun j i => MatchSites N M (g.v x) Y i j) := by
  apply hf.force_valid.edge_pinned (by omega)
  · intro j on miss l r
    obtain ⟨short,all⟩ := c.short_both mix ix hf ⟨hf.isOn.mp on,miss⟩ l r
    exact ⟨short,fun u v => hf.paid_low hf.force_valid on lb (all u v)⟩
  · intro j on miss d inc
    exact c.short_row mix ix hf ⟨hf.isOn.mp on,miss⟩ inc
  · intro j on miss d l hl
    have hj : Missing N M (g.v x) Y j := ⟨hf.isOn.mp on,miss⟩
    have no : ¬f.mark (rowBits j d l false) j 87 := by
      apply c.limited_tag ix mix _ hj
      intro i hi
      unfold rowBits
      split
      · next eq => exact hl (show Missing N M (g.v x) Y (next j (!d)) from eq ▸ hi).2
      simp
    have tag := mt (hf.tag_at hj.1 _).mp no
    have pos := hj.1.1
    have low := hf.paid_low hf.force_valid on lb (Bool.eq_false_iff.mpr tag)
    cases d
    · rw [Incoming.pay_flip B j false,Incoming.pay_flip B j false]
      simpa [rowBits,next,show j ≠ j-1 by omega,show j+1 ≠ j-1 by omega,
        show j-1 ≠ j+1 by omega] using low
    · simpa [rowBits,next,show j ≠ j-1 by omega,show j+1 ≠ j-1 by omega,
        show j-1 ≠ j+1 by omega] using low

theorem Records.independent208 (h : Records g A) (mix : PairMix T) (hf : Records f B)
    (lb : 195 ≤ n) (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (word : (g.v x).w = Y.w)
    (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    (g.v (Incoming.solve A n)).w = (f.v (Incoming.solve B n)).w := by
  have c : Contact g f x := ⟨word⟩
  exact c.edge_independent h hf h.force_valid hf.force_valid (c.pin_left208 h h.force_valid iy mix (by omega))
    (c.edge_right208 mix ix hf lb) inj odd hs hk tg tf

#print axioms Records.independent208
end Burnside253.Paths.Track
