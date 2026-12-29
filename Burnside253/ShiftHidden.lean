-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ShiftLast

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Square (Span Bar)
variable {m n k N M i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain} {I : Span}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}

theorem rich_copy (ex : X.w = P++U) (ey : Y.w = P++W)
    (rich : Square.Rich F X.w d I) (lt : I.stop < P.length) :
    Square.Rich F Y.w d I := by
  have same : SamePrefix X.w Y.w P.length := by
    intro t ht
    rw [ex,ey,List.getElem?_append_left ht,List.getElem?_append_left ht]
  obtain ⟨x,c,eq,run,hit⟩ := rich
  exact ⟨x,c,eq,run.copy same lt (by rw [ey,List.length_append];omega),hit⟩

theorem Records.hidden_prefix (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    [Forward ix P.length] [Forward iy P.length]
    (ex : X.w = P++U) (ey : Y.w = P++W)
    (head : On N i) (rich : Square.Rich (nextRoots T hn) X.w d I)
    (left : (X.s i).start < I.start) (right : I.stop < P.length)
    (absent : ∀ j, On N j → (X.s j).start ≠ I.start)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j) :
    Incoming.step A n zero i = Incoming.step B n zero i := by
  obtain ⟨t,it,ot,front,back⟩ := Index.final_before X (u:=I.start-1) head (by omega)
  have bar := LetterBlock.bar rich
  have before : (X.s t).start < I.start := by omega
  have last := ((ix.bar ot).order bar before).trans right
  obtain ⟨ot',st,_⟩ := ix.prefix_site iy ex ey ot last
  have pref := h.prefix_match hf ix iy ex ey ot last tg tf
  have mks (j : ℕ) (l : 0 < j) (u : j ≤ t) :=
    (ix.prefix_sites iy ex ey ot last j ⟨l,u.trans ot.2⟩ u).2
  have after (on : On N (t+1)) : I.start < (X.s (t+1)).start := by
    have := back on
    have := absent _ on
    omega
  have hit := rich_copy ex ey rich right
  have bar' := LetterBlock.bar hit
  have next (on : On M (t+1)) : I.start < (Y.s (t+1)).start := by
    by_contra! bad
    have short : (Y.s (t+1)).stop < P.length := by
      rcases bad.eq_or_lt with eq|lt
      · rw [((iy.bar on).inject bar' eq).1]
        exact right
      exact ((iy.bar on).order bar' lt).trans right
    obtain ⟨on',eq,_⟩ := iy.prefix_site ix ey ex on short
    exact bad.not_gt (by rw [eq];exact after on')
  have size := rich.width
  obtain ⟨H,c,e,R,hc,he,s,lh,le⟩ := hidden_two_tens bar size
  have pre : H++ten c++[]++ten e <+: P := List.prefix_of_prefix_length_le
    (show H++ten c++[]++ten e <+: X.w from ⟨R,s.symm⟩) ⟨U,ex.symm⟩
    (by unfold Span.stop at right;omega)
  obtain ⟨R',s'⟩ := pre.trans (show P <+: Y.w from ⟨W,ey.symm⟩)
  have a := ((ix.bar ot).contact bar before).2
  have b (on : On N (t+1)) := (bar.contact (ix.bar on) (after on)).1
  have c' (on : On M (t+1)) := (bar'.contact (iy.bar on) (next on)).1
  obtain ⟨same,flat,tie⟩ := h.barrier_entry hf ot ot' s s'.symm hc he
    (by unfold Span.contact at a;omega)
    (fun on => by have aux := b on;unfold Span.contact Span.stop at aux;omega)
    (fun on => by have aux := c' on;unfold Span.contact Span.stop at aux;omega) mks tg tf
  exact pref.flat_step h.force_valid hf.force_valid (by rw [same]) (pref.paid_flat same flat)
    flat (fun l r v _ _ _ => tie l r v) head.1 it

#print axioms Records.hidden_prefix
end Burnside253.Paths.Track
