-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewShort
import Burnside253.ViewLeft

/-! The images after the first turn are confined to the left of a
missed tenth power. An exception at the final site costs one period. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace TailChart
variable (w : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
   (iy : Index (nextRoots T hn) M q O') (h : Records g A) (hf : Records f B)
   (ex : O.w = T.can k P) (ey : O'.w = P++Q)
   (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
   (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)

include w ix h ex tg

theorem end_bound (front : ∀ d, Forward ix d) [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (mem : P++Q ∈ Decided.fixedWords T)
    (first : FirstTurn N (Incoming.solve A n) i)
    (ha : NewFree T a) (eq : (g.v (Incoming.solve A n)).w = F++ten a++G)
    (miss : ¬ReachesLeft (g.v (Incoming.solve A n)).w L F) :
    ((g.v (Incoming.solve A n)).s N).stop < F.length+3*a.length := by
  obtain ⟨_,_,_,B,_,iy,ey,hf,tf,dest,fixed⟩ := front_fixed hn mem
  letI := front L.length
  letI := dest L.length
  have u := w.changed_tables ix iy h hf ex ey tg tf front lb fixed first
  have out := h.solve_strip ix (by omega)
  have fl := Flexible.of_strip (by omega : 144 ≤ n)
    (widen out (show 44 ≤ n-144 by omega))
  obtain ⟨_,_,_,C,l,il,ec,hl,tl,forward⟩ := flex_front (by omega) fl
  have ct : Contact g l (Incoming.solve A n) := ⟨ec.symm⟩
  let x := Incoming.solve A n
  have old := (g.valid x).can
  have sub : ten a <:+: (g.v x).w := ⟨F,G,eq.symm⟩
  have fi := first.1.1
  have li := first.1.2
  have last : On N N := ⟨by omega,le_rfl⟩
  have long (j : ℕ) (lo : i ≤ j) (hi : j < N) : Square.Rich (nextRoots T hn) (g.v x).w (p j) ((g.v x).s j) := by
    have on : On N j := ⟨by omega,hi.le⟩
    have seen := u.seen_all fixed fi (h.head first) lo hi
    exact h.seen_rich hf.force_valid fixed u lb on.1 hi seen
  have base : ((g.v x).s i).start ≤ F.length := by
    by_contra! late
    have len : Square.Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) := by
      rcases li.eq_or_lt with rfl|lt
      · exact rich_iff_mark.mpr (Marked.of_long ((g.valid x).bar _ first.1) (by have := g.first_long first; unfold x; omega))
      · exact long i le_rfl lt
    have fin := w.first_stop ix ex first g eq miss ha
    exact w.no_inner ix h ex tg front lb mem first ha eq miss ((g.valid x).bar _ first.1) len late
      (fin.trans_le (by omega))
  obtain ⟨b,H,K,R,hb,pair,near,far,_⟩ := ha.hidden_pair hn old sub F G
  have dec : (g.v x).w = H++ten b++K++ten b++R := eq.trans pair
  have seq (j : ℕ) (lo : i ≤ j) (hi : j ≤ N) :
      ((g.v x).s j).start ≤ F.length ∨ j=N ∧ ((g.v x).s j).start ≤ F.length+a.length := by
    induction j,lo using Nat.le_induction with
    | base => exact .inl base
    | succ j lo ih =>
      have hj : On N j := ⟨by omega,by omega⟩
      have hj' : On N (j+1) := ⟨by omega,hi⟩
      have prev := (ih hj.2).resolve_right (fun e => by omega)
      have bound := ((g.valid x).bar j hj).stop_in_power (z:=0) (h:=10)
        ha old sub eq (by simpa only [Nat.add_zero]) (by omega)
      have before : ((g.v x).s j).stop ≤ H.length := by omega
      by_cases early : ((g.v x).s (j+1)).start ≤ F.length
      · exact .inl early
      have cur := (g.valid x).bar _ hj'
      have fin : ((g.v x).s (j+1)).stop < F.length+10*a.length := by
        by_contra! wide
        have late : F.length+8*a.length < ((g.v x).s (j+1)).start := by
          by_contra! cut
          have := cur.stop_in_power (z:=8*a.length) (h:=10) ha old sub eq cut (by omega)
          omega
        have after : (H++ten b++K++ten b).length ≤ ((g.v x).s (j+1)).start := by omega
        have len : Square.Rich (nextRoots T hn) (g.v x).w (p (j+1)) ((g.v x).s (j+1)) := by
          rcases hi.eq_or_lt with e|lt
          · rw [e] at after ⊢
            exact g.view_shield ix last hj e (Q:=K++ten b++R) (by
              simp only [dec,List.append_assoc]) hb before (by
                rw [List.length_append,List.length_append] at after
                omega)
          exact long _ (by omega) lt
        obtain ⟨_,m₁⟩ := ct.visible il h hf.force_valid fixed u first lb lo (by omega)
        obtain ⟨_,m₂⟩ := ct.next_visible il forward h hj hj'
          (h.sound tg hf.force_valid fixed u first lo (by omega))
          (by change ((g.v x).s j).stop ≤ ((g.v x).s (j+1)).start; simp only [List.length_append] at after;omega) len
        exact ct.no_doors h hl m₁ m₂ (h.sound tg hf.force_valid fixed u first lo (by omega))
          dec hb hb before after
      have short : ¬Square.Rich (nextRoots T hn) (g.v x).w (p (j+1)) ((g.v x).s (j+1)) :=
        (fun len => w.no_inner ix h ex tg front lb mem first ha eq miss cur len
          (lt_of_not_ge early) fin)
      have end' := hi.eq_or_lt.resolve_right (fun lt => short (long _ (by omega) lt))
      refine .inr ⟨end',?_⟩
      rw [end'] at short fin ⊢
      exact g.short_end_le ix hj last end' eq ha.1.length_pos prev short fin
  have end' : ((g.v x).s N).start ≤ F.length+a.length := by
    rcases seq N li le_rfl with small|⟨_,small⟩ <;> omega
  have endw := ((g.valid x).bar _ last).stop_in_power (z:=a.length) (h:=10)
    ha old sub eq end' (by omega)
  change ((g.v x).s N).stop < _
  omega

end TailChart
end Burnside253.Paths.Hub

