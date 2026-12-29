-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewReturn

/-! Comparison along a common list ending at N. Before its end all
images on the path survive. If the last image is also long, there
cannot be eight translates after the image of the first turn. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}


theorem Records.head (h : Records g A) (first : FirstTurn N (Incoming.solve A n) i) :
    Incoming.HeadChange A n i := by
  refine ⟨first.2.1,.inr ?_⟩
  by_cases b : live A (i-1)
  · exact first.2.2 _ (h.isOn.mp b) (by have := first.1.1;omega)
  exact Incoming.outside b _

theorem Cube.first_long (g : Cube T (withRoots T) hn N p O)
    (first : FirstTurn N x N) : 51*p N ≤ ((g.v x).s N).width := by
  have v := (g.valid x).turned N first.1 (mem_active.mpr ⟨first.1,first.2.1⟩)
  have no : N-1 ∉ active N x := by
    intro e
    obtain ⟨on,bit⟩ := mem_active.mp e
    rw [first.2.2 _ on (by have := first.1.1;omega)] at bit
    contradiction
  have nxt : N+1 ∉ active N x := by simp [On]
  simpa only [debt,ite_eq_right no,ite_eq_right nxt,Nat.add_zero] using v

theorem Records.seen_rich (h : Records g A) (v : Incoming.Valid B n)
    (fixed : Incoming.ZeroTest B n) (u : Incoming.PrefixMatch A B N)
    (lb : 195 ≤ n) (pos : 0 < j) (hi : j < N) (seen : Incoming.Seen A B n j) :
    Square.Rich (nextRoots T hn) (g.v (Incoming.solve A n)).w (p j) ((g.v (Incoming.solve A n)).s j) := by
  have on : On N j := ⟨pos,hi.le⟩
  let z := Incoming.solve A (n:ℤ)
  by_contra missing
  have low := h.untagged on (x:=z) (fun r => missing (rich_iff_mark.mpr r))
  have small : g.w z j < 48*p j :=
    lt_of_not_ge (fun w => missing (rich_iff_mark.mpr (Marked.of_long ((g.valid z).bar _ on) w)))
  have a : Sweep.len A z j ≤ 48*(entry A j).p := by
    rw [h.period _ (h.isOn.mpr on),h.length_at (h.isOn.mpr on)]
    exact_mod_cast small.le
  exact u.seen_bound h.force_valid v fixed (by exact_mod_cast lb) pos hi seen (z (j-1)) (z (j+1)) a
    (fun l r => h.paid_low h.force_valid (h.isOn.mpr on) lb (low l r))

namespace Contact
variable (c : Contact g f (Incoming.solve A n))
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (h : Records g A) (hf : Records f C)
    (v : Incoming.Valid B n) (fixed : Incoming.ZeroTest B n)
    (u : Incoming.PrefixMatch A B N) (first : FirstTurn N (Incoming.solve A n) i)
    (lb : 195 ≤ n)

include c iy h v fixed u first lb

theorem visible [Stable T] (lo : i ≤ j) (hi : j < N) :
    ∃ t, MatchSites N M (g.v (Incoming.solve A n)) Y j t := by
  have pos := first.1.1.trans_le lo
  have on : On N j := ⟨pos,hi.le⟩
  have seen := u.seen_all fixed first.1.1 (h.head first) lo hi
  by_contra! miss
  have rich := h.seen_rich v fixed u lb pos hi seen
  apply u.seen72 h.force_valid v fixed (by exact_mod_cast lb) pos hi seen
  intro l r
  rw [h.reading _ (h.isOn.mpr on),h.period _ (h.isOn.mpr on)]
  have short := g.dropped_row Stable.mix on f iy c.word
    (fun t ht e => miss t ⟨on,ht,e.symm⟩) (rich_iff_mark.mp rich)
    (Cube.patch j l (Incoming.solve A n j) r) (by simp [Cube.patch])
  exact_mod_cast short.le

theorem start_match [Stable T] : ∃ t, MatchSites N M (g.v (Incoming.solve A n)) Y i t := by
  rcases first.1.2.eq_or_lt with rfl|lt
  · exact c.hit_rich iy first.1 (g.carried_of_long first.1 (g.first_long first))
  exact c.visible iy h v fixed u first lb le_rfl lt

include hf

theorem eight_last [Stable T] (early : ((g.v (Incoming.solve A n)).s i).start ≤ (Y.s t).start)
    (liveT : On M t) (per : Incoming.Repeated C t (t+7*r) r) :
    ∀ a j, MatchSites N M (g.v (Incoming.solve A n)) Y a j → t+4*r ≤ j → a = N := by
  have hr := per.pos
  have small : Incoming.Repeated C t (t+4*r) r :=
    ⟨per.start,hr,fun _ l _ => per.per _ l (by omega),fun _ l _ => per.eq _ l (by omega)⟩
  obtain ⟨d,e⟩ := c.start_match iy h v fixed u first lb
  have le := (iy.le_start e.2.1 liveT).mpr (e.2.2.symm.le.trans early)
  have full := fun j => c.visible (j:=j) iy h v fixed u first lb
  have p := c.paired h hf
  intro a j f high
  rcases f.1.2.eq_or_lt with eq|lt
  · exact eq
  obtain ⟨k,l,_,s⟩ := u.block fixed (h.head first) first.1.1 p c.order full e f lt le (by omega)
  exact ((u.block_limit fixed (h.head first) first.1.1 p c.order full h.force_valid (c.paidBlock h hf)
    l s f lt small).not_ge high).elim

include ix

theorem eight_missing [Stable T]
    (core : ∀ j, t < j → j < t+7*r → Essential (nextRoots T hn) Y.w (q j) (Y.s j))
    (early : ((g.v (Incoming.solve A n)).s i).start ≤ (Y.s t).start)
    (liveT : On M t) (endOn : On M (t+7*r)) (per : Incoming.Repeated C t (t+7*r) r) :
    Incoming.solve A n N = true ∧
      ∀ j, ¬MatchSites N M (g.v (Incoming.solve A n)) Y N j := by
  have aux (all : Incoming.solve A n N = true →
      ∃ j, MatchSites N M (g.v (Incoming.solve A n)) Y N j) : False := by
    have every (a) (ha : On N a) (yes : Incoming.solve A n a = true) :
        ∃ j, MatchSites N M (g.v (Incoming.solve A n)) Y a j := by
      rcases ha.2.eq_or_lt with eq|lt
      · subst a; exact all yes
      have lower := le_of_not_gt fun e => by rw [first.2.2 a ha e] at yes;contradiction
      exact c.visible iy h v fixed u first lb lower lt
    obtain ⟨d,e⟩ := c.start_match iy h v fixed u first lb
    have le := (iy.le_start e.2.1 liveT).mpr (e.2.2.symm.le.trans early)
    exact u.no_eight fixed (h.head first) first.1.1 (c.paired h hf) c.order
      (fun j => c.visible (j:=j) iy h v fixed u first lb)
      h.force_valid v (by exact_mod_cast lb) (c.paidBlock h hf) e le (fun _ _ s => s.1.2)
      (c.returned ix iy hf lb liveT.1 endOn.2 core every) (hf.isOn.mpr endOn) per
  exact ⟨by by_contra bad; exact aux fun h => (bad h).elim,fun j e => aux fun _ => ⟨j,e⟩⟩

end Contact
end Burnside253.Paths.Track
