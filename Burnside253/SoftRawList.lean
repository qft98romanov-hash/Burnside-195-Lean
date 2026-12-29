import Burnside253.SoftRawListGap
-- SPDX-License-Identifier: GPL-3.0-only

/-! The comparison with the next member of the fixed list.
A full arm needs only the last bit. For a clipped arm the
conclusion covers every earlier turn, even at a rising period. -/
namespace Burnside253.Incoming
open Descending Adaptive Paths
variable {A B : Chain} {n : ℤ} {i j : ℕ}

/-- A known zero at the right boundary suffices for descent through
the rest of the prefix, regardless of the next period. -/
theorem before_return (hj : live A j) (last : solve A n j = false)
    (test : ∀ t, 0 < t → t < j → step A n zero t = false)
    (lo : 0 < i) (hi : i ≤ j) : solve A n i = false := by
  refine descending (A:=A) (P:=fun t => t ≤ j → solve A n t = false) ?_ i
    ⟨lo,hi.trans hj.2⟩ hi
  intro t ht ih le
  rcases le.eq_or_lt with rfl|lt
  · exact last
  have agree (d : Bool) : allow A n (solve A n) t d = allow A n zero t d := by
    funext b
    unfold allow
    split
    · rfl
    next sound =>
      split
      next larger =>
        have on : live A (next t d) := of_not_not (fun miss => sound (.inl miss))
        have within : next t d ≤ j := by cases d <;> simp [next] <;> omega
        rw [ih _ on larger within]
        rfl
      · rfl
  rw [solve_eq,← test t ht.1 lt]
  unfold step
  rw [agree,agree]

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site flat)
open Square (Span Bar)
open Cube (patch)
variable {m n k i j N N' K : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {p p' : ℕ → ℕ}
    {O O' : Config m} {L U R a S V P X b : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
    {code : Wd m → ℕ}

theorem ReturnPair.clipped_flat_pi (pair : ReturnPair g f i L.length)
    (h : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (rt : Selection.Root T k b) (gate : P++ten b <+: L)
    (early : (O'.s i).stop ≤ P.length)
    {π : ℕ}
    (late : On N' (i+1) → π ≤ (O'.s (i+1)).start)
    (gap : ReturnGap (nextRoots T hn) O'.w π L.length K)
    (cost : K ≤ 35) (l s : Bool) :
    f.w (patch i l s false) i = f.w (patch i l s true) i := by
  by_cases on : On N' (i+1)
  swap
  · unfold Cube.w;rw [f.flatR on]
  rcases lt_trichotomy (O'.s (i+1)).start L.length with lt|hit|gt
  · obtain ⟨_,x,cx,per,run⟩ := f.pin_start.bar _ on
    have small := gap.short cost (ready_bar h f.rules.selected init) rfl cx run.toReads lt
    rw [max_eq_right (late on),per] at small
    have wide : 47*p' (i+1) ≤ (O'.s (i+1)).width := by
      have bound := (f.valid zero).low _ on
      simpa [f.start,active_zero,debt] using bound
    unfold Span.stop at small
    omega
  · exact pair.flat on hit l s
  obtain ⟨C,hc⟩ := gate
  obtain ⟨Z,hz⟩ := ready_gate h
  have eq : O'.w=P++ten b++C++ten a++(Z++R) := by
    rw [hc,init,←hz];simp only [List.append_assoc]
  exact f.barrier_flat pair.on' eq rt h.root early (fun _ =>
    hc.symm ▸ ready_after h f.rules.selected init long f.pin_start on gt) l s

theorem ReturnPair.clipped_flat (pair : ReturnPair g f i L.length)
    (h : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (rt : Selection.Root T k b) (gate : P++ten b <+: L)
    (early : (O'.s i).stop ≤ P.length)
    (late : On N' (i+1) → (P++ten b).length ≤ (O'.s (i+1)).start)
    (gap : ReturnGap (nextRoots T hn) O'.w (P++ten b).length L.length K)
    (cost : K ≤ 35) (l s : Bool) :
    f.w (patch i l s false) i = f.w (patch i l s true) i := by
  exact pair.clipped_flat_pi h init long rt gate early late gap cost l s

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) [fw : Directed ix] (iy : Index (nextRoots T hn) N' p' O') [fy : Directed iy]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j)
    (fixed : Incoming.ZeroTest B n)
    (pair : ReturnPair g f i L.length)
    (ready : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (flatA : ∀ l s, g.w (patch i l s false) i = g.w (patch i l s true) i)
include h hf ix iy fw fy tg tf fixed pair ready init long flatA

theorem return_clipped_pi
    (rt : Selection.Root T k b) (gate : P++ten b <+: L)
    (early : (O'.s i).stop ≤ P.length)
    {π : ℕ}
    (late : On N' (i+1) → π ≤ (O'.s (i+1)).start)
    (gap : ReturnGap (nextRoots T hn) O'.w π L.length K)
    (cost : K ≤ 35) (lo : 0 < j) (hi : j ≤ i) : Incoming.solve A n j = false := by
  obtain ⟨_,_,_,e,e',stop⟩ := pair.pre
  have pref := h.prefix_match hf ix iy e e' pair.on stop tg tf
  obtain ⟨col,tie,tags⟩ := g.return_tag_column f pair code
  have flatB := pair.clipped_flat_pi ready init long rt gate early late gap cost
  have table : (entry A i).F = (entry B i).F := by
    funext l s r
    rw [h.reading _ pref.lastA,hf.reading _ pref.lastB]
    cases r
    · rw [col]
    rw [←flatA,←flatB,col]
  have flatZ : flat (site A i true) := by
    intro l s
    change (entry A i).F l s false = (entry A i).F l s true
    rw [h.reading _ pref.lastA,h.reading _ pref.lastA,flatA]
  have last : Incoming.solve A n i = false := by
    refine h.last_from_columns hf pref fixed col tags flatZ ?_ ?_
    · intro l r _
      cases r
      · rfl
      rw [hf.reading _ pref.lastB,hf.reading _ pref.lastB,flatB]
    intro left right other
    rw [tg _ pref.lastA,tf _ pref.lastB,tie]
    rfl
  have paid : (Incoming.paySite A i true).F = (Incoming.paySite B i true).F := by
    have flatR : flat (site B i true) := by
      simpa only [flat,site,↓reduceIte,←table] using flatZ
    funext l s r
    have col0 := h.paid_col hf pref col tags l s
    cases r
    · exact col0
    exact ((Incoming.paid_of_flat flatZ) l s).symm.trans
      (col0.trans (Incoming.paid_of_flat flatR l s))
  refine Incoming.before_return pref.lastA last ?_ lo hi
  intro t pos lt
  exact (pref.flat_head table paid flatZ pos lt).same.trans (fixed t (pref.liveB pos lt.le))

theorem return_clipped
    (rt : Selection.Root T k b) (gate : P++ten b <+: L)
    (early : (O'.s i).stop ≤ P.length)
    (late : On N' (i+1) → (P++ten b).length ≤ (O'.s (i+1)).start)
    (gap : ReturnGap (nextRoots T hn) O'.w (P++ten b).length L.length K)
    (cost : K ≤ 35) (lo : 0 < j) (hi : j ≤ i) : Incoming.solve A n j = false := by
  exact h.return_clipped_pi hf ix iy tg tf fixed pair ready init long flatA rt gate early late gap cost lo hi

end Records
end Burnside253.Paths.Track
