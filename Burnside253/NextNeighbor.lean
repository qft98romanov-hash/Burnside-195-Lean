-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeftChart
import Burnside253.SharpEdit
import Burnside253.CornerBars

/-! Comparing a short source with a fixed prefix. When the following period
is large relative to the source, two doors fit inside the visible bar and
erase any shorter following mark on the fixed side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M u j i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' : Config m} {p q : ℕ → ℕ}

namespace Index
private theorem index_bar {F : Roots (Fin m × Bool)} {i : ℕ}
    (ix : Index F N p O) (hi : On N i) :
    Bar F O.w (p i) (O.s i) := by
  obtain ⟨u,h,s,d⟩ := ix.label hi
  rw [s,d]
  exact Square.marked_bar h


variable (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
include ix

include ex ey
/-- Copy the visible part of the last mark with its left blocker,
then extend on exactly the same line in the second word. -/
theorem viewer_bar27 (hi : On N u)
    (left : (O.s u).start+27*p u ≤ L.length) :
    ∃ I, Bar (nextRoots T hn) O'.w (p u) I ∧ I.start = (O.s u).start ∧
      min L.length (O.s u).stop ≤ I.stop := by
  have width := ix.width_lower hi
  have same : SamePrefix O.w O'.w L.length := by
    intro i h
    rw [ex,ey,
      List.getElem?_append_left h,List.getElem?_append_left h]
  have len : L.length ≤ O'.w.length := by
    rw [ey,List.length_append]
    omega
  obtain ⟨_,x,hx,per,run⟩ := index_bar ix hi
  have vis := (run.restrict (a:=(O.s u).start) (b:=min L.length (O.s u).stop)
    le_rfl (by unfold Span.stop;omega) (min_le_right ..)).copy same (min_le_left ..) len
  obtain ⟨e,le,rr⟩ := extend_right vis (by
    intro i hi
    rw [←same i (by omega)]
    exact run.left i hi)
  have stop : (⟨(O.s u).start,e-(O.s u).start⟩ : Span).stop = e :=
    Nat.add_sub_of_le rr.order
  refine ⟨⟨(O.s u).start,e-(O.s u).start⟩,Bar.of_long ?_ hx per ?_,rfl,by rw [stop];exact le⟩
  · change 11*p u ≤ e-(O.s u).start
    unfold Span.stop at le
    omega
  rw [stop]
  exact rr


end Index
variable {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace Records
private theorem short_doors {X : Wd m} {I : Square.Span}
    (bar : Square.Bar (nextRoots T hn) X d I) (lg : 25*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      X = H++ten c++[]++ten e++R ∧ H.length = I.start+5*d ∧
      (H++ten c++[]++ten e).length = I.start+25*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=5*d) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=15*d) (e:=0) bar (by omega)
  have a : H++ten c <+: X := ⟨U,s.symm⟩
  have b : K <+: X := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp a,List.prefix_iff_eq_take.mp b]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega

theorem zero_column (g : Cube T (withRoots T) hn N p O) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    [Forward ix L.length] [Forward iy L.length]
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (hi : On N i) (hi' : On M i) (hu : On N (i+1))
    (big : p i < p (i+1)) (room : (O.s (i+1)).start + 27*p (i+1) ≤ L.length) :
    (entry B i).p < (entry B (i+1)).p ∨
      ∀ l b, (entry B i).F l b false = (entry B i).F l b true := by
  have z := hf.isOn.mpr hi'
  by_cases hv : On M (i+1)
  swap
  · right
    intro l b
    rw [hf.reading i z, hf.reading i z, Cube.w,Cube.w,f.flatR hv]
  have after := hf.isOn.mpr hv
  by_cases lg : q i < q (i+1)
  · left
    rwa [hf.period _ z,hf.period _ after]
  right
  have early := ix.viewer_earlier hu hi (by omega)
  obtain ⟨_,same,pq⟩ := ix.prefix_site iy ex ey hi (by omega)
  obtain ⟨I,bar,start,vis⟩ := ix.viewer_bar27 ex ey hu room
  have len : 27*p (i+1) ≤ I.width := by
    have := ix.width_lower hu
    unfold Span.stop at vis
    omega
  have sum {X : Wd m} {a b} {I J : Span}
      (x : Bar (nextRoots T hn) X a I) (y : Bar (nextRoots T hn) X b J)
      (lt : I.start < J.start) : I.stop < J.start + a + b := by
    have ord := x.order y lt
    obtain ⟨_,l,cl,rfl,rl⟩ := x
    obtain ⟨_,r,cr,rfl,rr⟩ := y
    exact (rl.ordered_overlap rr cl cr lt ord).2.2.1
  have sep : I.stop < (O'.s (i+1)).start+p (i+1)+q (i+1) := by
    have other := f.pin_start.bar _ hv
    rcases lt_trichotomy I.start (O'.s (i+1)).start with lt|eq|gt
    · exact sum bar other lt
    · have := (bar.inject other eq).2
      omega
    have v := (other.contact bar gt).2
    unfold Span.contact at v
    have shared := (iy.prefix_site ix ey ex hv (by omega)).2.1
    rw [shared,start] at gt
    exact (lt_irrefl _ gt).elim
  have le := sum (g.pin_start.bar _ hi) (g.pin_start.bar _ hu) (ix.strict hi hu (by omega)).1
  obtain ⟨H,c,e,R,hc,he,s,lh,le'⟩ := short_doors bar (by omega)
  intro l b
  rw [hf.reading i z,hf.reading i z,
    f.barrier_flat hi' s hc he (by rw [←same];omega)
      (fun _ => by unfold Span.stop at sep;omega)]

theorem neighbor_cost (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    [Forward ix L.length] [Forward iy L.length]
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (hi : On N i) (hi' : On M i) (hj : On N j) (lt : i < j)
    (room : (O.s j).start + 27*p j ≤ L.length) :
    (entry B i).p < (entry B (i+1)).p ∨
      (∀ l b, (entry B i).F l b false = (entry B i).F l b true) ∨
      p (i+1) ≤ p i := by
  have a := h.isOn.mpr hi
  have u : On N (i+1) := ⟨by omega,lt.trans_le hj.2⟩
  by_cases big : p i < p (i+1)
  · have reach : (O.s (i+1)).start + 27*p (i+1) ≤ L.length := by
      rcases (show i+1 ≤ j by omega).eq_or_lt with eq|lt'
      · exact eq ▸ room
      have early := ix.viewer_earlier hj u lt'
      have := ix.width_lower u
      unfold Span.stop at early
      omega
    exact (zero_column g hf ix iy ex ey hi hi' u big reach).imp_right Or.inl
  exact .inr (.inr (le_of_not_gt big))

end Records
end Burnside253.Paths.Track
