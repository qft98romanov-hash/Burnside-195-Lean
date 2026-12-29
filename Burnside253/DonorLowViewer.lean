-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeftChart
import Burnside253.FastJoint

/-! In a single phase previous and current marks have the same period.
Their overlap is strictly shorter than one period. Consequently a
visible length of 32 periods suffices for two intervening separators,
including the 11-period allowance on the unknown right-hand side. -/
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
theorem viewer_bar32 (hi : On N u)
    (left : (O.s u).start+30*p u ≤ L.length) :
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

include iy

/-- A missing last mark still leaves a maximal bar in the full word.
It reaches the boundary of the common prefix, and less than 11 periods
of it can meet the following mark. -/
theorem viewer_view32 [Forward ix L.length] [Forward iy L.length] (hi : On N u)
    (left : (O.s u).start+30*p u ≤ L.length) :
    (On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u) ∨
    ∃ I, Bar (nextRoots T hn) O'.w (p u) I ∧ I.start = (O.s u).start ∧
      L.length ≤ I.stop ∧ I.width < 52*p u ∧
      ∀ _ : On M u, I.stop < (O'.s u).start+11*p u := by
  by_cases ok : On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u
  · exact .inl ok
  obtain ⟨I,bar,start,room⟩ := ix.viewer_bar32 ex ey hi left
  have sep (hm : On M u) : I.stop < (O'.s u).start+11*p u := by
    have other := index_bar iy hm
    rcases lt_trichotomy I.start (O'.s u).start with lt|eq|gt
    · have h := (bar.contact other lt).1
      unfold Span.contact at h
      omega
    · exact (ok ⟨hm,start.symm.trans eq,(bar.inject other eq).2⟩).elim
    have h := (other.contact bar gt).2
    unfold Span.contact at h
    have shared := (iy.prefix_site ix ey ex hm (by omega)).2.1
    rw [shared, start] at gt
    exact (lt_irrefl _ gt).elim
  have short : I.width < 52*p u := by
    by_contra! long
    obtain ⟨label,hit,pu,su⟩ := bar.hit long
    obtain ⟨j,hj,sj,_⟩ := iy.locate hit (.inl (by
      rw [Anchors.Full,pu]
      change I = Square.span label at su
      rw [←su]
      exact Marked.of_long bar (by omega)))
    have st : I.start = (O'.s j).start := by rw [su];exact sj.symm
    have ge : u ≤ j := by
      by_contra! lt
      have h : On N j := ⟨hj.1,lt.le.trans hi.2⟩
      have early := ix.viewer_earlier hi h lt
      have copy := (ix.prefix_site iy ex ey h (by omega)).2.1
      have strict := (ix.strict h hi lt).1
      rw [copy] at strict
      omega
    have hm : On M u := ⟨hi.1,ge.trans hj.2⟩
    have h := sep hm
    have := (iy.le_start hm hj).mp ge
    unfold Span.stop at h
    omega
  refine .inr ⟨I,bar,start,?_,short,sep⟩
  by_contra! short
  obtain ⟨on,e,per⟩ := ix.prefix_site iy ex ey hi (by omega)
  exact ok ⟨on,congrArg Span.start e,per⟩

theorem viewer_cases32 [Forward ix L.length] [Forward iy L.length] (hi : On N u)
    (left : (O.s u).start+32*p u ≤ L.length) :
    (On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u) ∨
    (L.length < (O.s u).start+52*p u ∧
      ∀ _ : On M u, (O.s u).start+21*p u < (O'.s u).start) := by
  rcases ix.viewer_view32 iy ex ey hi (by omega) with ok|⟨I,_,st,vis,short,sep⟩
  · exact .inl ok
  unfold Span.stop at vis
  refine .inr ⟨by omega,fun hm => ?_⟩
  have gap := sep hm
  unfold Span.stop at gap
  omega


end Index

variable {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf

omit ix iy h hf ex ey tg tf in
private theorem two_tens {Z : Wd m} {I : Span}
    (bar : Bar (nextRoots T hn) Z d I) (lg : 47*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      Z = H++ten c++[]++ten e++R ∧ H.length = I.start+d ∧
      (H++ten c++[]++ten e).length = I.start+21*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=d) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=11*d) (e:=0) bar (by omega)
  have m : H++ten c <+: Z := ⟨U,s.symm⟩
  have n : K <+: Z := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega


theorem viewer_tables32 [Forward ix L.length] [Forward iy L.length] (hu : On N (u+1)) (pos : 0 < u)
    (equal : p (u+1-1) = p (u+1))
    (room : (O.s (u+1)).start+32*p (u+1) ≤ L.length) :
    Incoming.PrefixMatch A B (u+1) ∨ Trimmed A B u := by
  rcases ix.viewer_cases32 iy ex ey hu room with ⟨on,same,per⟩|⟨_,late⟩
  · exact .inl (h.viewer_full hf ix iy ex ey tg tf hu (by omega) on same per)
  have on : On N u := ⟨pos,(Nat.le_succ _).trans hu.2⟩
  have before : (O.s u).stop < (O.s (u+1)).start + p (u+1) := by
    obtain ⟨_,x,cx,px,rx⟩ := g.pin_start.bar _ on
    obtain ⟨_,y,cy,py,ry⟩ := g.pin_start.bar _ hu
    have lt := ix.strict on hu (Nat.lt_succ_self _)
    rw [Nat.add_sub_cancel] at equal
    have ov := (rx.ordered_overlap ry cx cy lt.1 lt.2).2.2.2 (by omega)
    omega
  have match' := h.prefix_match hf ix iy ex ey on (by omega) tg tf
  have mks (j : ℕ) (l : 0 < j) (s : j ≤ u) :=
    (ix.prefix_sites iy ex ey on (by omega) j ⟨l,s.trans on.2⟩ s).2
  obtain ⟨H,c,e,R,hc,he,s,lh,le⟩ := two_tens (g.pin_start.bar _ hu) (ix.width_lower hu)
  have pre : H++ten c++[]++ten e <+: L := List.prefix_of_prefix_length_le
    (show H++ten c++[]++ten e <+: O.w from ⟨R,s.symm⟩) ⟨U,ex.symm⟩ (by omega)
  have sub : L <+: O'.w := ⟨Q,ey.symm⟩
  obtain ⟨R',s'⟩ := pre.trans sub
  have on' := hf.isOn.mp match'.lastB
  obtain ⟨cols,ties,tags⟩ := g.barrier_tag_column f on on' s s'.symm hc he (by omega) mks listCode
  refine .inr ⟨match',?_,?_,?_,?_⟩
  · intro l b
    rw [h.reading _ match'.lastA,hf.reading _ match'.lastB,cols]
  · intro l b
    change (entry B u).F l b false = (entry B u).F l b true
    rw [hf.reading _ match'.lastB,hf.reading _ match'.lastB,
      f.barrier_flat on' s'.symm hc he (by rw [← (mks u pos le_rfl).1];omega)
        (fun z => by have := late z;omega)]
  · intro l r v
    rw [tg _ match'.lastA,tf _ match'.lastB,ties];rfl
  · exact h.paid_column_of_tags hf match' cols tags

end Records
end Burnside253.Paths.Track
