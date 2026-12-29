-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GlueCommon
import Burnside253.MarkTail
import Burnside253.PrefixCut
import Burnside253.CubeCore
import Burnside253.GlueBarrier

/-! Old normalization of a prefix of a fixed word gives another
complete chart. Only the last mark can meet the replacement. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry Windows
open Burnside253.Step (withRoots)
open Track
open Descending (Chain live entry)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {P Q L U V X : Wd m} {hn : 1 ≤ n} {O O' : Config m} {p q : ℕ → ℕ}

structure TailChart (T : TowerFull m n 10 0 (k : ℕ∞)) (P L U V : Wd m) : Prop where
  source : P = L++U
  target : T.can k P = L++V
  triangle : CanTriAt n 10 T.Rel k k U [] V
  short_left : Fits (roots (withRoots T) n) 20 U
  short_right : Fits (roots (withRoots T) n) 20 V
  strip : Strip T (withRoots T) 64 (T.can k P)

namespace TailChart

theorem fixed_strip (lb : 146 ≤ n) (mem : X ∈ Decided.fixedWords T) :
    Strip T (withRoots T) 44 X := by
  have out {Z W} (c : Computed T Z W) : Strip T (withRoots T) 44 W := by
    obtain ⟨_,ix,h,_⟩ := c
    exact h.solve_strip ix lb
  exact out (show Computed T X X from mem)

theorem of_strip (lb : 146 ≤ n) (hx : Strip T (withRoots T) 44 X)
    (sub : P <+: X) : ∃ L U V, TailChart T P L U V := by
  let D := withRoots T
  obtain ⟨L,U,V,t,e,z⟩ := T.ih12 k le_rfl _ _ hx.1 sub
  have h3 := selected_ih3 T D (by omega) rfl
  have rel : ∀ j, j ≤ k → (setData T D).Rel j = T.Rel j :=
    fun _ hj => setData_rel_of_le T D hj
  have tri := (canTriAt_congr rel rel U [] V).mpr t
  obtain ⟨a,_,b⟩ := (setData T D).toTower.sideFree_zero k h3 _ _ _ tri
  have bound (Z : Wd m) (hz : (setData T D).toTower.Free k Z) :
      Fits (roots D n) 20 Z := by
    rw [← rt_eq T D]
    intro a ha u hin fr
    have := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp hz) u hin fr
    omega
  refine ⟨L,U,V,e,z,t,bound _ a,bound _ b,T.toTower.can_mem k le_rfl _,?_⟩
  rw [z]
  have left : L <+: X := (show L <+: P from ⟨U,e.symm⟩).trans sub
  exact ((hx.2.infix left.isInfix).append (bound _ b)).mono (by omega)

theorem exists_cut (lb : 146 ≤ n) (mem : X ∈ Decided.fixedWords T)
    (sub : P <+: X) : ∃ L U V, TailChart T P L U V :=
  of_strip lb (fixed_strip lb mem) sub

theorem band (t : TailChart T P L U V) (lb : 210 ≤ n) :
    Strip T (withRoots T) (n-144) (T.can k P) := widen t.strip (by omega)

theorem chart (t : TailChart T P L U V) (lb : 210 ≤ n) :
    ∃ A, ChartOf T (T.can k P) A := ChartOf.of_band (by omega) (t.band lb)

theorem source_prefix (t : TailChart T P L U V) : L <+: P := ⟨U,t.source.symm⟩

theorem old_free (t : TailChart T P L U V) : PrefixCut T P (T.can k P) :=
  ⟨L,V,t.target,t.source_prefix,free_next T _ t.triangle.2.2.1⟩

theorem short (t : TailChart T P L U V) (hn : 1 ≤ n) :
    Fits (nextRoots T hn).set 20 V := by
  rw [nextRoots_eq T (withRoots T) hn rfl]
  exact t.short_right

end TailChart


namespace TailChart
variable (t : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
   (iy : Index (nextRoots T hn) M q O')
include t ix

theorem reach (ex : O.w = T.can k P) (hi : On N i) :
    (O.s i).start+37*p i ≤ L.length ∧ (O.s i).stop ≤ L.length+10*p i := by
  obtain ⟨u,hu,si,pi⟩ := ix.label hi
  have gu := Marks.mem_iff.mp hu
  have en : (O.s i).stop = u.stop := by
    rw [si];exact Nat.add_sub_of_le gu.run.order
  rw [en,si,pi]
  change u.start+37*u.line.p ≤ L.length ∧ _
  have lo := gu.long
  have pos := u.line.pos
  have ru := gu.run
  rw [ex,t.target] at ru
  have := tail_bound (t.short hn) _ _ _ gu.current ru
  omega

theorem earlier {j : ℕ} (ex : O.w = T.can k P) (hi : On N i) (hj : On N j)
    (lt : i < j) : (O.s i).stop + 27*p j < L.length := by
  have top := (t.reach ix ex hj).2
  obtain ⟨u,hu,si,_⟩ := ix.label hi
  obtain ⟨v,hv,sj,pj⟩ := ix.label hj
  have gu := Marks.mem_iff.mp hu
  have gv := Marks.mem_iff.mp hv
  have st : u.start < v.start := by
    have h := (ix.strict hi hj lt).1
    rw [si,sj] at h;exact h
  have en : (O.s i).stop = u.stop := by
    rw [si];exact Nat.add_sub_of_le gu.run.order
  have en' : (O.s j).stop = v.stop := by
    rw [sj];exact Nat.add_sub_of_le gv.run.order
  have := (gu.spacing gv st).2
  omega

theorem before_last (ex : O.w = T.can k P) (hi : On N i) (lt : i < N) :
    (O.s i).stop < L.length := by
  have := t.earlier ix ex hi (j:=N) ⟨by omega,le_rfl⟩ lt
  omega

include iy

theorem shared [Forward ix L.length] [Forward iy L.length] (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N i)
    (before : (O.s i).stop < L.length) :
    On M i ∧ O.s i = O'.s i ∧ p i = q i :=
  ix.prefix_site iy (ex.trans t.target) (ey.trans (t.source ▸ List.append_assoc L U Q)) hi before

theorem all_but_last [Forward ix L.length] [Forward iy L.length] (ex : O.w = T.can k P) (ey : O'.w = P++Q)
    (hi : On N i) (lt : i < N) :
    On M i ∧ O.s i = O'.s i ∧ p i = q i :=
  t.shared ix iy ex ey hi (t.before_last ix ex hi lt)

theorem tables [Forward ix L.length] [Forward iy L.length] {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}
    {A B : Chain} (h : Records g A) (hf : Records f B)
    (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N i)
    (before : (O.s i).stop < L.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j) :
    Incoming.PrefixMatch A B i := by
  have src : O'.w = L++(U++Q) := by rw [ey,t.source,List.append_assoc]
  exact h.prefix_match hf ix iy (ex.trans t.target) src hi before tg tf

end TailChart

theorem prefix_band (lb : 210 ≤ n) (mem : X ∈ Decided.fixedWords T) (sub : P <+: X) :
    Strip T (withRoots T) (n-144) (T.can k P) := by
  obtain ⟨_,_,_,t⟩ := TailChart.exists_cut (by omega) mem sub
  exact t.band lb

theorem ChartOf.prefix_exists (lb : 210 ≤ n) (mem : X ∈ Decided.fixedWords T)
    (sub : P <+: X) : ∃ A, ChartOf T (T.can k P) A :=
  of_band (by omega) (prefix_band lb mem sub)

end Burnside253.Paths.Hub

