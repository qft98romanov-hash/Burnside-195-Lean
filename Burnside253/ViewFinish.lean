-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewEnds
import Burnside253.ViewSeal
import Burnside253.Lower227Join

/-! IH12 for the computed normal form. The only tower used below
ends at the preceding rank k. -/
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

theorem prefix_solved (front : ∀ d, Forward ix d) [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (mem : P++Q ∈ Decided.fixedWords T) :
    PrefixCut T P (g.v (Incoming.solve A n)).w := by
  by_contra bad
  obtain ⟨i,first,a,F,G,ha,_,eq,miss,_⟩ :=
    (w.failure_iff ix ex (Incoming.solve A n) g).mp bad
  have last : On N N := ⟨first.1.1.trans_le first.1.2,le_rfl⟩
  have limit := w.end_bound ix h ex tg front lb mem first ha eq miss
  have old := (g.valid (Incoming.solve A n)).can
  have sub : ten a <:+: (g.v (Incoming.solve A n)).w := ⟨F,G,eq.symm⟩
  obtain ⟨b,hb,⟨j,part⟩,_⟩ := ha.hidden_root hn old sub
  obtain ⟨fresh,W,hw,occ⟩ := ha.phase_old hn old sub j
  obtain ⟨D,E,cut⟩ := rotation_infix a j 6
  obtain ⟨H,K,piece⟩ := part
  let R := (List.replicate 5 (a.rotate j)).flatten
  have dec : (g.v (Incoming.solve A n)).w =
      (F++(List.replicate 3 a).flatten++D++H)++ten b++(K++R++(E++G)) := by
    have six : (List.replicate 6 (a.rotate j)).flatten = H++ten b++K++R := by
      rw [piece]
      rfl
    rw [eq,ten,show 10=3+(6+1) by decide,flatten_replicate_add,← cut,six]
    simp only [ten,List.append_assoc]
  obtain ⟨Z,back,le⟩ := g.view_right last dec hb (by
    simp only [List.length_append,length_flatten_replicate]
    omega)
  have alloff := w.seal_five mem ix h ex tg last front fresh hw occ hb ⟨H,K,piece⟩
    (F:=Z++K) (G:=E++G) (d:=5) (by simp only [back,R,List.append_assoc])
    (by rw [List.length_append];omega) le_rfl
  have on := first.2.1
  rw [alloff] at on
  exact Bool.noConfusion on

end TailChart

open Action

theorem prefix_normal227 [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (odd : n%2 = 1)
    (sel : Selection.UpTo T k) (pos : 0 < k) (mem : P++Q ∈ Decided.fixedWords T)
    (gate : Mix T ∨ 210 ≤ n) :
    PrefixCut T P (Decided.rule227 lb T P) := by
  obtain ⟨W,U,V,t⟩ := TailChart.exists_cut (by omega) mem (List.prefix_append P Q)
  have c := t.output227 lb odd sel pos mem gate
  obtain ⟨N,p,O,A,g,ix,ex,h,tg,front⟩ := flex_front (by omega) (c.input (by omega))
  have e := (Computed.make g ix h tg).functional c ex
  rw [←e]
  exact t.prefix_solved ix h ex tg front (by omega) mem

end Burnside253.Paths.Hub
