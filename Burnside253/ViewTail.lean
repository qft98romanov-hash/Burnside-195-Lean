-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewNeutral
import Burnside253.ViewLast

import Burnside253.PaidFront49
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

include w ix iy h hf ex ey tg tf

theorem all_tables [Forward ix L.length] [Forward iy L.length] (last : On N N) (present : On M N)
    (same : (O.s N).start = (O'.s N).start) (per : p N = q N) :
    Incoming.PrefixMatch A B N := by
  have shared (a : ℕ) (l : 0 < a) (u : a ≤ N) :
      On M a ∧ (O.s a).start = (O'.s a).start ∧ p a = q a := by
    rcases u.eq_or_lt with rfl|lt
    · exact ⟨present,same,per⟩
    obtain ⟨on,e,v⟩ := w.all_but_last ix iy ex ey ⟨l,u⟩ lt
    exact ⟨on,congrArg Span.start e,v⟩
  refine ⟨h.isOn.mpr last,hf.isOn.mpr present,?_,?_⟩
  · intro a l u
    obtain ⟨on,_,v⟩ := shared a l u
    rw [h.period _ (h.isOn.mpr ⟨l,u⟩),hf.period _ (hf.isOn.mpr on),v]
  intro a l u
  obtain ⟨on,_,v⟩ := shared a l u.le
  apply h.entry_of_data hf ⟨l,u.le⟩ on v _ tg tf
  apply g.prefix_vertices f ⟨l,u.le⟩
  intro j hj ja
  obtain ⟨on',eq,r⟩ := shared j hj (by omega)
  have top := (w.reach ix ex (show On N j from ⟨hj,by omega⟩)).1
  have end' : (O.s j).start+p j ≤ L.length := by omega
  have start : (O.s j).start ≤ L.length := by omega
  refine ⟨⟨hj,by omega⟩,on',?_,?_⟩
  · simp only [Config.phase,ex.trans w.target,ey,w.source,← eq,← r,List.take_drop,
      List.append_assoc,List.take_append_of_le_length end']
  · simp only [Config.pre,ex.trans w.target,ey,w.source,← eq,List.append_assoc,
      List.take_append_of_le_length start]

omit w ix iy h hf ex ey tg tf in
private theorem two_tens {Z : Wd m} {I : Span}
    (bar : Bar (nextRoots T hn) Z d I) {a : ℕ} (st : I.start ≤ a) (lg : a+20*d ≤ I.stop) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      Z = H++ten c++[]++ten e++R ∧ H.length = a ∧
      (H++ten c++[]++ten e).length = a+20*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=a-I.start) (e:=0) bar (by unfold Span.stop at lg;omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=a-I.start+10*d) (e:=0) bar (by unfold Span.stop at lg;omega)
  have m : H++ten c <+: Z := ⟨U,s.symm⟩
  have n : K <+: Z := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,by omega,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega

theorem delayed [Forward ix L.length] [Forward iy L.length] (lb : 195 ≤ n) (fixed : Incoming.ZeroTest B n) (last : On N N)
    (little : L.length < (O.s N).start+52*p N)
    (late' : ∃ a, (O.s N).start ≤ a ∧ a+20*p N ≤ L.length ∧ a+20*p N ≤ (O.s N).stop ∧
        (∀ j, On N j → j < N → (O.s j).stop < a) ∧
        ∀ _ : On M N, a+20*p N < (O'.s N).start) :
    Incoming.solve A n = zero := by
  have short := w.reach ix ex last
  have neutral : Incoming.Neutral A n N := by
    apply h.force_valid.short_end (by exact_mod_cast lb) (h.isOn.mpr last) h.length.symm
    have eq := h.length_at (h.isOn.mpr last) zero
    rw [g.start] at eq
    change Sweep.len A zero N < _
    rw [eq,h.period _ (h.isOn.mpr last)]
    unfold Span.stop at short
    exact_mod_cast (show (O.s N).width < 63*p N by omega)
  funext z
  by_cases yes : live A z
  swap
  · exact Incoming.outside yes _
  refine Descending.descending (A:=A) (P:=fun a => Incoming.solve A n a = zero a) ?_ z yes
  intro a ha ih
  have on := h.isOn.mp ha
  rcases on.2.eq_or_lt with rfl|low
  · exact neutral.1
  rw [Incoming.solve_eq,Incoming.step_congr _ ih]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.ne'
  have ha' := on.1
  have hu : On (u+1) u := ⟨by omega,by omega⟩
  have early := w.before_last ix ex hu (by omega)
  have match' := w.tables ix iy h hf ex ey hu early tg tf
  have mks (j : ℕ) (l : 0 < j) (s : j ≤ u) :=
    (w.all_but_last ix iy ex ey (show On (u+1) j from ⟨l,by omega⟩) (by omega)).2
  obtain ⟨a,st,ce,lg,pr,late⟩ := late'
  have ord := g.valid zero
  rw [g.start] at ord
  obtain ⟨H,c,e,R,hc,he,s,lh,le⟩ := two_tens (ord.bar _ last) st lg
  have mark := w.reach ix ex last
  have pre : H++ten c++[]++ten e <+: L := List.prefix_of_prefix_length_le
    (show H++ten c++[]++ten e <+: O.w from ⟨R,s.symm⟩)
    ⟨V,by rw [ex,w.target]⟩ (by omega)
  have sub : L <+: O'.w := ⟨U++Q,by rw [ey,w.source,List.append_assoc]⟩
  obtain ⟨R',s'⟩ := pre.trans sub
  have before := pr _ hu (by omega)
  have on' := hf.isOn.mp match'.lastB
  obtain ⟨cols,ties,tags⟩ := g.barrier_tag_column f hu on' s s'.symm hc he (by omega) mks listCode
  have col (l b) : (entry A u).F l b false = (entry B u).F l b false := by
    rw [h.reading _ match'.lastA,hf.reading _ match'.lastB,cols]
  have flatB : flat (site B u true) := by
    intro l b
    change (entry B u).F l b false = (entry B u).F l b true
    rw [hf.reading _ match'.lastB,hf.reading _ match'.lastB,
      f.barrier_flat on' s'.symm hc he (by rw [← (mks u hu.1 le_rfl).1];omega)
        (fun z => by change _ ≤ (O'.s u.succ).start;have := late z;omega)]
  have tie (l r v) : (entry A u).tie l r = (entry B u).tie l v := by
    rw [tg _ match'.lastA,tf _ match'.lastB,ties];rfl
  exact (match'.neutral_step col h.linear hf.linear (h.paid_column_of_tags hf match' cols tags)
    flatB neutral hf.force_valid tie
    ha' (by omega)).trans (fixed _ (match'.liveB ha' (by omega)))

theorem changed_tables (front : ∀ d, Forward ix d) [Forward ix L.length] [Forward iy L.length] (lb : 195 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) : Incoming.PrefixMatch A B N := by
  have last : On N N := ⟨first.1.1.trans_le first.1.2,le_rfl⟩
  rcases w.last_cases ix iy front ex ey last with ⟨on,same,per⟩|⟨little,late⟩
  · exact w.all_tables ix iy h hf ex ey tg tf last on same per
  have eq := w.delayed ix iy h hf ex ey tg tf lb fixed last little late
  have bit := first.2.1
  rw [eq] at bit
  contradiction

end TailChart
end Burnside253.Paths.Hub
