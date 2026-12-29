-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextShiftCount

/-! The retained phases form an interval with a common index shift. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

namespace Atlas
variable {ix : Index F N p X} (atlas : Atlas ix l v)
include atlas

theorem positions (found : ∃ i, Site F p X N l v i) :
    ∃ t u r, StrictShift X p N l v t u r ∧
      ∀ i, t < i → i < u → Essential F X.w (p i) (X.s i) := by
  obtain ⟨t,u,st,su,sites,core⟩ := atlas.interval found
  have pos := atlas.loop.pos
  have first := st.2.1
  have last := su.2.1
  have lo : (X.s t).start ≤ l+v := by
    by_contra! gt
    obtain ⟨i,si,e,_,_⟩ := atlas.prev st gt
    have := (ix.le_start st.1 si.1).mp ((sites _).mp si).1
    omega
  have hi : l+10*v ≤ (X.s u).stop+v := by
    by_contra! gt
    obtain ⟨i,si,e,_,_⟩ := atlas.next su gt
    have := (ix.le_start si.1 su.1).mp ((sites _).mp si).2
    omega
  have inside (j) (inRange : t ≤ j ∧ j ≤ u) : InsideTen X N l v j := by
    have h := (sites _).mpr inRange
    exact ⟨h.1,h.2.1⟩
  have start : StrictSites X N l v t u :=
    ⟨⟨st.1,first⟩,⟨su.1,last⟩,inside,lo,hi⟩
  have top := atlas.loop.short _ _ (ix.rich st.1) (by omega)
  obtain ⟨b,sb,bs,bw,bp⟩ := atlas.next st (by omega)
  have tb : t < b := by
    by_contra! le
    have := (ix.le_start sb.1 st.1).mp le
    omega
  have bu := ((sites _).mp sb).2
  have base := first.1
  have late := (ix.le_start sb.1 su.1).mp bu
  obtain ⟨c,sc,us,uw,up⟩ := atlas.prev su (by omega)
  obtain ⟨tc,cu⟩ := (sites _).mp sc
  let r := b-t
  have valid (j) (a : t ≤ j) (d : j ≤ u) := (sites j).mpr ⟨a,d⟩
  have fwd (j) (a : t ≤ j) (d : j ≤ c) :
      ∃ z, b ≤ z ∧ z ≤ u ∧ (X.s z).start = (X.s j).start+v := by
    have sj := valid j a (by omega)
    have en := ix.le_stop sj.1 sc.1 d
    have cap : (X.s j).stop+v < l+10*v := by
      have := last.2
      unfold Span.stop at en this ⊢
      omega
    obtain ⟨z,sz,e,_,_⟩ := atlas.next sj cap
    have := (ix.le_start st.1 sj.1).mp a
    exact ⟨z,(ix.le_start sb.1 sz.1).mpr (by omega),((sites _).mp sz).2,e⟩
  have back (z) (a : b ≤ z) (d : z ≤ u) :
      ∃ j, t ≤ j ∧ j ≤ c ∧ (X.s z).start = (X.s j).start+v := by
    have sz := valid z (by omega) d
    have := (ix.le_start sb.1 sz.1).mp a
    obtain ⟨j,sj,e,_,_⟩ := atlas.prev sz (by omega)
    have := (ix.le_start sz.1 su.1).mp d
    exact ⟨j,((sites _).mp sj).1,(ix.le_start sj.1 sc.1).mpr (by omega),e⟩
  have move (j) (a : t ≤ j) (d : j ≤ c) : b ≤ j+r ∧ j+r ≤ u ∧
      (X.s (j+r)).start = (X.s j).start+v :=
    shift_indices (f:=fun t => (X.s t).start) tb.le cu
      (fun x y l r l' r' => ix.le_start (valid _ l r).1 (valid _ l' r').1)
      bs fwd back a d
  have endp : c+r = u := by
    obtain ⟨l,r,e⟩ := move c tc le_rfl
    exact le_antisymm r ((ix.le_start su.1 (valid _ (by omega) r).1).mpr (us.trans e.symm).le)
  have size : t+r = b := Nat.add_sub_of_le tb.le
  refine ⟨t,u,r,⟨start,by omega,by omega,?_,?_,?_⟩,core⟩
  · intro j a d
    obtain ⟨l,e,s⟩ := move j a (by omega)
    have sj := valid j a (by omega)
    have sh := valid (j+r) (by omega) e
    have z := sj.2.1.1
    obtain ⟨i,si,eq,w,p⟩ := atlas.prev sh (by omega)
    have ij := (ix.le_start si.1 sj.1).mpr (by omega)
    have ji := (ix.le_start sj.1 si.1).mpr (by omega)
    obtain rfl : i=j := le_antisymm ij ji
    exact ⟨s,w,p⟩
  · intro j a d cap
    obtain ⟨z,sz,e,_,_⟩ := atlas.next (valid _ a d) cap
    have zu := (ix.le_start sz.1 su.1).mp ((sites _).mp sz).2
    have := (ix.le_start (valid _ a d).1 sc.1).mpr (by omega)
    omega
  intro j a d
  have sj := valid j a (by omega)
  have cmp := (ix.strict sj.1 sb.1 (by omega)).1
  by_contra! bad
  obtain ⟨i,si,e,_,_⟩ := atlas.prev sj bad
  have := (ix.le_start st.1 si.1).mp ((sites _).mp si).1
  omega

theorem shift (ri : Rich F X.w q I) (it : inner l v I) :
    ∃ t u r, StrictShift X p N l v t u r ∧
      ∀ i, t < i → i < u → Essential F X.w (p i) (X.s i) :=
  atlas.positions (atlas.exists_site ri it)

end Atlas

open Burnside253.Step (withRoots)
open Descending (Chain live entry)

theorem chart (lb : 144 ≤ n) (fl : Flexible T hn W)
    (ha : NewFree T a) (ex : W = L++ten a++R) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (A : Chain)
      (g : Cube T (withRoots T) hn N p O) (ix : Index (nextRoots T hn) N p O),
      O.w = W ∧ Records g A ∧
      (∀ i, live A i → (entry A i).tie = g.priority listCode i) ∧
      Atlas ix L.length a.length := by
  obtain ⟨N,p,O,rfl,v,ix,choose⟩ := initial_policy lb fl (policy _ _ L.length a.length)
  let g := Cube.make (Track.rules (D:=withRoots T) rfl) v
  obtain ⟨A,h,tg⟩ := g.frames ix (g.priority listCode)
  exact ⟨_,_,_,_,g,ix,rfl,h,tg,loop ha fl.1 ex,choose⟩

#print axioms Atlas.shift
#print axioms chart
end Burnside253.Paths.Track.Orbit
