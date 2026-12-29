-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackBridge
import Burnside253.CornerBars
import Burnside253.GlueHidden
namespace Burnside253.Paths.Track.Bridge
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry
open Square (Bar Span)
variable {m n k p q r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X : Wd m} {I J K : Span}

theorem two_doors (left : Bar (nextRoots T hn) X p I)
    (middle : Bar (nextRoots T hn) X r J) (right : Bar (nextRoots T hn) X q K)
    (u : I.start < J.start) (v : J.start < K.start) (wide : 30*r ≤ J.width)
    (a : 15*p < 2*r) (b : 15*q < 2*r) :
    ∃ P l h R : Wd m, Selection.Root T k l ∧ Selection.Root T k h ∧
      X = P++ten l++ten h++R ∧ I.stop ≤ P.length ∧ (P++ten l++ten h).length ≤ K.start := by
  have lc := (left.contact middle u).1
  have rc := (middle.contact right v).2
  unfold Span.contact Span.stop at lc rc
  obtain ⟨P,l,R₀,hl,sl,pl,ex⟩ := block (d:=2*r) (e:=0) middle (by omega)
  obtain ⟨Q,h,R,hh,sh,ql,ey⟩ := block (d:=12*r) (e:=0) middle (by omega)
  have m : P++ten l <+: X := ⟨R₀,ex.symm⟩
  have n : Q <+: X := ⟨ten h++R,by rw [← List.append_assoc];exact ey.symm⟩

  have same : P++ten l = Q := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,sl]
    omega
  refine ⟨P,l,h,R,hl,hh,by rw [same];exact ey,by unfold Span.stop;omega,?_⟩
  rw [same,List.length_append,ten,length_flatten_replicate,sh]
  omega
end Burnside253.Paths.Track.Bridge

