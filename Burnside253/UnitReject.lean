-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.UnitCase
import Burnside253.UnitOrbit
import Burnside253.UnitJump
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

theorem Prepared.reject_anchored [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    {D : Wd m} {I : Square.Span} {q : ℕ}
    (prep : Prepared T one L E R U M V D)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (room : F.length+8*W.length+G.length ≤ D.length)
    (eq : D = P++ten W++Q) (ha : NewFree T W)
    (structured : SplitCenter (nextRoots T one) M)
    (bar : Square.Bar (nextRoots T one) D q I) (wide : 51*q ≤ I.width)
    (start : I.start = P.length+1)
    (under : I.start+21*q ≤ F.length)
    (above : F.length+21*q ≤ I.stop+W.length)
    (held : I.stop < P.length+W.length) : False := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,C,l,il,ey,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  rw [←ey] at prep ml mr eq room bar
  have ri := rich_iff_mark.mpr (Marked.of_long bar (by omega))
  have ph : Orbit.Phase (nextRoots T one) Y.w P.length W.length q I := by
    intro J _ same rj _ _
    obtain ⟨z,mark,rfl,rfl⟩ := rj.hit
    exact .inl (Marked.of_long (Square.marked_bar mark) (by omega))
  obtain ⟨i,site,si,vi⟩ := atlas.find ri ⟨by omega,by omega⟩ ph
  obtain ⟨t,u,r,rfl,ss,core⟩ := atlas.anchored site (si ▸ start)
  rw [←si,←vi] at under above
  rw [←si] at held
  obtain ⟨b,lo,hi,front,rear⟩ := ss.blocks_anchored il under above held room
  have hr := ss.pos
  have band := CushBand.cut (F:=F) (G:=G) (t:=b) (u:=b+8*r-1) ss hl tl eq
    lo.le (by omega) hi.le front rear
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  by_cases single : r=1
  · subst r
    have slice : UnitSlice T Y v K F.length G.length C b (b+8*1-1) := by
      refine ⟨band,fun j hj => ⟨band.on j hj.1 hj.2,trivial⟩,?_⟩
      intro j lj hj
      exact ⟨trivial,(ss.move j (by omega) (by omega)).2⟩
    exact h.no_unit ix tg ct il hl tl lb prep word left right pre suf ml mr slice
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) structured
  rcases lt_or_ge r 3 with small|large
  · exact h.no_dual ix tg ct il hl tl lb prep word left right pre suf ml mr band
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) (by omega)
  exact h.absent_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr band
    (fun z l e => core z (by omega) (by omega)) mix (by omega) (by omega)

#print axioms Prepared.reject_anchored

end Burnside253.Paths.Track
