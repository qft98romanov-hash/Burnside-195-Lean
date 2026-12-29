-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapUnit
import Burnside253.CapRange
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

set_option maxHeartbeats 1600000 in
theorem Prepared.reject_long_cap [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    {D : Wd m} {I : Square.Span} {q : ℕ}
    (prep : Prepared T one L E R U M V D)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (room : F.length+8*W.length+G.length ≤ D.length)
    (eq : D = P++(List.replicate 113 W).flatten++Q)
    (structured : SplitCenter (nextRoots T one) M)
    (rich : Square.Rich (nextRoots T one) D q I)
    (maximal : HeavyCap T one D P.length W.length q)
    (cover : W.length ≤ I.width+1) (short : I.width < W.length+q)
    (start : P.length+3*W.length ≤ I.start)
    (under : I.start+21*q ≤ F.length)
    (above : F.length+21*q ≤ I.stop+W.length)
    (early : F.length ≤ P.length+94*W.length) : False := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,ey,valid,il,core⟩ := initial_core (by omega) fl
  let l := Cube.make (Track.rules (D:=withRoots T) rfl) valid
  obtain ⟨C,hl,tl⟩ := l.frames il (l.priority listCode)
  rw [←ey] at prep ml mr eq room rich maximal
  obtain ⟨d,ss,front,rear⟩ := cap_range il valid.toOrdered eq rich maximal cover short start
    under above early room
  have band : CushBand T Y v K F.length G.length C (d+1) (d+8) 1 := by
    have a := (ss.range (d+1) (by omega)).1
    have b := (ss.range (d+8) (by omega)).1
    have p := ss.block eq hl tl
    refine ⟨⟨a,front⟩,⟨b,rear⟩,⟨a.1,ss.pos,fun j l h => p.per _ (by omega) (by omega),
      fun j l h => p.eq _ (by omega) (by omega)⟩,?_⟩
    intro v' Y' C' one' l' base hl' tl'
    have p' := ss.mirror_block eq base hl' tl'
    exact ⟨b.reverse.1,ss.pos,fun j l h => p'.per _ (by omega) (by omega),
      fun j l h => p'.eq _ (by omega) (by omega)⟩
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  have slice : UnitSlice T Y v K F.length G.length C (d+1) (d+8) := by
    refine ⟨band,fun j hj => ⟨band.on j hj.1 hj.2,trivial⟩,?_⟩
    intro j lj hj
    exact ⟨trivial,(ss.move j (by omega) (by omega)).2⟩
  exact h.no_long_unit ix tg ct il hl tl lb prep word left right pre suf ml mr slice
    (fun z l e => core z (band.on z l.le e.le)) mix eq ss (by omega) (by omega) (by omega) structured

#print axioms Prepared.reject_long_cap
end Burnside253.Paths.Track
