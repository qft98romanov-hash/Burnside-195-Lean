-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewCopy
import Burnside253.ViewSound
import Burnside253.ViewShield
import Burnside253.GapShield

/-! A short final image cannot sit after the first full period
of the missed power. A translated copy would protect it. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}

theorem Cube.short_end_le (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O) (hj : On N j) (last : On N N) (near : j+1=N)
    (eq : (g.v x).w = F++ten a++G) (pos : 0 < a.length)
    (prev : ((g.v x).s j).start ≤ F.length)
    (short : ¬Square.Rich (nextRoots T hn) (g.v x).w (p N) ((g.v x).s N))
    (endp : ((g.v x).s N).stop < F.length+10*a.length) :
    ((g.v x).s N).start ≤ F.length+a.length := by
  by_contra! late
  have target := (g.valid x).bar _ last
  obtain ⟨J,bar,st,width⟩ := target.previous eq late endp
  have previous_mark : Marked (nextRoots T hn) (g.v x).w (p N) J 27 := by
    obtain ⟨u,cu,pu,ru,a₀,lo,hi,cl⟩ := (g.valid x).beside_mark last (i:=N+1)
      (fun h => by have := (mem_active.mp h).1.2;omega) (.inl rfl)
    obtain ⟨_,v,cv,pv,rv⟩ := bar
    let b := a₀-a.length
    have ab : b+a.length=a₀ := by unfold b;omega
    have e : J.stop+a.length = ((g.v x).s N).stop := by unfold Span.stop;omega
    refine ⟨v,cv,pv,rv,b,by omega,by omega,?_⟩
    apply (Line.clean_transfer (pu.trans pv.symm) (s:=a₀) (t:=b) ?_).mp cl
    apply Line.phase (pu.trans pv.symm)
    intro h hh
    have w := block_letter (q:=10) (z:=b+h-F.length) eq (by omega)
    rw [show F.length+(b+h-F.length)=b+h by omega,
        show F.length+(b+h-F.length+a.length)=a₀+h by omega,
        ru.at_pos (a₀+h) (by omega) (by omega),rv.at_pos (b+h) (by omega) (by omega)] at w
    exact (Option.some.inj w).symm
  have full (y : State) (off : j ∉ active N y) :
      Square.Rich (nextRoots T hn) (g.v y).w (p N) ((g.v y).s N) :=
    g.rich_unmoved ix last (by rwa [show N-1=j by omega])
      (fun h => by have := (mem_active.mp h).1.2;omega)
  apply short
  by_cases hit : j ∈ active N x
  · have lo := (g.valid x).beside last (i:=N+1)
      (fun h => by have := (mem_active.mp h).1.2;omega) (.inl rfl)
    have ed := g.pair hj x
    rw [← (mem_active.mp hit).2,Function.update_eq_self] at ed
    have lt := (GapShield.reflect_lt bar target).mpr (by omega)
    have gt := (GapShield.reflect_lt ((g.valid x).bar _ hj) bar).mpr (by omega)
    obtain ⟨back,_⟩ := GapShield.protected_screen g.rules.selected
      (ed.side.mirror g.rules.selected) (bar.mirror g.rules.selected)
      (target.mirror g.rules.selected) lt gt
      (.inr ⟨previous_mark.mirror (by decide) (bar.mirror g.rules.selected),
        .inr (by
          have := (target.mirror g.rules.selected).smaller_contact (bar.mirror g.rules.selected) lt
          omega)⟩)
    have same := (((g.valid (Function.update x j false)).bar _ last).mirror g.rules.selected).inject
      back (ed.right _ last (by omega)).same
    have val := congrArg Span.width same.1
    simp only [Span.width_reflect] at val
    exact Back.rich_same (ed.right _ last (by omega)) (full _ (by simp)) target val
  · exact full x hit

end Burnside253.Paths.Track
