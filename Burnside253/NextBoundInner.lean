-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextBoundLeft

/-! A matched output place past three repeats and one further step at both ends
must come from the central block of at most three input places. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z : Wd m}

theorem Records.inner_source_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (rev : Reflected K v v' Y Y') (lb : 195 ≤ n)
    [Forward ix U.length] [Backward ix V.length]
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : invRev Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (onA : On K a) (after : F.length ≤ (Y.s a).start)
    (onB : On K b) (before : G.length ≤ (Y'.s b).start)
    (per : Incoming.Repeated C a (a+3*r+1) r)
    (per' : Incoming.Repeated C' b (b+3*s+1) s)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (late : a+3*r+1 ≤ c) (early : b+3*s+1 ≤ K+1-c) :
    U.length < (O.s u).start + 42*p u ∧
    (O.s u).stop < U.length+M.length+42*p u ∧
    Meets U M (O.s u) ∧ (O.s u).width < 115*p u := by
  have ml' : ¬ ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  have lo : U.length < (O.s u).start + 42*p u := by
    apply lt_of_not_ge
    intro room
    exact late.not_gt (h.cover_limit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' onA after per last room)
  have hi : V.length < O.w.length - (O.s u).stop + 42*p u := by
    apply lt_of_not_ge
    intro room
    exact early.not_gt (h.cover_limit_right_tight ix tg ct il il' hl' rev lb right
      (prep.right.trans suf) ⟨U++M,word.symm⟩ mr' onB before per' last room)
  have bar := g.pin_start.bar _ last.1
  have e := bar.bound
  rw [word] at bar
  rw [word,List.length_append,List.length_append] at e hi
  have up : (O.s u).stop < U.length+M.length+42*p u := by omega
  have low := ix.width_lower last.1
  refine ⟨lo,up,?_,?_⟩
  · unfold Meets Square.Span.stop
    unfold Square.Span.stop at up
    omega
  · exact lt_of_not_ge fun wide => up.not_ge ((prep.seam.anchor bar wide).resolve_left lo.not_ge)

end Burnside253.Paths.Track
