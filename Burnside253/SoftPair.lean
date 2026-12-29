-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftTally
import Burnside253.SideRight

/-! Glue the two copies at an exposed interval, retaining the actual
endpoints of the old word as well as both possible donors. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

theorem stream12_back (st : Stream12 T one W) : Stream12 T one (invRev W) := by
  intro b root P pw pa
  have sel : Selection.Root T k b := root
  have rev := fracPower_invRev pw
  rw [FreeGroup.invRev_invRev] at rev
  have short := st (sel.inverse le_rfl) rev (fracPower_invRev pa)
  simpa only [FreeGroup.invRev_length] using short

structure Spread (mark : CyclicMark T one W a P Q i)
    (X Z U M V D R F G : Wd m) (c π c' π' d e b b' : ℕ) : Prop where
  word : D = U++M++V
  eq : R = F++ten W++G
  hw : Primitive W
  st : Stream12 T one W
  stream : Stream32 T one W
  low : F.length ≤ c
  high : G.length ≤ c'
  order : c+c' ≤ R.length
  west : π+(R.length-c'-c) = D.length-π'
  east : π'+(R.length-c-c') = D.length-π
  slice : GridSlice D R c π (R.length-c')
  reverse : GridSlice (invRev D) (invRev R) c' π' (R.length-c)
  wallL : c=F.length ∨ Far T one (invRev D) (D.length-π)
  wallR : c'=G.length ∨ Far T one D (D.length-π')
  left : Tally mark F X U D R c π (R.length-c') d b
  right : Tally mark.rev (invRev G) (invRev Z) (invRev V) (invRev D) (invRev R) c' π' (R.length-c) e b'

theorem Margin.join (h : Margin mark F X U D R l r s c π)
    (j : Margin mark.rev (invRev G) (invRev Z) (invRev V) (invRev D) (invRev R)
      (R.length-r) (R.length-l) (D.length-(s+(r-l))) c' π')
    (lr : l ≤ r) (word : D = U++M++V) (eq : R = F++ten W++G)
    (hw : Primitive W) (st : Stream12 T one W) (stream : Stream32 T one W)
    (pre : U <+: X) (suf : V <:+ Z) :
    ∃ d e b b', Spread mark X Z U M V D R F G c π c' π' d e b b' := by
  have old := h.slice.oldBound
  have cap := h.slice.bound
  have fromR := j.slice.oldBound
  rw [FreeGroup.invRev_length] at fromR
  have a₁ := h.edge
  have a₂ := j.edge
  have bl := h.shift
  have br := j.shift
  have lo := h.low
  have hi := j.low
  rw [FreeGroup.invRev_length] at hi
  have len : R.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have order : c+c' ≤ R.length := by omega
  have align : π+(R.length-c')=D.length-π'+c := by omega
  have west : π+(R.length-c'-c) = D.length-π' := by omega
  have east : π'+(R.length-c-c') = D.length-π := by omega
  have sl := h.slice.sew j.slice a₁ lr align (by omega)
  have rs := sl.reflect
  rw [show R.length-(R.length-c')=c' by omega,
    show D.length-(π+(R.length-c'-c))=π' by omega] at rs
  have wall := j.wall
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,FreeGroup.invRev_length] at wall
  have src : U <+: D := ⟨M++V,by rw [word,List.append_assoc]⟩
  have src' : V <:+ D := ⟨U++M,word.symm⟩
  have eq' : invRev R = invRev G++ten (invRev W)++invRev F := by
    simp only [eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  obtain ⟨d,b,m₁⟩ := h.tally pre src eq hw st stream sl (by omega)
    (by rw [west];exact wall.imp_left (by intro;omega))
  obtain ⟨e,b',m₂⟩ := j.tally (prefix_invRev_of_suffix suf) (prefix_invRev_of_suffix src')
    eq' (S41.primitive_invRev hw) (stream12_back st) (reverse_stream stream) rs
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
    (by rw [east,FreeGroup.invRev_length,FreeGroup.invRev_length];exact h.wall.imp_left (by intro;omega))
  exact ⟨d,e,b,b',word,eq,hw,st,stream,lo,hi,order,west,east,sl,rs,h.wall,wall,m₁,m₂⟩

end Burnside253.Paths.Track

