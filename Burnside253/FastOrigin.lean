-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastFault
import Burnside253.FastPrecise

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Burnside253.Step (withRoots)
open Track.Protect
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {lb : 195 ≤ n} {L R U V E X Z M C : Wd m}

theorem Prepared.reshape_precise [Burnside253.Paths.Track.FlipGuard T] (prep : Prepared T one L E R U M V C)
    (he : 195 ≤ n)
    (cap : PreciseOrigin T L E R U M V) (la : L <+: X) (rb : R <:+ Z) (initial : DonorShape T one X Z L E R)
    (free : Sec72.Free (nextRoots T one).set 10 E) :
    ∃ U' M' V', U++M++V = U'++M'++V' ∧ Prepared T one L E R U' M' V' C ∧
      PreciseOrigin T L E R U' M' V' ∧
      DonorShape T one X Z U' M' V' ∧ OneSafe T one X Z U' M' V' ∧ DetailedShape T one X Z U' M' V' := by
  rcases cap with ⟨rfl,rfl,rfl⟩ | ⟨P,x,D,y,Q,a,W,l,r,lx,ly,_,_,fd,room,can,rt,mx,
    long,upper,turn,old,cl⟩
  · refine ⟨_,_,_,rfl,prep,.inl ⟨rfl,rfl,rfl⟩,initial,fun h => (h.elim OneWindow.nonfree OneWindow.other_nonfree free).elim,?_⟩
    exact .inl free
  obtain ⟨i,pre⟩ := turn_phase (by omega) rfl rt mx turn
  have large : n*a.length ≤ (x++D++y).length + 72*a.length := by
    rw [Nat.sub_mul] at long;omega
  obtain ⟨U',M',V',eq,s,t,seam,parts,det⟩ :=
    detail_turn (by omega) rt can mx pre large upper turn
  have same : U++M++V = U'++M'++V' := old.symm.trans eq
  have precise : PreciseOrigin T L E R U' M' V' :=
    .inr ⟨P,x,D,y,Q,a,W,l,r,lx,ly,s,t,fd,room,can,rt,mx,long,upper,turn,eq,by rw [←same];exact cl⟩
  refine ⟨U',M',V',same,
    ⟨precise.origin,s.trans ((List.prefix_append _ _).trans l),t.trans ((List.suffix_append _ _).trans r),
      seam,by rw [← same];exact prep.band,by rw [← same];exact prep.cls,
      by rw [← same];exact prep.output,prep.fixed⟩,precise,
    .inr ⟨P,x,D,y,Q,a,l.trans la,r.trans rb,fd,rt,⟨i,pre.isInfix⟩,mx,parts⟩,?_,
    .inr ⟨P,x,D,y,Q,a,i,l.trans la,r.trans rb,fd,rt,pre,can,mx,parts,det⟩⟩
  intro display
  have price := parts.cost_one rt display
  obtain ⟨lower,upper⟩ := room
  rw [List.length_append,List.length_append] at price
  rw [List.length_append] at lower upper
  refine parts.protected_ends (l.trans la) (r.trans rb) rt ⟨i,pre.isInfix⟩ mx
    (by omega) (by omega) (display.elim OneWindow.nonfree OneWindow.other_nonfree) ?_
  intro total
  rw [List.length_append,List.length_append] at total
  omega

theorem Prepared.reshape_precise_product [Burnside253.Paths.Track.FlipGuard T] (prep :
    Prepared T one (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U M V C)
    (he : 195 ≤ n)
    (cap : PreciseOrigin T (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U M V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    ∃ U' M' V', U++M++V = U'++M'++V' ∧ U' <+: X ∧ V' <:+ Z ∧
      Prepared T one (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U' M' V' C ∧
      PreciseOrigin T (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U' M' V' ∧
      DonorShape T one X Z U' M' V' ∧ OneSafe T one X Z U' M' V' ∧ DetailedShape T one X Z U' M' V' := by
  let d := T.dec k X Z
  have hx := (TailChart.fixed_strip (by omega) left).1
  have hz := (TailChart.fixed_strip (by omega) right).1
  obtain ⟨tri,ea,eb,red,_⟩ := T.ih10 _ le_rfl _ _ hx hz
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [←List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  have free (A : Wd m) (f : FreeMod n T.Rel 10 k A) :
      Sec72.Free (nextRoots T one).set 10 A :=
    fun b h => f.2 b h.prim (fun j _ hj => h.fresh j hj)
  obtain ⟨U',M',V',eq,h,precise,shape,guard,det⟩ :=
    prep.reshape_precise he cap pre suf (.inl ⟨d.D₁,d.D₂,d.X,tri,
      free _ tri.1,free _ tri.2.1,ea,eb,red⟩) (free _ tri.2.2.1)
  exact ⟨_,_,_,eq,h.left.trans pre,h.right.trans suf,h,precise,shape,guard,det⟩

theorem FastFault.reshape_precise [Burnside253.Paths.Track.FlipGuard T] (h : FastFault T lb) (he : 195 ≤ n)
    (cap : PreciseOrigin T (T.dec k h.X h.Z).A' (T.dec k h.X h.Z).D₃
      (T.dec k h.X h.Z).B' h.U h.M h.V) :
    ∃ b : FastFault T lb, b.W = h.W ∧ b.F = h.F ∧ b.G = h.G ∧
      b.X = h.X ∧ b.Z = h.Z ∧ b.O = h.O ∧ DonorShape T (by omega) b.X b.Z b.U b.M b.V ∧
      OneSafe T (by omega) b.X b.Z b.U b.M b.V ∧ DetailedShape T (by omega) b.X b.Z b.U b.M b.V := by
  obtain ⟨U,M,V,eq,pre,suf,prep,_,shape,guard,det⟩ := h.prep.reshape_precise_product he cap h.left h.right
  exact ⟨{h with U := U, M := M, V := V, pre := pre, suf := suf, word := h.word.trans eq, prep := prep},rfl,rfl,rfl,rfl,rfl,rfl,shape,guard,det⟩

end Burnside253.Paths.Hub




namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

end Burnside253.Paths.Hub
