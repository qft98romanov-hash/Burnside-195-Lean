import Burnside253.DonorCase
import Burnside253.DonorTailShared
import Burnside253.DonorPhaseSlices
import Burnside253.GridShort211
import Burnside253.FastGrid207
import Burnside253.FastPrecise
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind
class NarrowBound {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  get : Mix T
  odd : n%2=1
end Burnside253.Paths.Hub
open Burnside253.Paths.Hub
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem SoftParts.cost211 (parts : SoftParts T P W Q a U M V) (rt : Selection.Root T k a)
    (narrow : Fits (nextRoots T one).set 24 M) : n*a.length ≤ W.length+32*a.length := by
  rcases parts with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,G,_,_,_,_,_,eq,head⟩ | ⟨_,_,_,_,_,_,_,_,size,_⟩
  · rw [eq,List.length_append,length_flatten_replicate];omega
  · rcases head with ⟨fr,cost⟩|⟨_,cost⟩
    · have len := narrow _ (rt.inverse le_rfl) G
        (by rw [eq];exact List.infix_append_right.trans List.infix_append_left) fr
      rw [FreeGroup.invRev_length] at len;omega
    · omega
  · omega

theorem GridSlice.narrow211 {c π d : ℕ} {O Y : Config m} (s : GridSlice O.w Y.w c π d)
    (word : O.w = U++M++V) (stream : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (st : π ≤ U.length) (en : U.length+M.length ≤ π+(d-c)) : Fits (nextRoots T one).set 24 M := by
  rintro a ha R ⟨P,Q,e⟩ read
  have len := congrArg List.length e
  simp only [List.length_append] at len
  obtain ⟨i,rd⟩ := (frac_iff ha.prim (U++P) R (Q++V)).mp read
  have rd' : Reads O.w (lineOf a ha.prim i) (U.length+P.length)
      (U.length+P.length+R.length) := by
    rw [word,←e]
    simpa only [List.append_assoc,List.length_append] using rd
  obtain ⟨z,cz,pz,read⟩ := s.transfer (show (nextRoots T one).family.current (lineOf a ha.prim i)
    from ⟨a,ha,i,rfl⟩) rd' (by omega) (by omega)
  have ord := s.order
  have := stream_short (c:=12) stream.short eq cz read (by omega) (by omega)
  change z.p = a.length at pz
  omega

theorem SoftShape.readersFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : SoftShape T one X Z U M V) (lb : 195 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : Fits (nextRoots T one).set 24 M) : EmptyGuard T one X Z U M V := by
  rcases h with ⟨_,_,_,fm,fa,fb,l,r,red⟩ | ⟨P,x,E,y,Q,a,px,yq,mid,rt,fu,occ,parts⟩
  · exact .inr (.inl ⟨fm,fun ⟨x,z⟩ => x.no_initial z fa fb l r red⟩)
  have size := parts.cost211 rt narrow
  have fl := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  have xl : 11*a.length ≤ x.length := by omega
  have yl : 11*a.length ≤ y.length := by omega
  have small : x.length+E.length+10*a.length ≤ n*a.length := by omega
  have blockL {D : Wd m} (eq : P=U++D) (fit : Fits (nextRoots T one).set 40 D) :
      ¬ArmReader T one X U := fun h => h.blocked px eq fit occ rt fu xl
  have blockR {D : Wd m} (eq : Q=D++V) (fit : Fits (nextRoots T one).set 40 D) :
      ¬ArmReader T one (invRev Z) (invRev V) := fun h => h.blocked_right yq eq fit occ rt fu yl
  rcases parts with ⟨rfl,rfl,_⟩|⟨_,d₁,_,_,_,_,e₂,_,_,cut,_⟩|
    ⟨H,E₃,Y,D,eq,sy,qv,yd,sizeL,loss⟩
  · exact .inl ⟨blockL (D:=[]) (by simp) grid_empty,blockR (D:=[]) (by simp) grid_empty⟩
  · have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,cut.triD,.inl rfl⟩
    have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    exact .inl ⟨blockL cut.hL (a1.mono (by decide)),blockR cut.hR (b2.mono (by decide))⟩
  rw [List.length_append,List.length_append] at sizeL
  have joint : ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V)) :=
    fun ⟨x,z⟩ => x.absorb_joint z px yq rt fu occ small (by omega) (by omega) qv yd loss
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,opt,node⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have b3 := soft_side (one:=one) (A:=E₃) ⟨_,_,_,te,.inr (.inr rfl)⟩
  rcases opt with rfl|rfl
  · rw [List.nil_append] at eq
    by_cases nil : Y=[]
    · rw [nil,List.append_nil] at eq
      exact .inr (.inl ⟨eq.symm ▸ b3,joint⟩)
    have clean := yd.resolve_left nil
    exact .inr (.inr ⟨blockR qv (by rw [clean];exact grid_empty),E₃,Y,eq,b3,nil,
      .inr ⟨_,rt,Sec72.fracPower_infix fu sy.isInfix⟩⟩)
  rw [List.append_nil] at pe
  refine .inl ⟨blockL pe (a1.mono (by decide)),?_⟩
  rcases yd with rfl|rfl
  swap
  · exact blockR qv grid_empty
  simp only [List.nil_append] at node
  rcases node with ⟨_,eq'⟩|⟨s,K,_,_,j,kq,_⟩
  · exact blockR eq' (b2.mono (by decide))
  have sub : K <:+ d₃ := by rw [cut,j,←List.append_assoc];exact List.suffix_append _ _
  have p : D <:+ invRev K++e₂ := by
    rw [qv,←List.append_assoc] at kq
    exact ⟨s,List.append_cancel_right kq⟩
  exact blockR qv ((((fit_inv20 (a3.infix sub.isInfix)).append b2).infix p.isInfix).mono (by decide))

theorem SoftShape.no_jointFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : SoftShape T one X Z U M V) (lb : 195 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : Fits (nextRoots T one).set 24 M) (l : ArmReader T one X U)
    (r : ArmReader T one (invRev Z) (invRev V)) : False := by
  rcases h.readersFast lb left right narrow with p|p|p
  · exact p.1 l
  · exact p.2 ⟨l,r⟩
  · exact p.1 r

end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem SoftShape.protect_withFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] {q : ℕ}
    (h : SoftShape T one X Z U M V) (lb : 195 ≤ n) (bound : 111+2*q ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (cost : ∀ P u Q a, Selection.Root T k a → SoftParts T P u Q a U M V →
      n*a.length ≤ u.length+q*a.length)
    (nonfree : ¬Sec72.Free (nextRoots T one).set 10 M) :
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) := by
  rcases h with ⟨_,_,_,fm,fa,fb,l,r,red⟩ | ⟨P,x,E,y,Q,a,px,yq,mid,rt,fu,occ,parts⟩
  · exact False.elim (nonfree fm)
  have size := cost P _ Q a rt parts
  have fl := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have price := Nat.mul_le_mul_right a.length bound
  rw [Nat.add_mul,mul_assoc] at price
  have xl : 11*a.length ≤ x.length := by omega
  have yl : 11*a.length ≤ y.length := by omega
  refine parts.protected_ends px yq rt fu occ xl yl nonfree ?_
  intro total
  rw [List.length_append,List.length_append] at total
  have := Nat.mul_le_mul_right a.length lb
  omega

theorem SoftShape.protectFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T]
    (h : SoftShape T one X Z U M V) (lb : 195 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : Fits (nextRoots T one).set 24 M) (nonfree : ¬Sec72.Free (nextRoots T one).set 10 M) :
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) :=
  h.protect_withFast (q:=32) (by omega) (by omega) left right
    (fun _ _ _ _ root parts => parts.cost211 root narrow) nonfree

theorem SoftShape.protect_or_singleFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T]
    (h : SoftShape T one X Z U M V) (lb : 195 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : Fits (nextRoots T one).set 24 M) :
    (¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V)) ∨
    (Sec72.Free (nextRoots T one).set 10 M ∧
      ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V))) := by
  by_cases free : Sec72.Free (nextRoots T one).set 10 M
  · exact .inr ⟨free, fun ⟨l,r⟩ => h.no_jointFast lb left right narrow l r⟩
  exact .inl (h.protectFast lb left right narrow free)

end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

theorem seam_endsFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (px : P++x <+: X) (yq : y++Q <:+ Z)
    (mid : Fits (roots (withRoots T) n) 62 E) (rt : Selection.Root T k a)
    (fu : FracPower a (x++E++y))
    (size : n*a.length ≤ (x++E++y).length+32*a.length) :
    21*a.length ≤ x.length ∧ 21*a.length ≤ y.length := by
  have fl := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) (by omega) rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  omega

end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem GridParts207.shapeFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : GridParts207 T one P (x++E++y) Q a U M V)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (mid : Fits (roots (withRoots T) n) 62 E)
    (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (fu : FracPower a (x++E++y))
    (room : (x++E).length + 65*a.length ≤ n*a.length ∧
      (E++y).length + 65*a.length ≤ n*a.length) :
    GridShape211 T one X Z U M V := by
  obtain ⟨A,B,C,e,da,db,dc,pl,pr,cost,other⟩ := h
  have fl := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [← nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  have onR (ex : ∃ H, Q=H++V ∧ Fits (nextRoots T one).set 20 H)
      (large : 11*a.length ≤ y.length) : GridGuard T one (invRev Z) (invRev V) := by
    obtain ⟨H,hq,fit⟩ := ex
    have hf : Fits (nextRoots T one).set 20 (invRev H) := by
      intro b hb R sub f
      have hh := fit _ (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev f)
      simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh
    have rev := reverse_occ one rfl occ
    have fv := fracPower_invRev fu
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
    refine ⟨invRev Q,invRev y,invRev H,invRev E,invRev x,invRev P,invRev a,?_,?_,hf,
      rev,rt.inverse le_rfl,fv,by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega⟩
    · obtain ⟨J,eq⟩ := yq
      exact ⟨invRev J,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append]⟩
    · rw [hq,FreeGroup.invRev_append]
  

  have onL (ex : ∃ H, P=U++H ∧ Fits (nextRoots T one).set 20 H)
      (large : 11*a.length ≤ x.length) : GridGuard T one X U := by
    obtain ⟨H,hp,fit⟩ := ex
    exact ⟨P,x,H,E,y,Q,a,px,hp,fit,occ,rt,fu,large⟩
  obtain ⟨roomL,roomR⟩ := room
  rw [List.length_append] at roomL roomR
  by_cases small : n*a.length ≤ (x++E++y).length + 48*a.length
  · rw [List.length_append,List.length_append] at small
    exact .inl ⟨A,B,C,e,da,db,dc,fun _ =>
      ⟨fun ne => onL (pl ne) (by omega),fun ne => onR (pr ne) (by omega)⟩⟩
  obtain ⟨p,q,fa,fc,fb,hi⟩ := other (lt_of_not_ge small)
  refine .inr ⟨A,B,C,invRev a,e,da,db,dc,fa,fc,rt.inverse le_rfl,fb,
    by rw [FreeGroup.invRev_length];exact hi,?_⟩
  intro narrow
  have size := cost narrow
  rw [List.length_append,List.length_append] at size
  by_cases xl : 11*a.length ≤ x.length
  · exact .inl (onL p xl)
  exact .inr (onR q (by omega))

end Burnside253.Paths.Track
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Burnside253.Step (withRoots)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {lb : 195 ≤ n} {L R U V E X Z M C : Wd m}

theorem Prepared.reshape_gridFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (prep : Prepared T one L E R U M V C)
    (hn : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (cap : PreciseOrigin T L E R U M V) (la : L <+: X) (rb : R <:+ Z) (free : FreeMod n T.Rel 10 k E) :
    ∃ U' M' V', U++M++V = U'++M'++V' ∧ Prepared T one L E R U' M' V' C ∧
      GridShape211 T one X Z U' M' V' := by
  rcases cap with ⟨rfl,rfl,rfl⟩ | ⟨P,x,D,y,Q,a,W,l,r,lx,ly,_,_,fd,room,can,rt,mx,
    long,upper,turn,old,cl⟩
  · exact ⟨_,_,_,rfl,prep,.inl (GridShape.single (NoRigid.free (D:=nextRoots T one)
      (fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj))))⟩
  obtain ⟨i,pre⟩ := turn_phase (by omega) rfl rt mx turn
  have large : n*a.length ≤ (x++D++y).length + 72*a.length := by
    rw [Nat.sub_mul] at long;omega
  obtain ⟨U',M',V',eq,s,t,seam,parts⟩ :=
    grid_turn207 (by omega) rt can mx pre large upper turn
  have same : U++M++V = U'++M'++V' := old.symm.trans eq
  have org : Origin T L E R U' M' V' :=
    .inr ⟨P,x,D,y,Q,a,W,l,r,lx,ly,s,t,fd,can,rt,mx,long,upper,turn,eq,by rw [←same];exact cl⟩
  exact ⟨U',M',V',same,
    ⟨org,s.trans ((List.prefix_append _ _).trans l),t.trans ((List.suffix_append _ _).trans r),
      seam,by rw [← same];exact prep.band,by rw [← same];exact prep.cls,
      by rw [← same];exact prep.output,prep.fixed⟩,
    parts.shapeFast hn left right (l.trans la) (r.trans rb) fd rt mx ⟨i,pre.isInfix⟩ room⟩

theorem Prepared.reshape_productFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (prep :
    Prepared T one (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U M V C)
    (hn : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (cap : PreciseOrigin T (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U M V) :
    ∃ U' M' V', U++M++V = U'++M'++V' ∧ U' <+: X ∧ V' <:+ Z ∧
      Prepared T one (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U' M' V' C ∧
      GridShape211 T one X Z U' M' V' := by
  let d := T.dec k X Z
  have hx := (TailChart.fixed_strip38 (NarrowBound.get (T:=_)) (by omega) left).1
  have hz := (TailChart.fixed_strip38 (NarrowBound.get (T:=_)) (by omega) right).1
  obtain ⟨tri,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ hx hz
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [←List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨U',M',V',eq,h,shapeFast⟩ :=
    prep.reshape_gridFast hn left right cap pre suf tri.2.2.1
  exact ⟨_,_,_,eq,h.left.trans pre,h.right.trans suf,h,shapeFast⟩

end Burnside253.Paths.Hub
