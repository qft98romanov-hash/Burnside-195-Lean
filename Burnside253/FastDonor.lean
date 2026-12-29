-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastReturns

open Burnside253.Paths.Hub
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {j p : ℕ} {K H J Y S : Wd m} {z : Line (Fin m × Bool)}


theorem DonorShape.commonFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (h : DonorShape T one X Z U M V)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (free : Sec72.Free (nextRoots T one).set 10 M)
    (reader : ArmReader T one X U ∨ ArmReader T one (invRev Z) (invRev V)) :
    ∃ A B K, DonorTail.Common T one X (invRev Z) U M (invRev V) A B K := by
  rcases h with ⟨D,F,K,tri,fd,ff,l,r,red⟩ | ⟨P,x,E,y,Q,a,px,yq,mid,rt,fu,occ,parts⟩
  · exact ⟨_,_,_,DonorTail.unprepared tri fd ff l r red⟩
  have narrow : Fits (nextRoots T one).set 24 M := by
    intro b hb S sub fr
    have := Sec72.Free.bnd (nextRoots T one).rotate
      (show b ∈ (nextRoots T one).set from hb) free S sub fr
    omega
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
    ⟨H,E₃,Y,D,eq,_,qv,yd,total,loss⟩
  · exact False.elim (reader.elim (blockL (D:=[]) (by simp) grid_empty)
      (blockR (D:=[]) (by simp) grid_empty))
  · have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,cut.triD,.inl rfl⟩
    have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    exact False.elim (reader.elim (blockL cut.hL (a1.mono (by decide)))
      (blockR cut.hR (b2.mono (by decide))))
  have nil : H=[] ∧ Y=[] := by
    by_contra! bad
    have ne : H ≠ [] ∨ Y ≠ [] := by
      by_cases u : H=[]
      · exact .inr (bad u)
      exact .inl u
    rw [List.length_append,List.length_append] at total
    obtain ⟨l,r⟩ := loss.protected_ends (one:=one) px yq rt fu occ xl yl qv yd ne (by omega)
    exact reader.elim l r
  rw [nil.1,nil.2,List.nil_append,List.append_nil] at eq
  rw [nil.1,nil.2,List.nil_append] at loss
  subst M
  exact DonorTail.classify loss px yq rt fu occ xl yl small qv reader

theorem DonorShape.leftFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (h : DonorShape T one X Z U M V)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (free : Sec72.Free (nextRoots T one).set 10 M)
    (cz : (nextRoots T one).family.current z) (rd : Reads X z i j)
    (early : i < U.length) (near : U.length < i+12*z.p) (long : i+47*z.p ≤ j ∧ U.length+36*z.p < j)
    (clean : ∃ t, z.clean t ∧ t+47*z.p ≤ j ∧ U.length < t+11*z.p)
    (cost : ∀ l r, i ≤ l → r ≤ j → Geometry.Side (nextRoots T one).family X l r →
      2*r ≤ 2*l+5*z.p) : TailWitness T one X (invRev Z) U M (invRev V) z.p j := by
  obtain ⟨_,_,_,w⟩ := h.commonFast lb left right free (.inl ⟨z,i,j,cz,rd,early,near,.inl (by omega),by omega⟩)
  exact w.witness cz rd early near clean cost

theorem DonorShape.rightFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (h : DonorShape T one X Z U M V)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (free : Sec72.Free (nextRoots T one).set 10 M)
    (cz : (nextRoots T one).family.current z) (rd : Reads (invRev Z) z i j)
    (early : i < (invRev V).length) (near : (invRev V).length < i+12*z.p)
    (long : i+47*z.p ≤ j ∧ (invRev V).length+36*z.p < j)
    (clean : ∃ t, z.clean t ∧ t+47*z.p ≤ j ∧ (invRev V).length < t+11*z.p)
    (cost : ∀ l r, i ≤ l → r ≤ j → Geometry.Side (nextRoots T one).family (invRev Z) l r →
      2*r ≤ 2*l+5*z.p) : TailWitness T one (invRev Z) X (invRev V) (invRev M) U z.p j := by
  obtain ⟨_,_,_,w⟩ := h.commonFast lb left right free (.inr ⟨z,i,j,cz,rd,early,near,.inl (by omega),by omega⟩)
  exact w.mirror.witness cz rd early near clean cost

end Burnside253.Paths.Track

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
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

variable {E I B₀ : Wd m}
local notation "cv" => T.toTower.cls k

theorem TailWitness.extensionFast [NarrowBound T] (tail : TailWitness T one Z X (invRev V) (invRev M) U x₀.p r)
    (lb : 195 ≤ n) (fixed : X ∈ Decided.fixedWords T)
    (cur : (nextRoots T one).family.current x₀) (rd : Reads Z x₀ l r)
    (near : (invRev V).length < l+12*x₀.p)
    (pre : E <+: V) (pos : 0 < E.length) (fit : l+E.length ≤ V.length) :
    ∃ F B C a S I, Sec72.Free (nextRoots T one).set 10 F ∧
      X=U++F++B++C ∧ Ready T (withRoots T) (U++F) B C a S ∧
      21*a.length ≤ B.length ∧ 2*B.length ≤ (n+44)*a.length ∧
      cv (U++M)=cv (U++F++I) ∧ I++E <+: invRev (List.replicate n a).flatten ∧
      I.length+E.length+B.length+10*a.length ≤ n*a.length := by
  obtain ⟨D,F,K,fd,ff,w₁,w₂,red,cls,wide,stop⟩ := tail
  obtain ⟨A,eq⟩ := S71d.invRev_suffix_of_prefix pre
  have len := congrArg List.length eq
  simp only [List.length_append,FreeGroup.invRev_length] at len
  rw [FreeGroup.invRev_length] at near
  have sp : A++(invRev E++D++K) = invRev V++D++K := by
    rw [←eq];simp only [List.append_assoc]
  obtain ⟨b,hb,bp,fr⟩ := donor_factor cur rd (sp.symm ▸ w₁ : A++(invRev E++D++K) <+: Z)
    (by omega) (by rw [sp];exact stop)
  have short : D.length < 10*x₀.p := by
    obtain ⟨C,h⟩ := w₁
    have side : Geometry.Side (nextRoots T one).family Z (invRev V).length
        ((invRev V).length+D.length) := by
      rw [←h]
      simpa only [List.append_assoc] using side_of_free (nextRoots T one) fd (invRev V) (K++C)
    simp only [List.length_append,FreeGroup.invRev_length] at stop
    by_contra! bad
    have sub := rd.restrict (a:=V.length) (b:=V.length+D.length) (by omega)
      (Nat.le_add_right _ _) (by omega)
    have h₁ := side.bound cur sub (by rw [FreeGroup.invRev_length]) (by rw [FreeGroup.invRev_length])
    omega
  have cost : (invRev E++D).length ≤ 22*b.length := by
    rw [List.length_append,FreeGroup.invRev_length];omega
  have endp : invRev E++D <:+ invRev V++D := ⟨A,by rw [←eq,List.append_assoc]⟩
  obtain ⟨B,C,a,S,init,h,large,small,power,per⟩ := Protect.donor_ready (by omega)
    fixed w₂ red hb fr (by omega) cost endp (by rw [List.length_append,FreeGroup.invRev_length];omega)
  refine ⟨F,B,C,a,S,invRev D,ff,init,h,large,small,?_,?_,?_⟩
  · have diff := congrArg (fun x => x⁻¹) cls
    simp only [Tower.cls_append,Tower.cls_invRev,inv_inv,mul_inv_rev] at diff
    simp only [Tower.cls_append,Tower.cls_invRev,diff,mul_assoc]
  · rwa [FreeGroup.invRev_append,FreeGroup.invRev_invRev] at power
  have price := Nat.mul_le_mul_right a.length lb
  rw [Nat.add_mul] at small
  rw [FreeGroup.invRev_length]
  omega
end Burnside253.Paths.Track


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
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

variable {A₁ A₂ : Prop}

theorem Room.shoulderFast [NarrowBound T] (rm : Room (mark.sheet F.length) H' L c c' d e b b' A₁ A₂)
    (nil : (mark.sheet F.length).whole d (L-e)=0) (no : ¬A₁)
    (cut : d=c+(U.length-π)) (arm : π < U.length)
    (mid : d+M.length+e=L)
    (donor : Donor T one Z (invRev V) c' π' e H')
    (early : l < π'+(H'.lo (H'.ends e-1)-c'))
    (cur : (nextRoots T one).family.current x₀) (rd : Reads Z x₀ l r)
    (near : (invRev V).length < l+12*x₀.p)
    (tail : TailWitness T one Z X (invRev V) (invRev M) U x₀.p r)
    (lb : 195 ≤ n) (fixed : X ∈ Decided.fixedWords T)
    (word : D=U++M++V) (old : D ∈ T.Can k)
    (sl : GridSlice D R c π (L-c')) (eq : R=F++ten W++G) (hw : Primitive W)
    (hi : L-c' ≤ F.length+10*W.length) :
    AtShoulder T one X U D
      (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c)) := by
  obtain ⟨E,pre,pos,fit,lo,fin,good,start,stop⟩ := rm.bridge nil no cut arm mid donor early
  obtain ⟨A,B,C,a,S,I,free,wordX,ready,lg,up,cls,pwr,price⟩ :=
    tail.extensionFast lb fixed cur rd near pre pos fit
  obtain ⟨P₀,Q₀,R₀,corr⟩ := ready.exists_corresponding rfl
  have base : U++M++E <+: D := by
    obtain ⟨Y,h⟩ := pre
    exact ⟨Y,by rw [List.append_assoc,h,word]⟩
  exact ⟨A,a,free,B,C,S,P₀,Q₀,R₀,wordX,lg,up,ready,corr,
    Protect.residual (j:=(mark.sheet F.length).ends d) (Y:=plain R)
      ready corr old base cls pwr price sl mark hw eq hi lo fin good start stop⟩

end Burnside253.Paths.Track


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
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))


theorem receive_leftFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (suf : V <:+ Z)
    (old : D ∈ T.Can k) (extra : DonorShape T one X Z U M V)
    (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b')
    (donor : Donor T one (invRev Z) (invRev V) c' π' e H₂)
    (ne : ∀ {w : Square.Label m}, w ∈ Marks.all (nextRoots T one).family (invRev Z) →
      w.start ≤ π'+((H₂).lo ((H₂).ends e-1)-c') → (invRev V).length ≤ w.stop →
      w.line.p ≠ a.length) :
    AtShoulder T one X U D (π+((H₁).hi ((H₁).ends d)-c)) := by
  have mid := (h.positive zero).2
  obtain ⟨nil,free,west,_,_,_,choice⟩ := zero
  have no : ¬ArmReader T one X U := by
    rcases choice with ⟨_,n,_⟩|⟨_,n,_⟩
    · exact (n donor.reader).elim
    exact n
  have src : V <:+ D := ⟨U++M,h.word.symm⟩
  obtain ⟨w,l,r,cur,rd,early,near,long,clean,before,cost⟩ := donor.locate (mark:=mark.rev)
    h.reverse h.inv_eq (stream12_back h.st) (by rw [FreeGroup.invRev_length];exact h.high) h.endp' h.room.reverse.space.le (prefix_invRev_of_suffix src)
    (prefix_invRev_of_suffix suf) (fun hit lo hi => by rw [FreeGroup.invRev_length];exact ne hit lo hi)
  have tail := extra.rightFast lb left right free cur rd early near long clean cost
  exact h.room.shoulderFast (mark:=mark) nil no h.cuts.1 west mid donor before cur rd near
    tail lb left h.word old h.slice h.eq h.hw h.endp

theorem receive_rightFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (pre : U <+: X)
    (old : D ∈ T.Can k) (extra : DonorShape T one X Z U M V)
    (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b')
    (donor : Donor T one X U c π d H₁)
    (ne : ∀ {w : Square.Label m}, w ∈ Marks.all (nextRoots T one).family X →
      w.start ≤ π+((H₁).lo ((H₁).ends d-1)-c) → U.length ≤ w.stop →
      w.line.p ≠ a.length) :
    AtShoulder T one (invRev Z) (invRev V) (invRev D) (π'+((H₂).hi ((H₂).ends e)-c')) := by
  have mid := (h.positive zero).2
  obtain ⟨nil,free,_,east,_,_,choice⟩ := zero
  have no : ¬ArmReader T one (invRev Z) (invRev V) := by
    rcases choice with ⟨_,n,_⟩|⟨_,n,_⟩
    · exact n
    exact (n donor.reader).elim
  have src : U <+: D := ⟨M++V,by rw [h.word,List.append_assoc]⟩
  obtain ⟨w,l,r,cur,rd,early,near,long,clean,before,cost⟩ := donor.locate (mark:=mark)
    h.slice h.eq h.st h.low h.endp h.room.space.le src pre ne
  have tail := extra.leftFast lb left right free cur rd early near long clean cost
  have word : invRev D=invRev V++invRev M++invRev U := by
    simp only [h.word,FreeGroup.invRev_append,List.append_assoc]
  exact h.room.reverse.shoulderFast (mark:=mark.rev) (U:=invRev V) (M:=invRev M)
    (V:=invRev U) (Z:=X) (π:=π') (π':=π)
    (h.room.same.symm.trans nil) no (by rw [FreeGroup.invRev_length];exact h.cuts.2)
    (by rw [FreeGroup.invRev_length];exact east) (by rw [FreeGroup.invRev_length];omega)
    (by rw [FreeGroup.invRev_invRev];exact donor) before cur rd
    (by rw [FreeGroup.invRev_invRev];exact near)
    (by rw [FreeGroup.invRev_invRev,FreeGroup.invRev_invRev];exact tail) lb
    (fixed_rev227 (by omega) right) word (T.invRev_mem_can le_rfl old) h.reverse h.inv_eq
    (S41.primitive_invRev h.hw) h.endp'
end Spread
end Burnside253.Paths.Track


