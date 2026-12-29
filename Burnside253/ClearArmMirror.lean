-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearArmAuto
import Burnside253.ClearTrim

/-! Read the common-suffix arm in the forward coordinates of the
output word. This allows both arms to use the very same grid. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N i j s c w l r a b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z : Wd m}

theorem armMark.rev (mark : armMark (nextRoots T one) Z l r a b) (fit : r ≤ Z.length) :
    armMark (nextRoots T one) (invRev Z) (Z.length-r) (Z.length-l) (Z.length-b) (Z.length-a) := by
  obtain ⟨lo,lt,hi,y,cy,long,rd⟩ := mark
  obtain ⟨z,cz,pz,rz⟩ := reverse_read cy rd
  refine ⟨by omega,by omega,by omega,z,cz,?_,rz⟩
  intro late early
  obtain ⟨q,mq,sq,tq⟩ := long (by omega) (by omega)
  obtain ⟨v,mv,l1,l2,_⟩ := Marks.exists_mirror (nextRoots_ctx T (withRoots T) one rfl) (Marks.next_closed T one) mq
  exact ⟨v,mv,by omega,by omega⟩


theorem reverse_pair (bound : r ≤ Z.length) (pair :
    PairClear (nextRoots T one) (invRev Z) (Z.length-r) (Z.length-l)
      (armMark (nextRoots T one) (invRev Z) (Z.length-r) (Z.length-l))) :
    PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
  intro x y a b cx cy lo mid hi rx ry
  obtain ⟨u,cu,pu,ru⟩ := reverse_read cy ry
  obtain ⟨v,cv,pv,rv⟩ := reverse_read cx rx
  rw [show Z.length-b = Z.length-(b+10*y.p)+10*u.p by omega] at ru
  rw [show Z.length-a = Z.length-(a+10*x.p)+10*v.p by omega] at rv
  obtain ⟨M,N,mk,lM,rN⟩ := pair _ _ _ _ cu cv (by omega) (by omega) (by omega) ru rv
  have mark := mk.rev (by rw [FreeGroup.invRev_length];omega)
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,
    show Z.length-(Z.length-l)=l by omega,show Z.length-(Z.length-r)=r by omega] at mark
  have pos := x.pos
  have pos' := y.pos
  exact ⟨_,_,mark,by omega,by omega⟩


theorem Records.copy_right [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : X ∈ Decided.fixedWords T) (suf : V <:+ X) (src : V <:+ O.w)
    (on : i ∈ active N (Incoming.solve A n)) (late : s+(r-l) ≤ (O.s i).stop)
    (fits : O.w.length-V.length ≤ s) (bound : r ≤ Z.length)
    (same : ∀ j, j < r-l → Z[l+j]? = O.w[s+j]?)
    (stream : Stream53 T one W) (eq : Z = F++ten W++G)
    (low : F.length ≤ l) (high : r ≤ F.length+10*W.length) :
    ArmWords (nextRoots T one) Z l r 52 (armMark (nextRoots T one) Z l r) ∧
      PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
  obtain ⟨q,H,C,f,iy,hf,tf,base,on'⟩ := h.reverse_active ix tg lb on
  have oi := (mem_active.mp on).1
  have endp := (g.pin_start.bar _ oi).bound
  have pair : PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
    apply reverse_pair bound
    apply hf.copy_pair (s:=O.w.length-(s+(r-l))) iy tf (fixed_rev146 lb fixed)
      (prefix_invRev_of_suffix suf) (by rw [base.word];exact prefix_invRev_of_suffix src) on'
      (by rw [base.start oi];omega) (by rw [FreeGroup.invRev_length];omega)
      (by rw [FreeGroup.invRev_length];omega)
    intro t ht
    rw [base.word]
    unfold invRev
    rw [List.getElem?_reverse (by rw [List.length_map];omega),
      List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
      List.length_map,List.length_map,
      show Z.length-1-(Z.length-r+t) = l+(r-l-1-t) by omega,
      show O.w.length-1-(O.w.length-(s+(r-l))+t) = s+(r-l-1-t) by omega,
      same _ (by omega)]
  refine ⟨⟨?_,?_,pair.adjacent,fun _ _ mark => mark.2.1⟩,pair⟩
  · rintro L R ⟨hl,_,hr,z,cz,long,rd⟩ _ _
    rw [Nat.max_eq_right hl,Nat.min_eq_right hr]
    refine ⟨z,cz,?_,rd⟩
    intro late early
    obtain ⟨q,mq,sq,tq⟩ := long late early
    exact (stream.2 eq q mq (by omega) (by omega)).elim
  exact fun _ cy _ _ lo hi rd => stream_short stream.1 eq cy rd (low.trans lo) (hi.trans high)

end Burnside253.Paths.Track

