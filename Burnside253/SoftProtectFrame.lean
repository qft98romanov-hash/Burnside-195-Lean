import Burnside253.SoftCases
import Burnside253.SoftProtectCombined
-- SPDX-License-Identifier: GPL-3.0-only

/-! A window containing exactly two complete middle marks. The split
marks at both ends determine the reverse comparison without casework
on the number of interior cuts. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
open Protect
variable {c π c' π' d e l r j t b b' : ℕ} {S H J K : Wd m}
    {mark : CyclicMark T one W a P Q i}

structure FourData (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (D U M V : Wd m) (e l r : ℕ) : Prop where
  edge : e ≤ l
  start : U.length ≤ l
  prohibit : ¬SoftFraction T M
  first : ∀ L B R, D=L++B++R → Sec72.Free (nextRoots T one).set 10 B →
    L.length ≤ l → L.length+B.length < r
  last : ∀ L B, D=L++B++V → Sec72.Free (nextRoots T one).set 10 B → r < L.length
  width : ∀ B J K b, M=B++J++K → Selection.Root T k b → FracPower b J → J.length < 12*b.length

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h

theorem two_frame (lv : LevelTwo mark X Z U M V D R F G c π c' π' d e b b') :
    let H := mark.sheet F.length
    let J := mark.rev.sheet (invRev G).length
    let u := H.ends d
    let v := J.ends e
    let l := π+(H.lo (u+1)-c)
    let r := π+(H.hi (u+1)-c)
    FourData T one D U M V (π+(H.hi u-c)) l r ∧
      c' ≤ J.lo v ∧ J.hi (v+2) ≤ R.length-c ∧ v+2 < J.size ∧
      l+(π'+(J.hi (v+2)-c'))=D.length ∧ r+(π'+(J.lo (v+2)-c'))=D.length := by
  let H := mark.sheet F.length
  let J := mark.rev.sheet (invRev G).length
  let u := H.ends d
  let v := J.ends e
  obtain ⟨count,_,arm,arm',n₁,n₂,inside,_⟩ := lv
  obtain ⟨da,db,ca,cb,idx,_⟩ := h.room.balanced ⟨n₁,n₂⟩ count
  have other := h.room.reverse.inside db.ge da.ge cb ca
    (t:=2) (by rw [←h.room.mirror.size,Nat.add_comm (J.starts e)];exact idx)
  have ind : u+3 < H.size := inside.index
  have vis : c ≤ H.lo u := inside.low
  have finish : H.hi (u+3) ≤ R.length-c' := inside.high
  have first : d < H.hi u := inside.first.2
  have last : H.lo (u+3) < R.length-e := inside.last.1
  have ind' : v+3 < J.size := other.index
  have vis' : c' ≤ J.lo v := other.low
  have finish' : J.hi (v+3) ≤ R.length-c := other.high
  have sharp : u+1+(v+2)+1 = H.size := by
    change H.starts d=u+1 at ca
    change J.starts e=v+1 at cb
    rw [ca,cb] at idx
    change u+1+(v+1)+2=H.size at idx
    omega
  obtain ⟨p,q⟩ := h.room.mirror.at_pair (u+1) (v+2) sharp
  change H.lo (u+1)+J.hi (v+2)=R.length at p
  change H.hi (u+1)+J.lo (v+2)=R.length at q
  have h0 : H.hi u ≤ H.lo (u+1) := next_cell H u
  have h1 : H.hi (u+1) ≤ H.lo (u+2) := next_cell H (u+1)
  have h2 : H.hi (u+2) ≤ H.lo (u+3) := next_cell H (u+2)
  have j0 : J.hi v ≤ J.lo (v+1) := next_cell J v
  have j1 : J.hi (v+1) ≤ J.lo (v+2) := next_cell J (v+1)
  have j2 : J.hi (v+2) ≤ J.lo (v+3) := next_cell J (v+2)
  have a0 : H.lo u ≤ H.hi u := Nat.le_add_right .. 
  have a1 : H.lo (u+1) ≤ H.hi (u+1) := Nat.le_add_right ..
  have a2 : H.lo (u+2) ≤ H.hi (u+2) := Nat.le_add_right ..
  have a3 : H.lo (u+3) ≤ H.hi (u+3) := Nat.le_add_right ..
  have b0 : J.lo v ≤ J.hi v := Nat.le_add_right ..
  have b1 : J.lo (v+1) ≤ J.hi (v+1) := Nat.le_add_right ..
  have b2 : J.lo (v+2) ≤ J.hi (v+2) := Nat.le_add_right ..
  have b3 : J.lo (v+3) ≤ J.hi (v+3) := Nat.le_add_right ..
  have fit := h.west
  have dl := h.len
  have bound := h.order
  obtain ⟨_,_,_,begin',end'⟩ := h.zone
  have l : U.length ≤ π+(H.lo (u+1)-c) := by omega
  have r : π+(H.hi (u+2)-c) ≤ U.length+M.length := by omega
  change FourData T one D U M V (π+(H.hi u-c)) (π+(H.lo (u+1)-c)) (π+(H.hi (u+1)-c)) ∧
    c' ≤ J.lo v ∧ J.hi (v+2) ≤ R.length-c ∧ v+2 < J.size ∧
    π+(H.lo (u+1)-c)+(π'+(J.hi (v+2)-c'))=D.length ∧
    π+(H.hi (u+1)-c)+(π'+(J.lo (v+2)-c'))=D.length
  refine ⟨⟨by omega,l,?_,?_,?_,?_⟩,vis',by omega,by omega,by omega,by omega⟩


  · intro fr
    exact (GridSlice.frac_piece (O:=plain D) (Y:=plain R) (j:=u+1) h.slice mark h.eq
      h.word h.hw h.endp fr (by change c ≤ H.lo (u+1);omega)
      (by change H.hi (u+2) ≤ R.length-c';omega) l).not_ge r
  · intro L B Z word free le
    exact GridSlice.free_piece (O:=plain D) (Y:=plain R) (j:=u+1) h.slice mark h.eq
      word free (by change u+1 < H.size;omega)
      (by change c ≤ H.lo (u+1);omega) (by change H.hi (u+1) ≤ R.length-c';omega) le
  · intro L B word free
    by_contra! bad
    have big := GridSlice.free_piece (O:=plain D) (Y:=plain R) (j:=u+2) h.slice mark h.eq
      word free (by change u+2 < H.size;omega)
      (by change c ≤ H.lo (u+2);omega) (by change H.hi (u+2) ≤ R.length-c';omega)
      (by change L.length ≤ π+(H.lo (u+2)-c);omega)
    change L.length+B.length < π+(H.hi (u+2)-c) at big
    rw [word,List.length_append,List.length_append] at dl
    omega
  intro B J' K z mid rt fr
  obtain ⟨w,rd⟩ := (frac_iff rt.prim (U++B) J' (K++V)).mp fr
  have eq : D=U++B++J'++(K++V) := by simp only [h.word,mid,List.append_assoc]
  rw [←eq] at rd
  have cx : (nextRoots T one).family.current (lineOf z rt.prim w) := ⟨_,rt,w,rfl⟩
  rw [mid,List.length_append,List.length_append] at dl
  rw [List.length_append] at rd
  obtain ⟨y,cy,per,read⟩ := h.slice.transfer cx rd (by omega) (by omega)
  have := h.low
  have := h.endp
  have short := stream_short (c:=12) (Stream12.short h.st) h.eq cy read (by omega) (by omega)
  change y.p=z.length at per
  omega

end Spread
end Burnside253.Paths.Track
