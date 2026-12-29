-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawDonor

/-! A full cell rotated to the end of the inherited arm.  We use
the suffix of the actual word U as the invariant under changing the
cyclic phase.  Coordinates of the two copies may be different. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Windows.Terminal (back)
variable {m n k i j s t c π c' π' d e b b' L : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {a W P Q F G X Z U M V R D : Wd m} {H : Grid}
    {mark : CyclicMark T one W a P Q i}
    {u : Square.Label m}

/-- The part up to the inherited cut, with at least two whole
cells and a final split strictly through the following cell. -/
structure DonorSlice (mark : CyclicMark T one W a P Q i)
    (U R F G : Wd m) (c π d : ℕ) : Prop where
  sl : GridSlice U R c π d
  eq : R = F++ten W++G
  hw : Primitive W
  lo : F.length ≤ c
  hi : d ≤ F.length+10*W.length
  fit : U.length = π+(d-c)
  two : 2 ≤ (mark.sheet F.length).whole c d
  split : (mark.sheet F.length).lo ((mark.sheet F.length).ends d) < d ∧
    d < (mark.sheet F.length).hi ((mark.sheet F.length).ends d)

namespace DonorSlice
variable (h : DonorSlice mark U R F G c π d)
include h
local notation "H₀" => mark.sheet F.length

theorem intervals :
    let t := (H₀).ends d-1
    c ≤ (H₀).lo t ∧ (H₀).lo t+W.length < d ∧
      d < (H₀).lo t + W.length + P.length := by
  have two := h.two
  unfold Grid.whole at two
  let j := (H₀).ends d-1
  have more : (H₀).ends d = j+1 := by unfold j;omega
  have first := ((H₀).contains_iff (i:=j) (a:=c) (b:=d)).mpr ⟨by omega,by omega⟩
  have shift : (H₀).lo ((H₀).ends d) = (H₀).lo j+W.length := by
    rw [more]
    change F.length+i+(j+1)*W.length=F.length+i+j*W.length+W.length
    rw [Nat.succ_mul]; omega
  have sp := h.split
  rw [Grid.hi,shift] at sp
  exact ⟨first.2.1,sp⟩

/-- The old prefix and the actual tenfold output agree on the arm. -/
theorem letter (lo : c ≤ j) (hi : j+t < d) :
    U[π+(j-c)+t]? = pw W (t+(j-F.length)) := by
  have := h.lo
  have := h.hi
  rw [Nat.add_assoc,h.sl.copy _ (by omega),h.eq,
    show c+(j-c+t)=F.length+(t+(j-F.length)) by omega,
    at_middle _ _ _ (by rw [ten,length_flatten_replicate];omega),
    ten,Sec72.getElem?_pow (by omega)]

theorem last_rotation : W.rotate (d-W.length-F.length) <:+ U := by
  obtain ⟨lo,wide,_⟩ := h.intervals
  have fit := h.fit
  have text : U.drop (U.length-W.length) = W.rotate (d-W.length-F.length) := by
    apply List.ext_getElem?
    intro t
    by_cases lt : t < W.length
    · rw [List.getElem?_drop,
        show U.length-W.length = π+(d-W.length-c) by omega,
        h.letter (j:=d-W.length) (by omega) (by omega),
        ←pw_of_lt (w:=W.rotate _) (i:=t) (by rw [List.length_rotate];omega),Sec72.pw_rotate]
    rw [List.getElem?_eq_none (by rw [List.length_drop];omega),
      List.getElem?_eq_none (by rw [List.length_rotate];omega)]
  rw [←text]
  exact List.drop_suffix _ _

/-- A grid with whole-period cells cannot have the cell itself as
the suffix at a strictly internal cut. -/
theorem not_last (nil : Q=[]) : ¬P <:+ U := by
  intro suffixP
  have size : W.length=P.length := by simpa [nil] using mark.length_eq
  have same : W.rotate i = W.rotate (d-W.length-F.length) := by
    obtain ⟨A,ea⟩ := List.suffix_of_suffix_length_le suffixP h.last_rotation
      (by rw [List.length_rotate,size])
    have len := congrArg List.length ea
    rw [List.length_append,List.length_rotate,size] at len
    have empty := List.length_eq_zero_iff.mp (show A.length = 0 by omega)
    rw [mark.word,nil,List.append_nil,←ea,empty,List.nil_append]
  let j := (H₀).ends d-1
  obtain ⟨lo,wide,endp⟩ := h.intervals
  let δ := d-((H₀).lo j+W.length)
  change (H₀).lo j+W.length < d at wide
  change d < (H₀).lo j+W.length+P.length at endp
  apply h.hw.minimal_period_shift i δ (by unfold δ;omega) (by unfold δ;omega)
  intro t
  have pwEq := congrArg (fun w : Wd m => pw w t) same
  change pw (W.rotate i) t = pw (W.rotate (d-W.length-F.length)) t at pwEq
  have loc : (H₀).lo j = F.length+i+j*W.length := rfl
  rw [Sec72.pw_rotate,Sec72.pw_rotate,
    show t+(d-W.length-F.length)=i+(t+δ)+j*W.length by unfold δ;omega,
    periodic_add_mul (pw_add_length W),Nat.add_comm t i] at pwEq
  exact pwEq.symm

end DonorSlice

end Burnside253.Paths.Track
