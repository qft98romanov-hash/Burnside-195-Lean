-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorPhaseBase

/-! Equality of periods rules out a blocker after the last complete
mark.  Its length is therefore one full copy of W.  Move this copy
until its end is the inherited cut, still inside the donor reading. -/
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


namespace DonorSlice
variable (h : DonorSlice mark U R F G c π d)
    (pre : U <+: X)
    (hit : u ∈ Marks.all (nextRoots T one).family X)
    (early : u.start ≤ π+((mark.sheet F.length).lo ((mark.sheet F.length).ends d-1)-c))
    (late : U.length ≤ u.stop)
include h pre hit early late

/-- The donor reads all letters of the previous full rotation,
including the first letter following the mark if such a letter exists. -/
theorem read_rotation :
    ∃ y : Line (Fin m × Bool), y.p = u.line.p ∧
      ∀ t, t < W.length → (W.rotate i)[t]? = some (y.letter t) := by
  let j := (mark.sheet F.length).ends d-1
  let l := (mark.sheet F.length).lo j
  have loc : l = F.length+i+j*W.length := rfl
  obtain ⟨lo,wide,_⟩ := h.intervals
  change c ≤ l at lo
  change l+W.length < d at wide
  change u.start ≤ π+(l-c) at early
  have data := Marks.mem_iff.mp hit
  obtain ⟨y,_,per,aligned⟩ := (nextRoots T one).translate data.current (π+(l-c)) 0
  refine ⟨y,per,?_⟩
  intro t ht
  have := h.fit
  have inU : π+(l-c)+t < U.length := by omega
  have lit : U[π+(l-c)+t]? = X[π+(l-c)+t]? := by
    obtain ⟨K,e⟩ := pre
    rw [←e,List.getElem?_append_left inU]
  have read := data.run.at_pos (π+(l-c)+t) (by omega) (by omega)
  rw [←lit,h.letter lo (by omega),show t+(l-F.length)=t+i+j*W.length by omega,
    periodic_add_mul (pw_add_length W),←Sec72.pw_rotate,
    pw_of_lt (show t < (W.rotate i).length by rwa [List.length_rotate]),Nat.add_assoc] at read
  rw [←Nat.zero_add t,aligned,zero_add]
  rwa [←Nat.add_assoc] at read

/-- With equal periods the two lines coincide. If the cyclic
remainder were nonempty, maximality would fail at its first letter. -/
theorem no_blocker (per : u.line.p = a.length) : Q=[] := by
  obtain ⟨y,py,text⟩ := h.read_rotation pre hit early late
  have pa := (nextRoots T one).primitive _ mark.root
  obtain ⟨r,rd⟩ := mark.power.letters
  let v := lineOf a pa r
  have len := mark.length_eq
  have eq : y = v := by
    apply Geometry.eq_of_one (s:=0) (n:=P.length) _ (py.trans per)
      (by have := mark.start;omega)
    intro t _ ht
    have e := text t (by omega)
    rw [mark.word,List.getElem?_append_left (by omega),rd _ (by omega),←lineOf_pw pa] at e
    exact (Option.some.inj e).symm
  rw [eq] at text
  cases ne : Q with
  | nil => rfl
  | cons x K =>
    apply False.elim
    apply mark.right _ _ ne
    apply fracPower_of_letters pa.length_pos (ρ:=r)
    intro t lt
    rw [ne,List.length_cons] at len
    have read := text t (by rw [List.length_append,List.length_singleton] at lt;omega)
    unfold v at read
    rw [lineOf_pw,mark.word,ne,←List.singleton_append,←List.append_assoc,
      List.getElem?_append_left lt] at read
    exact read

/-- The final rotation is read by a selected root of the donor's
period. This step does not require the periods to be equal. -/
theorem read_suffix :
    ∃ v ∈ (nextRoots T one).set, v.length=u.line.p ∧
      FracPower v (W.rotate (d-W.length-F.length)) := by
  obtain ⟨lo,wide,_⟩ := h.intervals
  have fit := h.fit
  let B := W.rotate (d-W.length-F.length)
  have sz : B.length=W.length := List.length_rotate _ _
  obtain ⟨A,eq⟩ := h.last_rotation
  have len : A.length+W.length=U.length := by
    have := congrArg List.length eq
    rwa [List.length_append,List.length_rotate] at this
  obtain ⟨K,eq'⟩ := pre
  have word : X=A++B++K := by rw [←eq',←eq]
  have data := Marks.mem_iff.mp hit
  obtain ⟨v,hv,r,line⟩ := data.current
  refine ⟨v,hv,by rw [line];rfl,?_⟩
  apply (frac_iff ((nextRoots T one).primitive _ hv) A B K).mpr
  refine ⟨r,?_⟩
  rw [←word,←line]
  exact data.run.restrict (by omega) (by omega) (by omega)

theorem resample (per : u.line.p=a.length) :
    ∃ v B j, CyclicMark T one W v B [] j ∧ B <:+ U ∧ v.length=u.line.p := by
  have nil := h.no_blocker pre hit early late per
  have size : W.length=P.length := by simpa [nil] using mark.length_eq
  obtain ⟨v,hv,period,fr⟩ := h.read_suffix pre hit early late
  refine ⟨v,_,(d-W.length-F.length)%W.length,?_,h.last_rotation,period⟩
  exact ⟨hv,Nat.mod_lt _ h.hw.length_pos,by rw [List.rotate_mod,List.append_nil],fr,
    by rw [List.length_rotate,size,period,per];exact mark.start,
    by rw [List.length_rotate,size,period,per];exact mark.stop,
    by simp,by simp⟩
end DonorSlice

end Burnside253.Paths.Track
