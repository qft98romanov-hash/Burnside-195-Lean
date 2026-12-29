-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexList
import Burnside253.VertexWitness
import Burnside253.IncomingPeriod
import Burnside253.TrackAll

/-! An interval of eighteen shifts of equal chain records gives ten
shifts of the chosen bits. Recover a conjugate tenth power directly
in the word returned by the descending choice, up to inversion. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c LocalGeometry
open FreeGroup (invRev)
open Descending (State Chain live entry)
variable {m n k N i r q K u b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {L a U : Wd m}
    {A : Chain} {S : Set (Wd m)}

namespace LongList

/-- The first of the eighteen shifts may itself be inside a longer
periodic interval. This leaves optional room at either end to compare
the local records. -/
theorem solved_at (h : LongList N O p i r L a q K u)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (v : Incoming.Valid A (n : ℤ)) (len : A.length = N)
    (lo : i ≤ b) (hi : b+17*r ≤ i+u*r)
    (same : ∀ t, b ≤ t → t+r ≤ b+18*r → entry A t = entry A (t+r)) :
    Repeat N O p (Incoming.solve A n) (b+4*r) r L a := by
  have pos := h.first
  have top := h.last
  rw [Nat.succ_mul] at top
  have first : live A b := by rw [live,len];omega
  have last : live A (b+18*r) := by rw [live,len];omega
  have bits := v.solve_ten h.gap first last same
  refine ⟨by omega,h.gap,by omega,⟨q,U,e,?_⟩,?_,?_⟩
  · exact fun j l r => h.block j (by omega) (by omega)
  · exact fun j l r => h.periods j (by omega) (by omega)
  · exact fun j l r => bits j l (by omega)

variable (h : LongList N O p i r L a q K 17)
include h

theorem solved (e : O.w = L++(List.replicate q a).flatten++U)
    (v : Incoming.Valid A (n : ℤ)) (len : A.length = N)
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r)) :
    Repeat N O p (Incoming.solve A n) (i+4*r) r L a :=
  h.solved_at e v len le_rfl le_rfl same

theorem recover (e : O.w = L++(List.replicate q a).flatten++U)
    (g : Cube T D hn N p O) (v : Incoming.Valid A (n : ℤ)) (len : A.length = N)
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r)) :
    ∃ Y, Conj (relN (setData T D).Rel (k+1)) a Y ∧
      (ten Y <:+: (g.v (Incoming.solve A n)).w ∨
       ten Y <:+: invRev (g.v (Incoming.solve A n)).w) :=
  (h.solved e v len same).recover g

theorem witness (e : O.w = L++(List.replicate q a).flatten++U)
    (g : Cube T D hn N p O) (v : Incoming.Valid A (n : ℤ)) (len : A.length = N)
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r))
    (can : (g.v (Incoming.solve A n)).w ∈ S) (inv : ∀ X, X ∈ S → invRev X ∈ S) :
    ∃ X ∈ S, ∃ Y, Conj (relN (setData T D).Rel (k+1)) a Y ∧ ten Y <:+: X := by
  obtain ⟨Y,cy,sub⟩ := h.recover e g v len same
  rcases sub with sub|sub
  · exact ⟨_,can,Y,cy,sub⟩
  · exact ⟨_,inv _ can,Y,cy,sub⟩

/-- Specialization to records of the actual cube. Validity of the
descending problem follows from the strip and the complete index. -/
theorem recorded (e : O.w = L++(List.replicate q a).flatten++U)
    {g : Cube T D hn N p O} (rec : Records g A) (lb : 229 ≤ n)
    (ix : Index (nextRoots T hn) N p O) (strip : Strip T D 84 O.w)
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r))
    (can : (g.v (Incoming.solve A n)).w ∈ S) (inv : ∀ X, X ∈ S → invRev X ∈ S) :
    ∃ X ∈ S, ∃ Y, Conj (relN (setData T D).Rel (k+1)) a Y ∧ ten Y <:+: X :=
  h.witness e g (rec.sheet lb strip ix.coverage).valid rec.length same can inv

end LongList

/-- The period field and the all-zero width are already known. For each
pair of sites only the other seven patches and the tie rule remain. -/
theorem LongList.same_entry (h : LongList N O p i r L a q K u)
    {g : Cube T D hn N p O} (rec : Records g A) {j : ℕ}
    (lo : i ≤ j) (hi : j ≤ i+u*r)
    (patches : ∀ l b d : Bool, l = true ∨ b = true ∨ d = true →
      g.w (Cube.patch j l b d) j = g.w (Cube.patch (j+r) l b d) (j+r))
    (tags : (entry A j).tag = (entry A (j+r)).tag)
    (tie : (entry A j).tie = (entry A (j+r)).tie) :
    entry A j = entry A (j+r) := by
  have top : (u+1)*r = u*r+r := Nat.succ_mul u r
  have left := rec.isOn.mpr (h.valid lo (by omega))
  have right := rec.isOn.mpr (h.valid (j:=j+r) (by omega) (by omega))
  have period : (entry A j).p = (entry A (j+r)).p := by
    rw [rec.period _ left,rec.period _ right,h.periods j lo hi]
  have table : (entry A j).F = (entry A (j+r)).F := by
    funext l b d
    rw [rec.reading _ left,rec.reading _ right]
    by_cases active : l = true ∨ b = true ∨ d = true
    · rw [patches l b d active]
    have : l = false ∧ b = false ∧ d = false := by simpa using active
    obtain ⟨rfl,rfl,rfl⟩ := this
    rw [Cube.base_patch,Cube.base_patch,Cube.w,Cube.w,g.start,h.widths _ lo hi]
  have ext {x y : Descending.Entry} (hp : x.p = y.p) (hf : x.F = y.F) (ht : x.tie = y.tie) (hg : x.tag = y.tag) (hb : x.bonus = y.bonus) :
      x = y := by
    cases x; cases y
    simp only at hp hf ht hg hb
    congr
  exact ext period table tie tags ((rec.boost _ left).trans (rec.boost _ right).symm)

end Burnside253.Paths.Track
