-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ReflectCoord
import Burnside253.HubRecognition

/-! # The decision at a single head of a reflected word

The test at the zero state uses a fixed false bit at every larger
neighbour. Ordinary queries commute with reflection for every counter.
Only a tied minimum needs the reflected priority rule. -/

namespace Burnside253.Incoming
open Descending
open Paths (zero)
variable {A B : Chain} {f : ℕ → ℕ} {n : ℤ} {i : ℕ}

theorem mirror_allow_zero (h : Mirror B A f zero true) (hi : live A i) (n : ℤ) (d : Bool) :
    allow A n zero i d = allow B n zero (f i) (!d) := by
  funext b
  have quiet : silent A i d ↔ silent B (f i) (!d) := h.silent_iff hi d
  have ord : f (next i d) = next (f i) (!d) := h.order i hi d
  rw [allow_zero,allow_zero,← ord,h.periods,h.periods]
  simp only [quiet]
  split
  · rfl
  split
  · rfl
  exact mirror_request h _ _ _ _ _

theorem mirror_optimal_zero (h : Mirror B A f zero true) (hi : live A i) (n : ℤ) (s : Bool) :
    optimal (site A i true) (allow A n zero i false) (allow A n zero i true) s ↔
    optimal (site B (f i) true) (allow B n zero (f i) false) (allow B n zero (f i) true) s := by
  have table (l z r : Bool) :
      (site A i true).F l z r = (site B (f i) true).F r z l := h.words i hi true l z r
  rw [mirror_allow_zero h hi,mirror_allow_zero h hi n true]
  simp only [optimal,table,Bool.not_true,Bool.not_false]
  constructor
  · rintro ⟨l,r,hl,hr,best⟩
    exact ⟨r,l,hr,hl,fun u hu v hv b => best v hv u hu b⟩
  · rintro ⟨l,r,hl,hr,best⟩
    exact ⟨r,l,hr,hl,fun u hu v hv b => best v hv u hu b⟩

theorem mirror_pay_optimal_zero (h : Mirror B A f zero true) (hi : live A i) (n : ℤ) (s : Bool) :
    optimal (paySite A i true) (allow A n zero i false) (allow A n zero i true) s ↔
    optimal (paySite B (f i) true) (allow B n zero (f i) false) (allow B n zero (f i) true) s := by
  have table (l z r : Bool) :
      (paySite A i true).F l z r = (paySite B (f i) true).F r z l := by
    have e : (paySite A i true).F l z r = (paySite B (f i) false).F l z r :=
      h.pay_words hi true l z r
    exact e.trans (pay_flip B (f i) false l z r)
  rw [mirror_allow_zero h hi,mirror_allow_zero h hi n true]
  simp only [optimal,table,Bool.not_true,Bool.not_false]
  constructor
  · rintro ⟨l,r,hl,hr,best⟩
    exact ⟨r,l,hr,hl,fun u hu v hv b => best v hv u hu b⟩
  · rintro ⟨l,r,hl,hr,best⟩
    exact ⟨r,l,hr,hl,fun u hu v hv b => best v hv u hu b⟩

theorem Valid.basis_optimal (h : Valid A n) (x : State) :
    optimal (site A i true) (allow A n x i false) (allow A n x i true) (basis A i
      (allow A n x i false) (allow A n x i true)) := by
  let L := allow A n x i false
  let R := allow A n x i true
  obtain ⟨l,r,p⟩ := pick_minimum (site A i true) (L:=L) (R:=R)
    (h.nonempty _ _ _) (h.nonempty _ _ _) ((entry A i).tie L R)
  exact ⟨l,r,p.left,p.right,p.low⟩

theorem mirror_basis_zero (h : Mirror B A f zero true) (ha : Valid A n) (hb : Valid B n)
    (tie : Tie B A f zero true) (hi : live A i) :
    basis B (f i) (allow B n zero (f i) false) (allow B n zero (f i) true) =
      basis A i (allow A n zero i false) (allow A n zero i true) := by
  have eq := mirror_optimal_zero h hi n
  have yes := ha.basis_optimal (i:=i) zero
  have alt := (eq _).mpr (hb.basis_optimal (i:=f i) zero)
  by_contra no
  have both (s : Bool) : optimal (site A i true) (allow A n zero i false)
      (allow A n zero i true) s := by
    have choose : s = basis A i (allow A n zero i false) (allow A n zero i true) ∨
        s = basis B (f i) (allow B n zero (f i) false) (allow B n zero (f i) true) := by
      revert no
      generalize basis A i (allow A n zero i false) (allow A n zero i true) = a
      generalize basis B (f i) (allow B n zero (f i) false) (allow B n zero (f i) true) = b
      cases a <;> cases b <;> cases s <;> decide
    exact choose.elim (fun e => e.symm ▸ yes) (fun e => e.symm ▸ alt)
  have both' := fun s => (eq s).mp (both s)
  have t := tie i hi _ _ both
  simp only [Mirror.mask,zero,ite_self,swap_none,↓reduceIte] at t
  have e : (entry A i).tie (allow A n Paths.zero i false) (allow A n Paths.zero i true) =
      (entry B (f i)).tie (allow B n Paths.zero (f i) false) (allow B n Paths.zero (f i) true) := by
    have l : allow A n zero i false = allow B n zero (f i) true := mirror_allow_zero h hi n false
    have r : allow A n zero i true = allow B n zero (f i) false := mirror_allow_zero h hi n true
    rw [← r,← l]
    exact t
  apply no
  simp only [basis,pick,both,both',e,↓reduceIte]

theorem mirror_step_zero (h : Mirror B A f zero true) (ha : Valid A n) (hb : Valid B n)
    (tie : Tie B A f zero true) (hi : live A i) :
    step B n zero (f i) = step A n zero i := by
  have hj := (h.places i).mp hi
  have fav := mirror_basis_zero h ha hb tie hi
  simp only [step,hj,hi,↓reduceIte,fav,pick,mirror_pay_optimal_zero h hi]

end Burnside253.Incoming

namespace Burnside253.Paths.Track.Records
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (Chain live entry)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {A B : Chain} {code : Wd m → ℕ}
    {g : Cube T D hn N p O}

/-- Pointwise, with no hypothesis on the decisions at other sites. -/
theorem reflect_step {f : Cube T D hn N q Y} (h : Records g A) (hf : Records f B)
    (base : Reflected N p q O Y)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) (hi : On N i) :
    Incoming.step B n zero (N+1-i) = Incoming.step A n zero i := by
  have geo : ∀ j, On N j → ReflectedAt g f j (N+1-j) :=
    fun _ hj => g.reflected_at f base hj
  exact Incoming.mirror_step_zero (h.reflect_mirror hf geo) h.force_valid hf.force_valid
    (h.reflect_tie hf geo tg tf) (h.isOn.mpr hi)

end Burnside253.Paths.Track.Records
