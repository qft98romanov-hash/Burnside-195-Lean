-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.UnitSlice
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


open Descending (State)
variable {x : State}

open Descending (silent)
namespace Contact
variable (ct : Contact g l x) (h : Records g A) (hl : Records l C)
include ct h hl

variable (il : Index (nextRoots T one) K v Y)
    (per : Incoming.Repeated C t u 1)
    (ss : UnitSlice T Y v K F.length W.length C t u)
    {a' b' : Bool}

include il ss per in
theorem unit_pin [Stable T] (ix : Index (nextRoots T one) N p O) (miss : Missing N K (g.v x) Y j)
    (low : t+2 ≤ j) (high : j+2 ≤ u)
    (small : l.w (Cube.patch j a' false b') j < 51*v j)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (mch : MatchSites N K (g.v x) Y i c) (bit : x i=true)
    (near : j = c-1 ∨ j = c+1) (late : t+2 ≤ c) (early : c+2 ≤ u) :
    g.w (Cube.patch i false true false) i < 73*p i := by
  have on (y : ℕ) (a : t ≤ y) (b : y ≤ u) := (ss.range y ⟨a,b⟩).1
  have live' := hl.isOn.mpr miss.1
  have pos := miss.1.1
  have short : (entry C j).F a' false b' < 51*((entry C j).p:ℤ) := by
    rw [hl.reading _ live',hl.period _ live']
    exact_mod_cast small
  have before := on (c-1) (by omega) (by omega)
  have after := on (c+1) (by omega) (by omega)
  have pl := (ss.move (c-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel mch.2.1.1] at pl
  have pr := (ss.move c (by omega) (by omega)).2.2.symm
  obtain ⟨left,right⟩ := ct.no_intrusion h hl il pl pr ix mch before after
    (per.one_loud loud (by omega) (by omega)) (per.one_loud loud (by omega) (by omega))
  obtain ⟨a,b,pin⟩ := ct.restore_cell il h hl mch bit before after pl pr left right
    (by rcases near with rfl|rfl;exact .inl miss;exact .inr miss)
  rw [per.one_entry (j:=c) (by omega) (by omega),
    ←per.one_entry (j:=j) (by omega) (by omega)] at pin
  have before' := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel pos] at before'
  have row := hl.equal_row live' before' (per.per _ (by omega) (by omega)) a false b a' b'
  have eqp : (entry C j).p=p i := by
    rw [per.one_entry (j:=j) (by omega) (by omega),←per.one_entry (j:=c) (by omega) (by omega),
      hl.period _ (hl.isOn.mpr mch.2.1),mch.period (g.valid x).toOrdered l.pin_start ct.word]
  omega

end Contact
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


open Descending (State)
variable {x : State}

set_option maxHeartbeats 1200000 in
theorem Contact.cush_free [Stable T] (ct : Contact g l x)
    (h : Records g A) (ix : Index (nextRoots T one) N p O) (il : Index (nextRoots T one) K v Y)
    (hc : Records l C) (per : Incoming.Repeated C t u 1)
    (lb : 195 ≤ n) (ss : UnitSlice T Y v K F.length G.length C t u)
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (len : t+7 ≤ u) (late : t+2 ≤ j) (early : j+2 ≤ u)
    (narrow : ∀ i c, MatchSites N K (g.v x) Y i c → t+2 ≤ c → c+2 ≤ u →
      (j = c-1 ∨ j = c+1) → (O.s i).width < 102*p i)
    (miss : Missing N K (g.v x) Y j)
    (free : (g.fee x K Y j).card = 0) :
    ∃ i c, MatchSites N K (g.v x) Y i c ∧ x i = true ∧
      (∀ a b, (Missing N K (g.v x) Y (c-1) → a=false) →
        (Missing N K (g.v x) Y (c+1) → b=false) →
        (entry C c).F a false b ≤ 62*(v c:ℤ)) ∧
      ((c=t+1 ∧ j=t+2 ∧
        (∀ (_ : On N (i+1)), x (i+1) = true → (Y.s j).start < ((g.v x).s (i+1)).start)) ∨
       (c+1=u ∧ j+2=u ∧
        (∀ (_ : On N (i-1)), x (i-1) = true → ((g.v x).s (i-1)).start < (Y.s j).start))) := by
  obtain ⟨a,gap⟩ := (g.valid x).toOrdered.gap (M:=Y.s j)
    (fun i hi e => miss.2 i ⟨hi,miss.1,e⟩)
  have site : InCut N K (g.v x) Y a j := ⟨miss.1,gap⟩
  have hl := ((ss.range (j-1)) ⟨by omega,by omega⟩).1
  have hr := ((ss.range (j+1)) ⟨by omega,by omega⟩).1
  obtain ⟨low,high⟩ := ct.free_bounds il site hl hr free
  obtain ⟨b,d,yes,left,right,small⟩ := ct.free_turn il Stable.mix ix site (core _ (by omega) (by omega)) hl hr free
  obtain ⟨_,wl,pl⟩ := ss.move (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at wl pl
  obtain ⟨_,wr,pr⟩ := ss.move j (by omega) (by omega)
  have loss := (l.equal_patch miss.1 hl hr pl pr.symm b false d).1
  have orig : l.w (Cube.patch j false false false) j = (Y.s j).width := by
    rw [Cube.base_patch,Cube.w,l.start]
  rw [orig] at loss
  have above (i : ℕ) (mch : MatchSites N K (g.v x) Y i (j-1))
      (k : ℕ) (act : k ∈ active N x) (le : k ≤ a) : k ≤ i := by
    by_contra! lt
    have later := (g.valid x).lt _ _ mch.1 (mem_active.mp act).1 lt
    rw [mch.2.2] at later
    exact later.not_ge (low _ act le)
  have below (i : ℕ) (mch : MatchSites N K (g.v x) Y i (j+1))
      (k : ℕ) (act : k ∈ active N x) (gt : a < k) : i ≤ k := by
    by_contra! lt
    have later := (g.valid x).lt _ _ (mem_active.mp act).1 mch.1 lt
    rw [mch.2.2] at later
    exact later.not_ge (high _ act gt)
  have far (i c : ℕ) (mch : MatchSites N K (g.v x) Y i c) (bit : x i = true)
      (near : j = c-1 ∨ j = c+1) (lo : t+2 ≤ c) (hi : c+2 ≤ u) : False := by
    have forced := narrow _ _ mch lo hi near
    have bound := Nat.mul_le_mul_right (p i) lb
    by_cases loud : ∃ d, t < d ∧ d+1 < u ∧ ¬ Descending.silent C d true
    swap
    · push Not at loud
      have live' := hc.isOn.mpr miss.1
      have pos := miss.1.1
      have prev := Incoming.silent_reversed (hc.isOn.mpr hl)
        (by rw [Nat.sub_add_cancel pos];exact live')
      rw [Nat.sub_add_cancel pos] at prev
      have left0 := hc.force_valid.toGood.quiet live' (prev.mpr (loud _ (by omega) (by omega)))
        d false b false
      have right0 := hc.force_valid.toGood.quiet live' (loud j (by omega) (by omega))
        false false d false
      simp only [Descending.site,Bool.false_eq_true,↓reduceIte] at left0 right0
      have eq := left0.trans right0
      rw [hc.reading _ live',hc.reading _ live'] at eq
      have flat : (Y.s j).width < 51*v j := by
        rw [←orig,←Int.ofNat_inj.mp eq]
        exact small
      obtain ⟨span,period⟩ := mch.span_period (g.valid _).toOrdered l.pin_start ct.word
      have eqc : c = j-1 ∨ c = j+1 := by omega
      have sh : g.w x i < 51*p i := by
        unfold Cube.w
        rw [span,period]
        rcases eqc with rfl|rfl <;> omega
      have mem := Cube.mem_shortActive.mpr ⟨⟨mch.1,bit⟩,sh⟩
      have safe : g.w (Function.update x (i-1) false) i = g.w x i ∨
          g.w (Function.update x (i+1) false) i = g.w x i := by
        rcases eqc with rfl|rfl
        · apply Or.inr
          apply ct.left_protected il site mch.1 _ (above i mch)
          by_contra! gt
          have := gap.right i mch.1 gt
          rw [mch.2.2] at this
          exact this.not_ge ((il.le_start hl miss.1).mp (by omega))
        apply Or.inl
        apply ct.right_protected il site mch.1 _ (below i mch)
        by_contra! le
        have := gap.left i mch.1 le
        rw [mch.2.2] at this
        exact this.not_ge ((il.le_start miss.1 hr).mp (by omega))
      have tiny : g.w x i < 51*p i := by
        unfold Cube.w
        rw [span,period]
        rcases eqc with rfl|rfl <;> omega
      have := (g.endpoint_estimate mem safe).2.1
      omega
    have oldSmall : l.w (Cube.patch j b false d) j < 51*v j := by omega
    have pin := ct.unit_pin h hc il per ss ix miss late early oldSmall loud mch bit near lo hi
    have sum : n*p i+2 ≤ (O.s i).width + g.w (Cube.patch i false true false) i + 20*p i :=
      ((g.pin_step mch.1).side.cost g.rules.selected).1
    have := Nat.mul_le_mul_right (p i) lb
    have := narrow _ _ mch lo hi near
    omega
  have bl (hb : b = true) : j = t+2 := by
    obtain ⟨i,mch,bit⟩ := left.mp hb
    by_contra! ne
    exact far _ _ mch bit (.inr (by omega)) (by omega) (by omega)
  have br (hd : d = true) : j+2 = u := by
    obtain ⟨i,mch,bit⟩ := right.mp hd
    by_contra! ne
    exact far _ _ mch bit (.inl (by omega)) (by omega) (by omega)

  rcases yes with on|on
  · have loc := bl on
    have off : d = false := Bool.eq_false_iff.mpr (fun h => by have := br h;omega)
    obtain ⟨i,h,bit⟩ := left.mp on
    simp only [on,off,Bool.false_eq_true,↓reduceIte] at loss small
    refine ⟨i,j-1,h,bit,?_,.inl ⟨by omega,loc,?_⟩⟩
    · intro z w _ az
      rw [az (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)])]
      cases z
      · rw [hc.reading _ (hc.isOn.mpr hl),Cube.base_patch,Cube.w,l.start]
        omega
      rw [←per.eq (j-1) (by omega) (by omega),Nat.sub_add_cancel (by omega : 1 ≤ j),
        hc.reading _ (hc.isOn.mpr miss.1)]
      omega
    intro hi act
    apply gap.right _ hi
    by_contra! le
    have := above _ h _ (mem_active.mpr ⟨hi,act⟩) le
    omega
  · have loc := br on
    have off : b = false := Bool.eq_false_iff.mpr (fun h => by have := bl h;omega)
    obtain ⟨i,h,bit⟩ := right.mp on
    simp only [on,off,Bool.false_eq_true,↓reduceIte] at loss small
    refine ⟨i,j+1,h,bit,?_,.inr ⟨by omega,loc,?_⟩⟩
    · intro z w az _
      rw [az (by simpa using miss)]
      cases w
      · rw [hc.reading _ (hc.isOn.mpr hr),Cube.base_patch,Cube.w,l.start]
        omega
      rw [per.eq j (by omega) (by omega),hc.reading _ (hc.isOn.mpr miss.1)]
      omega
    intro hi act
    apply gap.left _ hi
    by_contra! gt
    have := below _ h _ (mem_active.mpr ⟨hi,act⟩) gt
    omega

end Burnside253.Paths.Track
