-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportPriorityPhase

/-! Exact variation of a cut under changes to the left. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry
open Descending (State Chain SetB swap entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x y : State}
    (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)
local notation "cv" => T.toTower.cls k

theorem depth_eq (hi : On N i) {P : Wd m} (pre : P <+: (g.v x).w)
    (cls : cv P = g.corr x i * cv (O.pre i) * cv (offset (O.phase p i) (x i))) :
    g.depth x i = P.length - ((g.v x).s i).start := by
  rw [depth,dite_eq_left hi]
  have spec := (g.retained11 x hi).choose_spec
  have other := spec.1.prefix
  congr 1
  apply canonical_simple T le_rfl (g.valid x).can _ _ other.length_le pre.length_le
  rw [← List.prefix_iff_eq_take.mp other,← List.prefix_iff_eq_take.mp pre]
  exact (T.toTower.cls_eq_iff le_rfl).mp (spec.2.2.2.trans cls.symm)

theorem depth_left (hi : On N i) (same : fromIndex x i = fromIndex y i) :
    g.w x i + g.depth y i = g.w y i + g.depth x i := by
  let z := fromIndex x i
  obtain ⟨P,h,l,r,u⟩ := g.seed (x:=z) hi (fun _ => active_after)
  have move (t : State) (eq : z = fromIndex t i) :
      g.depth t i + (((g.v z).s i).stop - P.length) = g.w t i := by
    have back := g.back_left (x:=z) (y:=t) hi
      (by rw [eq];intro j _ e;unfold fromIndex at e;split at e <;> simp_all)
      (by rw [eq];intro j _ hj;simp [fromIndex,hj])
    obtain ⟨Q,cut,ql,qr,keep,v⟩ := Back.shift T back ((g.valid _).bar i hi).bound
      ((g.valid t).bar i hi).bound h (by split <;> omega) r
    have e : z i = t i := by rw [eq];simp [fromIndex]
    have val : cv Q = g.corr t i * cv (O.pre i) * cv (offset (O.phase p i) (t i)) := by
      rw [v,u,e,corr,← eq,← mul_assoc]
    rw [g.depth_eq hi cut.prefix val,w]
    unfold Square.Span.stop at keep qr r ⊢
    omega
  have a := move x rfl
  have b := move y same
  omega

theorem leftAt_diff (hi : On N i) (b l u : Bool) :
    g.leftAt i b l - g.leftAt i b u =
      if b then (g.w (patch i l b false) i : ℤ) - g.w (patch i u b false) i
      else (g.w (patch i u b false) i : ℤ) - g.w (patch i l b false) i := by
  have a := g.depth_left (x:=patch i l b false) (y:=patch i u b false) hi (by
    funext j
    by_cases h : i ≤ j
    · have ne : j ≠ i-1 := by have := hi.1;omega
      simp [fromIndex,h,patch,ne]
    simp [fromIndex,h])
  simp only [leftAt,coord,show patch i l b false i = b by simp [patch],
    show patch i u b false i = b by simp [patch]]
  split <;> omega

theorem rebase_width (base : g.v x = Y) (hi : On N i) (b l : Bool) :
    f.w (patch i l b false) i =
      g.w (patch i (swap (x (i-1)) l) (swap (x i) b) (x (i+1))) i := by
  have := hi.1
  unfold w
  rw [g.rebase f base]
  have eq := g.reduce hi (renameBits x (patch i l b false))
  have lft : patch i l b false (i-1) = l := by simp [patch,show i-1 ≠ i by omega]
  have mid : patch i l b false i = b := by simp [patch]
  have rgt : patch i l b false (i+1) = false := by simp [patch,show i+1 ≠ i-1 by omega]
  unfold renameBits at eq
  rw [lft,mid,rgt,show swap (x (i+1)) false = x (i+1) by cases x (i+1) <;> rfl] at eq
  exact eq

theorem rebase_diff (base : g.v x = Y) (hi : On N i) (b : Bool) :
    f.leftAt i b true - f.leftAt i b false =
      axis (x i) 0 (g.leftAt i (swap (x i) b) (swap (x (i-1)) true) -
        g.leftAt i (swap (x i) b) (swap (x (i-1)) false)) := by
  have a := g.additive hi false
  have c := g.additive hi true
  rw [f.leftAt_diff hi,g.leftAt_diff hi,g.rebase_width f base hi,g.rebase_width f base hi]
  cases x i <;> cases x (i-1) <;> cases x (i+1) <;> cases b <;>
    simp only [axis,swap,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false] at * <;> omega

theorem change_of_two {S : Chain} (hf : Records f S)
    (base : g.v x = Y) (hi : live S i)
    (anchor : ∀ b, f.leftAt i b false =
      axis (x i) (g.coord x i) (g.leftAt i (swap (x i) b) (swap (x (i-1)) false))) :
    g.changeAt f i (x i) (Descending.Mirror.mask S x i false) (g.coord x i) := by
  intro b l
  have on := hf.isOn.mp hi
  have both (t : Bool) : f.leftAt i b t =
      axis (x i) (g.coord x i) (g.leftAt i (swap (x i) b) (swap (x (i-1)) t)) := by
    cases t
    · exact anchor b
    have h := g.rebase_diff f base on b
    have a := anchor b
    unfold axis at a h ⊢
    by_cases bit : x i = true <;> simp only [bit,Bool.false_eq_true,↓reduceIte] at a h ⊢ <;> omega
  unfold Descending.Mirror.mask
  split
  · next s =>
    have flat := s.elim (hf.ends hi false) (fun e => e.1)
    have e : (entry S i).F false b false = (entry S i).F true b false := flat false b
    rw [hf.reading i hi,hf.reading i hi] at e
    have eq : f.leftAt i b false = f.leftAt i b true := by
      have d := f.leftAt_diff on b false true
      split at d <;> omega
    have h := both (swap (x (i-1)) l)
    rw [Descending.swap_swap] at h
    rw [Descending.swap_none,← h]
    cases l <;> cases x (i-1) <;> simp [eq,swap]
  · exact both l

end Burnside253.Paths.Track.Cube


