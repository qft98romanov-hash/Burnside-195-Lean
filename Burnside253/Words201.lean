-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Global

/-! Separation and explicit binary families. The only group-theoretic input
    in this module is a completed tower with the indicated selection rule.
    No infinitude theorem is used. -/
namespace Burnside253.Binary
open BurnsideOdd
variable {n : ℕ}

def Avoids45 (w : Wd 2) : Prop :=
  ∀ v : Wd 2, v ≠ [] → ¬ (List.replicate 45 v).flatten <:+: w

theorem canonical45 (T : TowerFull 2 n 10 0 ⊤) (hn : 195 ≤ n) {w : Wd 2}
    (hw : FreeGroup.IsReduced w) (free : Avoids45 w) (i : ℕ) : w ∈ T.Can i := by
  induction i with
  | zero =>
    rw [T.ih1_zero]
    exact ⟨w, by rw [T.can_zero, hw.reduce_eq]⟩
  | succ i ih =>
    apply T.ih4 i le_top w ih
    intro a u _ fr sub
    have hi := Nat.mul_le_mul_right a.length hn
    by_cases hz : a.length = 0
    · obtain ⟨j,h⟩ := fr
      have le := h.length_le
      rw [length_flatten_replicate, hz, Nat.mul_zero] at le
      rw [hz]
      omega
    have lt : u.length < 45*a.length := by
      by_contra! ge
      have pr := (List.take_prefix (45*a.length) u).isInfix
      have len : (u.take (45*a.length)).length = 45*a.length := by
        rw [List.length_take, min_eq_left ge]
      obtain ⟨j,eq⟩ := Sec72.eq_rotate_pow_of_frac (Sec72.fracPower_infix fr pr) len
      have hit := pr.trans sub
      rw [eq] at hit
      exact free (a.rotate j) (by intro h; apply hz; rw [← List.length_rotate (n:=j), h];rfl) hit
    omega

def image (n : ℕ) (w : Wd 2) : Burnside 2 n := QuotientGroup.mk (FreeGroup.mk w)

theorem separate (T : TowerFull 2 n 10 0 ⊤) (hn : 195 ≤ n)
    (spec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r)
    {u v : Wd 2} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v)
    (fu : Avoids45 u) (fv : Avoids45 v) (eq : image n u = image n v) : u = v := by
  have h : (FreeGroup.mk u)⁻¹ * FreeGroup.mk v ∈ Subgroup.normalClosure (powers 2 n) :=
    QuotientGroup.eq.mp eq
  rw [← kernel_union T (by omega) spec] at h
  obtain ⟨r,hr⟩ := h
  have e := (T.ih8 r le_top u v).mp hr
  rwa [T.ih6 r le_top _ (canonical45 T hn hu fu r),
    T.ih6 r le_top _ (canonical45 T hn hv fv r)] at e

/-- The first generator carries a fixed cube-free sequence.
    All signs at the second generator are free. -/
def weave : List Bool → List Bool → Wd 2
  | a :: x, b :: y => (0,a) :: (1,b) :: weave x y
  | _, _ => []

def signs (i : Fin 2) (w : Wd 2) : List Bool :=
  w.filterMap (fun c => if c.1 = i then some c.2 else none)

def word (s : List Bool) := weave (tmWord s.length) s

theorem recover {x y : List Bool} (eq : x.length = y.length) :
    signs 0 (weave x y) = x ∧ signs 1 (weave x y) = y ∧ (weave x y).length = 2*y.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [weave,signs]
  | cons a x ih =>
    cases y with
    | nil => simp at eq
    | cons b y =>
      obtain ⟨hx,hy,hl⟩ := ih (y:=y) (by simpa using eq)
      unfold signs at *
      simp [weave,hx,hy,hl, Nat.mul_add]

def Alternating (w : Wd 2) := w.IsChain (fun a b => a.1 ≠ b.1)

theorem weave_alternates (x y : List Bool) : Alternating (weave x y) := by
  unfold Alternating
  induction x generalizing y with
  | nil => simp [weave]
  | cons a x ih =>
    cases y with
    | nil => simp [weave]
    | cons b y =>
      have h := ih y
      cases x <;> cases y <;> simp_all [weave, List.isChain_cons_cons]

theorem alternating_reduced {w : Wd 2} (ha : Alternating w) : FreeGroup.IsReduced w := by
  unfold Alternating at ha
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    cases w with
    | nil => exact .singleton
    | cons b w =>
      obtain ⟨ne,h⟩ := List.isChain_cons_cons.mp ha
      exact FreeGroup.isReduced_cons_cons.mpr ⟨fun e => (ne e).elim, ih h⟩

theorem signs_cube {w : Wd 2} (ha : Alternating w) (free : CubeFree (signs 0 w)) :
    CubeFree w := by
  intro u ne h
  have nz : signs 0 u ≠ [] := by
    have mono := List.IsChain.infix ha h
    cases u with
    | nil => exact (ne rfl).elim
    | cons a u =>
      cases u with
      | nil =>
        have v : a.1 ≠ a.1 := (List.isChain_cons_cons.mp mono).1
        exact (v rfl).elim
      | cons b u =>
        have v : a.1 ≠ b.1 := (List.isChain_cons_cons.mp mono).1
        have ab : a.1 = 0 ∨ b.1 = 0 := by omega
        by_cases h : a.1 = 0
        · simp [signs,h]
        · simp [signs,h,ab.resolve_left h]
  apply free (signs 0 u) nz
  have hit := List.IsInfix.filterMap (fun c : Fin 2 × Bool => if c.1 = 0 then some c.2 else none) h
  simpa only [signs,List.filterMap_append] using hit

theorem cube_avoids45 {w : Wd 2} (hf : CubeFree w) : Avoids45 w := by
  intro u ne h
  have e : (List.replicate 3 u).flatten = u ++ u ++ u := by simp [List.replicate_succ]
  apply hf u ne
  rw [← e]
  exact (S41.pow_prefix_pow u (by decide : 3 ≤ 45)).isInfix.trans h

theorem properties (s : List Bool) :
    FreeGroup.IsReduced (word s) ∧ Avoids45 (word s) ∧ signs 1 (word s) = s ∧
    (word s).length = 2*s.length := by
  have alt := weave_alternates (tmWord s.length) s
  obtain ⟨first,second,len⟩ := recover (y:=s) (tmWord_length s.length)
  exact ⟨alternating_reduced alt, cube_avoids45 (signs_cube alt (first ▸ tmWord_cubeFree s.length)),
    second,len⟩

end Burnside253.Binary
