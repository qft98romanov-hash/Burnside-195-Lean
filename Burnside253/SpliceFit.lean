-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubEasy

/-! Periodic splicing at the old rank, with no loss in the cutoff.
A reading on a selected line meets the inserted periodic interval
in less than two periods of that interval. Three copies therefore
suffice for the literal part of the argument. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {a b X U L₁ R₁ L₂ R₂ : Wd m}

/-- On the line of an unlisted primitive period with an old tenth power,
no current reading can span two turns. This also covers a current root
longer than the period, using an unresolved tenth power inside the period. -/
theorem splice_overlap (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (pa : Primitive a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (old : X ∈ T.Can k) (sub : (List.replicate 10 a).flatten <:+: X)
    (hb : b ∈ roots D n) (fa : FracPower a U) (fb : FracPower b U) :
    U.length < 2*a.length := by
  have freshOld : Selection.Fresh T k a := by
    intro j hj
    rw [← setData_rel_of_le T D hj]
    exact fresh j (by omega)
  have freshNew := fresh (k+1) le_rfl
  rw [setData_rel_succ,sel] at freshNew
  have root : Selection.Root T k b := by
    apply (Selection.root_iff hn).mp
    rw [← sel]
    exact hb
  by_contra! long
  rcases le_or_gt b.length a.length with le | gt
  · obtain ⟨N,occur⟩ := fa
    obtain ⟨j,r,eq⟩ := fw_power root.prim (List.length_pos_iff.mp pa.length_pos)
      fb occur (by omega)
    have one := pa _ _ eq
    rw [one,S41.pow_one] at eq
    exact freshNew ((Selection.root_iff hn).mpr (eq.symm ▸ root.rotate hn le_rfl j))
  · obtain ⟨d,hd,inside⟩ := Selection.mark hn le_rfl pa freshOld freshNew old sub
    obtain ⟨r,pre⟩ := S44.rot_pow_prefix pa.length_pos fa long
    rw [S41.pow_two] at pre
    obtain ⟨j,back⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate r) from ⟨r,rfl⟩)
    have mark : CycContains (a.rotate r) (List.replicate 10 d).flatten :=
      cycContains_rotate (k:=j) (by rw [back];exact inside)
    have cut := Sec72.fracPower_infix fb (mark.infix_double.trans pre.isInfix)
    obtain ⟨z,front⟩ := S41.fracPower_cycle cut (inside.length_le.trans gt.le)
    exact hd.excludes root ⟨z,front.isInfix⟩

/-- Every selected reading in the spliced word is already in the first
or the last three copies, together with the corresponding outside text.
This statement works for an arbitrary alphabet and any pair of periods
satisfying the strict overlap estimate. -/
theorem splice_locality {α : Type} {A B L R V : List α}
    (pos : 0 < A.length)
    (short : ∀ {Y}, FracPower A Y → FracPower B Y → Y.length < 2*A.length)
    {M N : ℕ} (hM : 3 ≤ M) (hN : M ≤ N)
    (sub : V <:+: L ++ (List.replicate N A).flatten ++ R)
    (fr : FracPower B V) :
    V <:+: L ++ (List.replicate M A).flatten ∨
    V <:+: (List.replicate M A).flatten ++ R := by
  have room := Nat.mul_le_mul_right A.length hM
  have big := Nat.mul_le_mul_right A.length hN
  have suf : (List.replicate M A).flatten <:+ (List.replicate N A).flatten :=
    ⟨(List.replicate (N-M) A).flatten,by rw [← flatten_replicate_add,Nat.sub_add_cancel hN]⟩
  rcases List.infix_append_iff.mp sub with left | right | ⟨Y,Z,rfl,hy,hz⟩
  · left
    rcases List.infix_append_iff.mp left with before | center | ⟨Y,Z,rfl,hy,hz⟩
    · exact before.trans List.infix_append_left
    · have fa : FracPower A V := ⟨N,center⟩
      have bound := short fa fr
      obtain ⟨j,q,pref⟩ := S44b.frac_prefix_rot pos fa
      have two : V <+: (List.replicate 2 (A.rotate j)).flatten :=
        S44b.prefix_pow_comparable pref (List.prefix_refl _)
          (by rw [length_flatten_replicate,List.length_rotate];omega)
      exact (two.isInfix.trans (rotation_infix A j 2)).trans
        ((S41.pow_prefix_pow A hM).isInfix.trans List.infix_append_right)
    · have bound := short ⟨N,hz.isInfix⟩ (Sec72.fracPower_infix fr List.infix_append_right)
      have head := List.prefix_of_prefix_length_le hz (S41.pow_prefix_pow A hN)
        (by rw [length_flatten_replicate];omega)
      exact List.infix_append_iff.mpr (.inr (.inr ⟨Y,Z,rfl,hy,head⟩))
  · exact .inr (right.trans List.infix_append_right)
  · have fy := Sec72.fracPower_infix fr List.infix_append_left
    have tail := List.suffix_append L (List.replicate N A).flatten
    have le : Y.length ≤ (List.replicate N A).flatten.length := by
      by_contra! lt
      have cross := List.suffix_of_suffix_length_le tail hy lt.le
      have bad := short ⟨N,List.infix_rfl⟩ (Sec72.fracPower_infix fy cross.isInfix)
      rw [length_flatten_replicate] at bad
      omega
    have part := List.suffix_of_suffix_length_le hy tail le
    have bound := short ⟨N,part.isInfix⟩ fy
    have last := List.suffix_of_suffix_length_le part suf (by rw [length_flatten_replicate];omega)
    exact .inr (List.infix_append_iff.mpr (.inr (.inr ⟨Y,Z,rfl,last,hz⟩)))


variable {L R : Wd m} {q M N : ℕ}

/-- The cutoff in the glued word is determined exactly by the two
retained ends. In particular it is independent of the exponent N ≥ 3.
No lower bound on the cutoff q is required. -/
theorem splice_fit_iff (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (pa : Primitive a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (old : X ∈ T.Can k) (sub : (List.replicate 10 a).flatten <:+: X)
    (hM : 3 ≤ M) (hN : M ≤ N) :
    Fits (roots D n) q (L ++ (List.replicate N a).flatten ++ R) ↔
    Fits (roots D n) q (L ++ (List.replicate M a).flatten) ∧
    Fits (roots D n) q ((List.replicate M a).flatten ++ R) := by
  constructor
  · intro fit
    constructor
    · apply fit.infix
      refine ⟨[], (List.replicate (N-M) a).flatten ++ R, ?_⟩
      rw [List.nil_append,List.append_assoc L,← List.append_assoc _ _ R,
        ← flatten_replicate_add,Nat.add_sub_of_le hN,List.append_assoc]
    · apply fit.infix
      refine ⟨L ++ (List.replicate (N-M) a).flatten, [], ?_⟩
      rw [List.append_nil,List.append_assoc L,← List.append_assoc _ _ R,
        ← flatten_replicate_add,Nat.sub_add_cancel hN,List.append_assoc]
  · rintro ⟨left,right⟩ b hb V occ fr
    rcases splice_locality pa.length_pos (fun fa fb =>
        splice_overlap hn sel pa fresh old sub hb fa fb) hM hN occ fr with l | r
    · exact left b hb V l fr
    · exact right b hb V r fr

/-- Old canonicality and all bounds on current readings are inherited
simultaneously. The two unused ends need not satisfy a cutoff. -/
theorem splice_fit_ends (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ T.Can k)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ T.Can k)
    (fitL : Fits (roots D n) q (L₁ ++ (List.replicate 3 a).flatten))
    (fitR : Fits (roots D n) q ((List.replicate 3 a).flatten ++ R₂))
    (N : ℕ) (hN : 10 ≤ N) :
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ T.Can k ∧
    Fits (roots D n) q (L₁ ++ (List.replicate N a).flatten ++ R₂) := by
  have old : Selection.Fresh T k a := by
    intro j hj
    rw [← setData_rel_of_le T D hj]
    exact fresh _ (by omega)
  exact ⟨T.ih11 k le_rfl _ _ _ _ _ pa cy old left right N hN,
    (splice_fit_iff hn sel pa fresh left (List.infix_append _ _ _)
      le_rfl (by omega : 3 ≤ N)).mpr ⟨fitL,fitR⟩⟩

/-- Splicing two bounded inputs at an unlisted tenth power. -/
theorem splice_fit (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ T.Can k)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ T.Can k)
    (fitL : Fits (roots D n) q (L₁ ++ (List.replicate 10 a).flatten ++ R₁))
    (fitR : Fits (roots D n) q (L₂ ++ (List.replicate 10 a).flatten ++ R₂))
    (N : ℕ) (hN : 10 ≤ N) :
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ T.Can k ∧
    Fits (roots D n) q (L₁ ++ (List.replicate N a).flatten ++ R₂) := by
  have test (L R : Wd m) := splice_fit_iff (L:=L) (R:=R) (by omega : 1 ≤ n) sel pa fresh left
    (List.infix_append _ _ _) (M:=3) (N:=10) le_rfl (by decide) (q:=q)
  exact splice_fit_ends (by omega) sel pa cy fresh left right
    ((test L₁ R₁).mp fitL).1 ((test L₂ R₂).mp fitR).2 N hN

namespace Basic
variable (c : Basic T D)
include c

/-- The small language is closed under full splicing for every Basic
selector. The result is selected and can be used as another small input. -/
theorem splice_inputs (hn : 229 ≤ n) (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : Short T D (L₁ ++ (List.replicate 10 a).flatten ++ R₁))
    (right : Short T D (L₂ ++ (List.replicate 10 a).flatten ++ R₂))
    (N : ℕ) (hN : 10 ≤ N) :
    Short T D (L₁ ++ (List.replicate N a).flatten ++ R₂) ∧
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ D.Can := by
  have h := splice_fit hn c.selected pa cy fresh left.1 right.1 left.2 right.2 N hN
  exact ⟨h,c.small _ h⟩

/-- Even for large input words only the retained ends need be small. -/
theorem splice_ends (hn : 229 ≤ n) (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can)
    (fitL : Fits (roots D n) (n-44) (L₁ ++ (List.replicate 3 a).flatten))
    (fitR : Fits (roots D n) (n-44) ((List.replicate 3 a).flatten ++ R₂))
    (N : ℕ) (hN : 10 ≤ N) :
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ D.Can :=
  c.small _ (splice_fit_ends (by omega) c.selected pa cy fresh (c.ih2 left)
    (c.ih2 right) fitL fitR N hN)

end Basic
end Burnside253.Paths.Hub

