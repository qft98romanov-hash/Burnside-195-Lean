-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceClips

/-! Each clip contains at most one complete mark. Between the two clips
at most one additional mark survives, since the beginnings of two such
marks would provide a clear pair of separators. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
variable {m n k c d s b e i j l r t u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m}

theorem GridSlice.soft_clip (sl : GridSlice Z Y.w c s d)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
    (left : c ≤ b) (right : e ≤ d) (mk : Marks.marked (nextRoots T one).family Z l r)
    (start : l ≤ s+(b-c)) (endp : s+(e-c) ≤ r) :
    (mark.sheet F.length).whole b e ≤ 1 := by
  let H := mark.sheet F.length
  change H.whole b e ≤ 1
  by_contra! two
  unfold Grid.whole at two
  have first := ((H.contains_iff (a:=b) (b:=e) (i:=H.starts b)).mpr
    ⟨le_rfl,by omega⟩).2.1
  have last := ((H.contains_iff (a:=b) (b:=e) (i:=H.starts b+1)).mpr
    ⟨by omega,by omega⟩).2.2
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  exact sl.soft_blocked mark hw eq hi (left.trans first) (last.trans right)
    data.current data.run.toReads
    (start.trans (Nat.add_le_add_left (Nat.sub_le_sub_right first _) _))
    ((Nat.add_le_add_left (Nat.sub_le_sub_right last _) _).trans endp)

theorem GridSlice.soft_either (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
    (left : c ≤ b) (right : e ≤ d) (mk : eitherMark (nextRoots T one) O.w X l r)
    (start : l ≤ s+(b-c)) (endp : s+(e-c) ≤ r) :
    (mark.sheet F.length).whole b e ≤ 1 := by
  rcases mk with m|m
  · exact sl.soft_clip mark hw eq hi left right m start endp
  have back := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src sl.order le_rfl fit
  exact back.soft_clip mark hw eq hi left right m start endp

theorem GridSlice.soft_separator (sl : GridSlice O.w Y.w c s d)
    (mark : CyclicMark T one W a P Q i) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
    (left : c ≤ (mark.sheet F.length).lo j) (right : (mark.sheet F.length).hi j ≤ d) :
    ∃ x, (nextRoots T one).family.current x ∧ x.p = a.length ∧
      Reads O.w x (s+((mark.sheet F.length).lo j-c))
        (s+((mark.sheet F.length).lo j-c)+10*x.p) := by
  have bound : F.length+i+j*W.length+P.length ≤ F.length+10*W.length := right.trans hi
  obtain ⟨y,cy,len,rd⟩ := mark.mark_gate (r:=j) eq bound
  change Reads Y.w y ((mark.sheet F.length).lo j)
    ((mark.sheet F.length).lo j+10*a.length) at rd
  change (mark.sheet F.length).lo j+10*a.length = (mark.sheet F.length).lo j+10*y.p at len
  have width : 10*a.length ≤ (mark.sheet F.length).width := mark.start
  unfold Grid.hi at right
  obtain ⟨x,cx,px,rx⟩ := sl.flip.transfer cy rd left (by omega)
  rw [show s+((mark.sheet F.length).lo j+10*a.length-c)=
    s+((mark.sheet F.length).lo j-c)+10*x.p by omega] at rx
  exact ⟨x,cx,by omega,rx⟩

namespace ArmClips
variable (clips : ArmClips (nextRoots T one) O.w X c s d b e)
    (sl : GridSlice O.w Y.w c s d)
    (mark : CyclicMark T one W a P Q i) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
include clips sl mark eq hi

theorem edges (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length)
    (hw : Primitive W) :
    (mark.sheet F.length).whole c b ≤ 1 ∧ (mark.sheet F.length).whole e d ≤ 1 := by
  constructor
  · rcases clips.out.1.eq_or_lt with rfl|lt
    · rw [Grid.empty];omega
    obtain ⟨l,r,mk,start,endp⟩ := clips.left lt
    exact sl.soft_either pre src fit mark hw eq hi le_rfl clips.out.2 mk (by omega) endp
  · rcases clips.inn.2.eq_or_lt with rfl|lt
    · rw [Grid.empty];omega
    obtain ⟨l,r,mk,start,endp⟩ := clips.right lt
    exact sl.soft_either pre src fit mark hw eq hi clips.inn.1 le_rfl mk start endp

theorem middle (pair : PairClear (nextRoots T one) O.w s (s+(d-c))
    (eitherMark (nextRoots T one) O.w X)) :
    (mark.sheet F.length).whole b e ≤ 1 := by
  let H := mark.sheet F.length
  change H.whole b e ≤ 1
  by_contra! two
  unfold Grid.whole at two
  obtain ⟨_,l₁,r₁⟩ := (H.contains_iff (a:=b) (b:=e) (i:=H.starts b)).mpr
    ⟨le_rfl,by omega⟩
  obtain ⟨_,l₂,r₂⟩ := (H.contains_iff (a:=b) (b:=e) (i:=H.starts b+1)).mpr
    ⟨by omega,by omega⟩
  obtain ⟨x,cx,px,rx⟩ := sl.soft_separator mark eq hi (clips.out.1.trans l₁) (r₁.trans clips.inn.2)
  obtain ⟨y,cy,py,ry⟩ := sl.soft_separator mark eq hi (clips.out.1.trans l₂) (r₂.trans clips.inn.2)
  change Reads O.w x (s+(H.lo (H.starts b)-c)) (s+(H.lo (H.starts b)-c)+10*x.p) at rx
  change Reads O.w y (s+(H.lo (H.starts b+1)-c)) (s+(H.lo (H.starts b+1)-c)+10*y.p) at ry
  have wide : 10*a.length ≤ H.width := mark.start
  have adj := next_cell H (H.starts b)
  have cb := clips.out.1
  have ed := clips.inn.2
  have pos := x.pos
  unfold Grid.hi at adj r₂
  obtain ⟨u,v,mk,early,late⟩ := pair x y _ _ cx cy (by omega) (by omega) (by omega) rx ry
  rcases clips.cover (by omega) _ _ mk with l|r <;> omega

end ArmClips
end Burnside253.Paths.Track
