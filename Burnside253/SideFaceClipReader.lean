-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceClipCount
import Burnside253.SideGridReader

/-! A clipped arm that realizes a nontrivial inner trim gives a reader
of the input or of the fixed operand. The external trim is a literal
terminal reading and participates in the two-end estimate. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Windows.Terminal (endOK)
variable {m n k c d s b e i j l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m}

private theorem outer_read (sl : GridSlice Z Y.w c s d)
    (mk : Marks.marked D.family Z l r) (lo : l ≤ s) (hi : s+(b-c) ≤ r)
    (cb : c ≤ b) (bd : b ≤ d) :
    ∃ y, D.family.current y ∧ Reads Y.w y c b := by
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have rd := data.run.toReads.restrict lo (by omega) hi
  obtain ⟨y,cy,_,read⟩ := sl.transfer data.current rd le_rfl (by omega)
  rw [Nat.sub_self,Nat.add_zero,Nat.add_sub_cancel_left,Nat.add_sub_of_le cb] at read
  exact ⟨y,cy,read⟩

theorem ArmClips.outer_reading (clips : ArmClips D O.w X c s d b e)
    (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length) (vis : c < b) :
    ∃ y, D.family.current y ∧ Reads Y.w y c b := by
  obtain ⟨u,v,mk,early,late⟩ := clips.left vis
  rcases mk with m|m
  · exact outer_read sl m early late clips.out.1 clips.out.2
  have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src sl.order le_rfl fit
  exact outer_read sub m early late clips.out.1 clips.out.2

theorem ArmClips.terminal (clips : ArmClips (nextRoots T one) O.w X F.length s d b e)
    (sl : GridSlice O.w Y.w F.length s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-F.length) ≤ U.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length) :
    endOK i W.length P.length a.length (b-F.length) := by
  rcases clips.out.1.eq_or_lt with h|lt
  · intro bad
    have := mark.mark_pos
    omega
  obtain ⟨y,cy,rd⟩ := clips.outer_reading sl pre src fit lt
  exact mark.leftOK hw eq y cy _ (clips.out.2.trans hi) rd

private theorem inner_read (sl : GridSlice Z Y.w c s d)
    (mk : Marks.marked (nextRoots T one).family Z l r) (lo : s < l) (hi : l < U.length)
    (fit : U.length = s+(d-c)) (endp : U.length ≤ r)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (high : d ≤ F.length+10*W.length) :
    ArmReader T one Z U := by
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have rd := data.run.toReads.restrict (a:=z.start) (b:=U.length) le_rfl hi.le endp
  obtain ⟨y,cy,py,read⟩ := sl.transfer data.current rd lo.le fit.le
  have order := sl.order
  have bound := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
  have beyond := sl.clean_remainder st eq low high data lo.le fit.le endp
  exact ⟨_,_,_,data.current,data.run.toReads,hi,by omega,.inl beyond.le,by have := data.long;omega⟩

theorem ArmClips.reader (clips : ArmClips (nextRoots T one) O.w X c s d b e)
    (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : U.length = s+(d-c))
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (high : d ≤ F.length+10*W.length)
    (notAll : b < d) (inner : e < d) :
    ArmReader T one O.w U ∨ ArmReader T one X U := by
  obtain ⟨u,v,mk,early,late⟩ := clips.right inner
  have ce := clips.inn.1
  have strong : s < u := lt_of_not_ge (fun le =>
    notAll.ne (clips.early _ _ mk le (by have := clips.out.1;omega)))
  rcases mk with m|m
  · exact .inl (inner_read sl m strong (by omega) fit (fit.le.trans late) st eq low high)
  have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src sl.order le_rfl fit.ge
  exact .inr (inner_read sub m strong (by omega) fit (fit.le.trans late) st eq low high)

/-- In the absence of both kinds of reader, the two-cell estimate holds
even if a single site covers the entire arm. -/
theorem ClipCount.no_reader {mark : CyclicMark T one W a P Q i} (count : ClipCount (nextRoots T one) O.w X c s d b e
      (mark.sheet F.length))
    (clips : ArmClips (nextRoots T one) O.w X c s d b e)
    (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : U.length = s+(d-c))
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (high : d ≤ F.length+10*W.length)
    (old : ¬ArmReader T one O.w U) (fixed : ¬ArmReader T one X U) :
    (mark.sheet F.length).whole c d ≤ (mark.sheet F.length).whole c b + 2 := by
  rcases clips.out.2.eq_or_lt with h|lt
  · rw [h];omega
  rcases clips.inn.2.eq_or_lt with h|le
  · exact count.two h
  exact ((clips.reader sl pre src fit st eq low high lt le).elim old fixed).elim

end Burnside253.Paths.Track
