-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRaw

/-! A common witness for the two kinds of donating arm. The donor
is an actual maximal mark, including its phase in the fixed operand.
It starts strictly inside the penultimate mark of the arm. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Cube (patch)
variable {m n k c d l r π b e i j R N σ z : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : RankData m}
    {P Q a F G W X U Z : Wd m} {H : Grid}

def Donor (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U : Wd m) (c π d : ℕ) (H : Grid) : Prop :=
  2 ≤ H.whole c d ∧ U.length = π+(d-c) ∧
    ∃ u ∈ Marks.all (nextRoots T one).family X,
      π+(H.lo (H.ends d-2)-c) < u.start ∧ u.start < π+(H.hi (H.ends d-2)-c) ∧
      u.start < U.length ∧ U.length < u.start+12*u.line.p ∧ U.length+36*u.line.p < u.stop

theorem Donor.reader (donor : Donor T one X U c π d H) : ArmReader T one X U := by
  obtain ⟨_,_,u,hit,_,_,start,short,more⟩ := donor
  have h := Marks.mem_iff.mp hit
  exact ⟨_,_,_,h.current,h.run.toReads,start,short,.inl more.le,by have := h.long;omega⟩

/-- The entire final cell and the rest of the inherited prefix
are on the actual donor line, with more than 36 periods beyond. -/
theorem Donor.last (donor : Donor T one X U c π d H) :
    ∃ u ∈ Marks.all (nextRoots T one).family X,
      π+(H.lo (H.ends d-2)-c) < u.start ∧ u.start < π+(H.hi (H.ends d-2)-c) ∧
      u.start < π+(H.lo (H.ends d-1)-c) ∧ π+(H.hi (H.ends d-1)-c) ≤ U.length ∧
      U.length < u.start+12*u.line.p ∧ U.length + 36*u.line.p < u.stop := by
  obtain ⟨num,fit,u,hit,l,r,_,short,more⟩ := donor
  unfold Grid.whole at num
  have adj := next_cell H (H.ends d-2)
  rw [show H.ends d-2+1=H.ends d-1 by omega] at adj
  have endp := (H.ends_spec.mp (show H.ends d-1 < H.ends d by omega)).2
  have := (Marks.mem_iff.mp hit).long
  exact ⟨u,hit,l,r,by omega,by omega,short,by omega⟩

/-- The left edge of the actual mark cannot cover the two final
cells, including their entire intervening gap. -/
theorem GridSlice.forced_donor {mark : CyclicMark T one W a P Q i}
    (sl : GridSlice O.w Y.w c π R)
    (pre : U <+: X) (src : U <+: O.w) (fit : U.length = π+(d-c)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (lo : F.length ≤ c) (hi : R ≤ F.length+10*W.length)
    (two : 2 ≤ (mark.sheet F.length).whole c d)
    (mk : Marks.marked (nextRoots T one).family X l r)
    (early : l < π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d-2)-c))
    (late : U.length ≤ r) : Donor T one X U c π d (mark.sheet F.length) := by
  let H := mark.sheet F.length
  refine ⟨two,fit,?_⟩
  change 2 ≤ H.whole c d at two
  change l < π+(H.hi (H.ends d-2)-c) at early
  unfold Grid.whole at two
  obtain ⟨_,low,high⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.ends d-2)).mpr
    ⟨by omega,by omega⟩
  have upper := (H.ends_spec.mp (show H.ends d-2+1 < H.ends d by omega)).2
  have cd : c ≤ d := low.trans ((Nat.le_add_right ..).trans high)
  have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src cd le fit.ge
  obtain ⟨u,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have after : π+(H.lo (H.ends d-2)-c) < u.start := by
    by_contra! bad
    exact sub.soft_blocked (j:=H.ends d-2) mark hw eq (le.trans hi) low upper
      data.current data.run.toReads bad (by change π+(H.hi (H.ends d-2+1)-c) ≤ u.stop;omega)
  have before : u.start < U.length := by omega
  have part := data.run.toReads.restrict le_rfl before.le late
  obtain ⟨y,cy,py,read⟩ := sub.transfer data.current part (by omega) fit.le
  have := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
  have more := sub.clean_remainder st eq lo (le.trans hi) data (by omega) fit.le late
  exact ⟨u,hit,after,early,before,by omega,more⟩

theorem RawClip.donor {mark : CyclicMark T one W a P Q i}
    (raw : RawClip T one O.w X U F.length π d b e (mark.sheet F.length))
    (sl : GridSlice O.w Y.w F.length π R) (pre : U <+: X) (src : U <+: O.w)
    (fit : U.length = π+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (sum : (mark.sheet F.length).whole F.length d = (mark.sheet F.length).whole F.length b + 4) :
    Donor T one X U F.length π d (mark.sheet F.length) := by
  obtain ⟨low,high,_,r,hit,late,_⟩ := raw.tightFour sum
  have base : F.length ≤ (mark.sheet F.length).lo ((mark.sheet F.length).ends d-2) := by
    change F.length ≤ F.length+i+_ * W.length
    omega
  exact sl.forced_donor (mark:=mark) pre src fit le st eq hw le_rfl hi (by omega)
    hit (by omega) late.le

theorem LeftFace.empty_side (face : LeftFace T one O Y z σ c π R)
    (mark : CyclicMark T one W a P Q i) (eq : Y.w = F++ten W++G)
    (hi : R ≤ F.length+10*W.length) :
    (mark.sheet F.length).whole σ c = 0 := by
  let H := mark.sheet F.length
  change H.whole σ c = 0
  unfold Grid.whole
  by_contra! ne
  obtain ⟨_,start,stop⟩ := (H.contains_iff (a:=σ) (b:=c) (i:=H.starts σ)).mpr
    ⟨le_rfl,by omega⟩
  have gate : ClearGate (nextRoots T one) Y.w (H.lo (H.starts σ)) (H.lo (H.starts σ)+10*a.length) :=
    mark.mark_gate (r:=H.starts σ) eq (stop.trans (face.order.trans hi))
  obtain ⟨x,cx,len,rd⟩ := gate
  have wide : H.lo (H.starts σ)+10*a.length ≤ H.hi (H.starts σ) :=
    Nat.add_le_add_left mark.start _
  have small := face.output.bound cx rd start (wide.trans stop)
  omega

theorem Records.full_donor [Burnside253.Paths.Hub.Stable T] {p : ℕ → ℕ} {g : Cube T D one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [fw : Directed ix]
    (tg : ∀ t, live A t → (entry A t).tie = g.priority listCode t)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (bit : z ∈ active N (Incoming.solve A n))
    (face : LeftFace T one O Y z σ c π R)
    (single : SingleFace T one O (g.v (patch z false true false)) z π)
    (fit : U.length = π+(d-c)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (lo : F.length ≤ c) (hi : R ≤ F.length+10*W.length)
    (num : 4 ≤ (mark.sheet F.length).whole c R)
    (sum : (mark.sheet F.length).ends d = (mark.sheet F.length).ends σ + 4) :
    Donor T one X U c π d (mark.sheet F.length) := by
  let H := mark.sheet F.length
  have stream : Stream32 T one W := by
    intro a root P pw pa long mark
    have := st root pw pa
    omega
  have two : 2 ≤ H.whole c d := by
    have none : H.whole σ c = 0 := face.empty_side mark eq hi
    have := H.starts_le_ends_add_one σ
    have := H.starts_le_ends_add_one c
    change H.ends d = H.ends σ + 4 at sum
    unfold Grid.whole at *
    omega
  have base : H.starts c ≤ H.ends d-2 := by unfold Grid.whole at two;omega
  have endp := (H.ends_spec.mp (show H.starts c < H.ends d by unfold Grid.whole at two;omega)).2
  have first := (mark.pin_before (π:=π) (by change 1 ≤ H.whole c d;omega :
    1 ≤ (mark.sheet F.length).whole c d)).2
  change mark.pinEnd F.length c π ≤ π+(H.hi (H.starts c)-c) at first
  have enough : mark.pinEnd F.length c π ≤ U.length := by omega
  obtain ⟨M,q,O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed one fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre ⊢
  obtain ⟨on,early,late⟩ := h.soft_reader ix tg src bit face single stream eq lo hi mark hw
    num hf iy tf test pre enough
  obtain ⟨u,hit,span,_⟩ := iy.label on
  have mk : Marks.marked (nextRoots T one).family O'.w (O'.s (z+1)).start
      (O'.s (z+1)).stop := by
    rw [span]
    exact ⟨u,hit,rfl,(Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order).symm⟩
  have monotone : H.hi (H.starts c) ≤ H.hi (H.ends d-2) :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right H.step base) _) _
  apply face.slice.forced_donor (mark:=mark) pre src fit le st eq hw lo hi two mk
  · exact early.trans_le (first.trans (Nat.add_le_add_left (Nat.sub_le_sub_right monotone c) _))
  exact (late (by omega)).le

end Burnside253.Paths.Track
