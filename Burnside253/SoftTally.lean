-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftMargin
import Burnside253.SoftRaw

/-! Count starts at each end, including a cut through a mark. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}

abbrev plain (Z : Wd m) : Config m := ⟨Z,fun _ => ⟨0,0⟩⟩

structure Estimate (H : Grid) (c d b : ℕ) (quiet : Prop) : Prop where
  base : H.starts c ≤ H.ends b + 2
  cap : H.ends d ≤ H.ends b + 4
  small : quiet → H.ends d ≤ H.ends b + 2

def EdgeAccount (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U D Z : Wd m) (H : Grid) (q c π L d b : ℕ) : Prop :=
  (q ≤ b ∧ b ≤ c ∧ Geometry.Side (nextRoots T one).family Z b c ∧
    H.ends d ≤ H.starts c+2 ∧ (¬ArmReader T one X U → H.ends d ≤ H.starts c)) ∨
  (c=q ∧ (d < L → ¬ArmReader T one X U → H.ends d = H.ends b+2 →
    ∀ l r, eitherMark (nextRoots T one) D X l r →
      r ≤ π+(H.lo (H.ends d-1)-c) ∨ π+(H.hi (H.ends d-1)-c) ≤ l))

structure Tally (mark : CyclicMark T one W a P Q i)
    (F X U D Z : Wd m) (c π L d b : ℕ) : Prop where
  edge : d = min L (c+(U.length-π))
  terminal : endOK i W.length P.length a.length (b-F.length)
  donate : d < L → (mark.sheet F.length).ends d = (mark.sheet F.length).ends b + 4 →
    Donor T one X U c π d (mark.sheet F.length)
  registered : π < U.length → Registered T one D Z F.length c π b
  account : EdgeAccount T one X U D Z (mark.sheet F.length) F.length c π L d b
  result : Estimate (mark.sheet F.length) c d b (d < L ∧ ¬ArmReader T one X U)

theorem soft_base (mark : CyclicMark T one W a P Q i)
    (eq : Z = F++ten W++G) (side : Geometry.Side (nextRoots T one).family Z f c)
    (bound : c ≤ F.length+10*W.length) :
    (mark.sheet F.length).starts c ≤ (mark.sheet F.length).ends f+2 := by
  let H := mark.sheet F.length
  have thin := H.starts_le_ends_add_one c
  have cut := H.starts_le_ends_add_one f
  by_contra! bad
  change H.ends f+2 < H.starts c at bad
  have h := (H.contains_iff (a:=f) (b:=c) (i:=H.starts f)).mpr ⟨le_rfl,by omega⟩
  have gate := mark.mark_gate (r:=H.starts f) eq (h.2.2.trans bound)
  have stop := face_before side gate h.2.1
  have width : 10*a.length ≤ H.width := mark.start
  have full := h.2.2
  change c < H.lo (H.starts f)+10*a.length at stop
  unfold Grid.hi at full
  omega

theorem Margin.tally (h : Margin mark F X U D Z l r s c π)
    (pre : U <+: X) (src : U <+: D) (eq : Z = F++ten W++G)
    (hw : Primitive W) (st : Stream12 T one W) (stream : Stream32 T one W)
    (sl : GridSlice D Z c π L)
    (hi : L ≤ F.length+10*W.length)
    (far : L=F.length+10*W.length ∨ Far T one D (π+(L-c))) :
    ∃ d b, Tally mark F X U D Z c π L d b := by
  let d := min L (c+(U.length-π))
  have dc : d ≤ c+(U.length-π) := min_le_right .. 
  have dl : d ≤ L := min_le_left ..
  have cl := sl.order
  have low : c ≤ d := le_min cl (Nat.le_add_right ..)
  let H := mark.sheet F.length
  rcases h.kind with ⟨f,loF,hiF,reg,terminal,side,cap,reader,give⟩|⟨rfl,reg,clip⟩
  · have base := soft_base mark eq side (cl.trans hi)
    change H.starts c ≤ H.ends f+2 at base
    have hard : H.ends d ≤ H.starts c+2 := by
      by_contra! bad
      have p := (H.ends_spec.mp (show H.starts c+2 < H.ends d by omega)).2
      change U.length < π+(H.hi (H.starts c+2)-c) at cap
      have cp := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2)).mpr
        ⟨by omega,by omega⟩
      have := cp.2.1
      have := H.pos
      unfold Grid.hi at cap p
      omega
    have silent (no : ¬ArmReader T one X U) : H.ends d ≤ H.starts c := by
      by_contra! bad
      have hit := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr ⟨le_rfl,by omega⟩
      apply no
      apply reader
      change π+(H.lo (H.starts c)-c)+10*a.length ≤ U.length
      have start := hit.2.1
      have last := hit.2.2
      have small : 10*a.length ≤ H.width := mark.start
      have := H.pos
      unfold Grid.hi at last
      omega
    refine ⟨d,f,rfl,terminal,?_,fun _ => reg,.inl ⟨loF,hiF,side,hard,silent⟩,base,?_,?_⟩
    · intro edge sum
      have : d = c+(U.length-π) := by unfold d at *;omega
      change H.ends d = H.ends f+4 at sum
      have := H.ends_le_starts c
      have pos : c < d := lt_of_not_ge (fun bad => by have := H.ends_mono bad;omega)
      exact give _ (by omega) sum
    · change H.ends d ≤ H.ends f+4
      omega
    rintro ⟨_,no⟩
    change H.ends d ≤ H.ends f+2
    have := silent no
    omega
  have zero : H.starts F.length = 0 := sheet_zero mark _
  by_cases no : U.length ≤ π
  · have same : d = F.length := by omega
    have limit : H.ends d = 0 := by rw [same];have := H.ends_le_starts F.length;omega
    refine ⟨d,F.length,rfl,?_,?_,fun h => reg h _,.inr ⟨rfl,?_⟩,?_,?_,?_⟩
    · intro bad;have := mark.mark_pos;omega
    · intro _ bad;rw [same] at bad;omega
    · intro _ _ bad;rw [same] at bad;omega
    · change H.starts F.length ≤ _;omega
    · change H.ends d ≤ _;omega
    intro;change H.ends d ≤ _;omega
  have pair := clip.resolve_left no
  have fit : π+(d-F.length) ≤ U.length := by omega
  have part := sl.reduce_end low dl
  obtain ⟨b,e,clips,count⟩ := GridSlice.clipped (O:=plain D) (Y:=plain Z) part
    pre src fit stream eq le_rfl (dl.trans hi) mark hw
    (fun y z a b cy cz h₁ h₂ h₃ => pair y z a b cy cz h₁ h₂ (h₃.trans fit))
  have terminal := clips.terminal (Y:=plain Z) part pre src fit mark hw eq (dl.trans hi)
  refine ⟨d,b,rfl,terminal,?_,fun h => reg h _,.inr ⟨rfl,?_⟩,?_,?_,?_⟩
  · intro endp sum
    have full : U.length = π+(d-F.length) := by unfold d at *;omega
    have raw := count.raw (Y:=plain Z) clips sl pre src full dl st eq hw hi far
    exact raw.donor (Y:=plain Z) sl pre src full dl st eq hw hi (by simpa only [sheet_whole] using sum)
  · intro endp quiet sum
    have full : U.length = π+(d-F.length) := by unfold d at *;omega
    have raw := count.raw (Y:=plain Z) clips sl pre src full dl st eq hw hi far
    exact raw.tightTwo quiet (by simpa only [sheet_whole] using sum)
  · change H.starts F.length ≤ _;omega
  · simpa only [sheet_whole] using count.four
  rintro ⟨endp,quiet⟩
  have full : U.length = π+(d-F.length) := by unfold d at *;omega
  have raw := count.raw (Y:=plain Z) clips sl pre src full dl st eq hw hi far
  simpa only [sheet_whole] using raw.two quiet

end Burnside253.Paths.Track

