-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideShape

/-! A prepared seam with a long central periodic fragment covers
less than two cells. Translating that fragment by one cell in either
direction leaves at most ten periods in the two free shoulders. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open FreeGroup (invRev)
variable {m n k j r s c w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O Y : Config m} {S : Finset ℕ}
    {U M V W F G X Z A B C P Q a : Wd m}

theorem GridSlice.long_seam (sl : GridSlice O.w Y.w c s d)
    (word : O.w = U++(A++B++C)++V) (eq : Y.w = F++ten W++G)
    (hw : Primitive W) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (st : s ≤ U.length) (en : U.length+(A++B++C).length ≤ s+(d-c))
    (fa : Fits (nextRoots T hn).set 20 A) (fc : Fits (nextRoots T hn).set 20 C)
    (rt : Selection.Root T k a) (fb : FracPower a B)
    (large : 28*a.length < B.length) :
    (A++B++C).length < 2*W.length := by
  obtain ⟨x,px,whole⟩ := ten_reads hw F G
  have cells := nine_shifts F G W hw.length_pos phase
  unfold ten at eq
  rw [←eq] at whole cells
  have first := sl.order
  simp only [List.length_append] at en ⊢
  have period (i : ℕ) (low : U.length ≤ i)
      (high : i+W.length < U.length+A.length+B.length+C.length) :
      O.w[i]? = O.w[i+W.length]? := by
    have p := sl.copy (i-s) (by omega)
    have q := sl.copy (i-s+W.length) (by omega)
    rw [←Nat.add_assoc,Nat.add_sub_of_le (show s ≤ i by omega)] at q
    rw [Nat.add_sub_of_le (show s ≤ i by omega),whole.at_pos _ (by omega) (by omega)] at p
    rw [←Nat.add_assoc c,whole.at_pos _ (by omega) (by omega),← px,x.periodic,px] at q
    exact p.trans q.symm
  obtain ⟨i,line⟩ := (frac_iff rt.prim (U++A) B (C++V)).mp fb
  have cy : (nextRoots T hn).family.current (lineOf a rt.prim i) := ⟨a,rt,i,rfl⟩
  have rd : Reads O.w (lineOf a rt.prim i) (U.length+A.length)
      (U.length+A.length+B.length) := by
    rw [word]
    simpa only [List.append_assoc,List.length_append] using line
  obtain ⟨y,cy,py,rd⟩ : ∃ y, (nextRoots T hn).family.current y ∧ y.p=a.length ∧
      Reads O.w y (U.length+A.length) (U.length+A.length+B.length) :=
    ⟨_,cy,rfl,rd⟩
  have py0 := y.pos
  have wide : B.length < W.length + y.p := by
    obtain ⟨z,cz,pz,seen⟩ := sl.transfer cy rd (by omega) (by omega)
    have ov := seen.common whole (l:=c+(U.length+A.length-s))
      (r:=c+(U.length+A.length+B.length-s)) le_rfl (by omega) le_rfl (by omega)
    by_contra! bad
    have same : z=x := eq_of_sum ov (by omega)
    subst z
    apply cells.not_line rigid (i:=0) (by change 0 < 9;decide) cz whole
    · simp only [Grid.lo,shifts];omega
    · simp only [Grid.hi,Grid.lo,shifts];omega
  have source := sl.oldBound
  have left : A.length ≤ 10*y.p ∨ A.length+B.length ≤ W.length+10*y.p := by
    by_contra! bad
    let l := max U.length (U.length+A.length-W.length)
    let h := min (U.length+A.length) (U.length+A.length+B.length-W.length)
    have step : l+10*y.p < h := by unfold l h;omega
    obtain ⟨z,cz,pz,same⟩ := (nextRoots T hn).translate cy W.length 0
    have seen : Reads O.w z l h := by
      refine ⟨by omega, by unfold h;omega,?_⟩
      intro t low high
      unfold l at low
      unfold h at high
      have sh := same t
      rw [Nat.zero_add,Nat.add_comm] at sh
      rw [period _ (by omega) (by omega),rd.at_pos _ (by omega) (by omega),sh]
    rw [word] at seen
    have bound := inside fa cz (show Reads (U++A++(B++C++V)) z l h from by
      simpa only [List.append_assoc] using seen)
    unfold l h at *
    omega
  have right : C.length ≤ 10*y.p ∨ B.length+C.length ≤ W.length+10*y.p := by
    by_contra! bad
    let l := max (U.length+A.length+B.length) (U.length+A.length+W.length)
    let h := min (U.length+A.length+B.length+C.length) (U.length+A.length+B.length+W.length)
    have step : l+10*y.p < h := by unfold l h;omega
    obtain ⟨z,cz,pz,same⟩ := (nextRoots T hn).translate cy 0 W.length
    have seen : Reads O.w z l h := by
      refine ⟨by omega, by unfold h;omega,?_⟩
      intro t low high
      unfold l at low
      unfold h at high
      have sh := same (t-W.length)
      rw [Nat.zero_add,Nat.add_sub_of_le (show W.length ≤ t by omega)] at sh
      have f := period (t-W.length) (by omega) (by omega)
      rw [Nat.sub_add_cancel (show W.length ≤ t by omega)] at f
      rw [←f,rd.at_pos _ (by omega) (by omega),sh]
    rw [word] at seen
    have bound := inside fc cz (show Reads (U++A++B++C++V) z l h from by
      simpa only [List.append_assoc] using seen)
    simp only [List.length_append] at bound
    unfold l h at *
    omega
  omega

/-- The ordinary two guards, or a long periodic middle and a guard
on either side. In the second case the other guard is redundant. -/
def GridShape211 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) : Prop :=
  GridShape T one X Z U M V ∨
    ∃ A B C a, M=A++B++C ∧ NoRigid (nextRoots T one) A ∧
      NoRigid (nextRoots T one) B ∧ NoRigid (nextRoots T one) C ∧
      Fits (nextRoots T one).set 20 A ∧ Fits (nextRoots T one).set 20 C ∧
      Selection.Root T k a ∧ FracPower a B ∧ 28*a.length < B.length ∧
      (GridNarrow T M → GridGuard T one X U ∨ GridGuard T one (invRev Z) (invRev V))

theorem GridShape211.impossible (shape : GridShape211 T hn X Z U M V)
    (word : O.w = U++M++V)
    (cp : ClearCopy O Y S j (F.length+r+2*W.length) (5*W.length) s)
    (eq : Y.w = F++ten W++G) (hw : Primitive W) (phase : r ≤ W.length)
    (stream : Stream32 T hn W) (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (left : U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length))
    (right : V.length < O.w.length-(s+5*W.length)+2*W.length ∧
      (GridGuard T hn (invRev Z) (invRev V) → V.length < O.w.length-(s+5*W.length)+W.length)) :
    False := by
  have hp := hw.length_pos
  rcases shape with old_shape|⟨A,B,C,a,parts,ha,hb,hc,fa,fc,rt,fb,large,guard⟩
  · exact old_shape.impossible word cp eq hp phase stream rigid left right
  have cutA := ha.five (P:=U) (Q:=B++C++V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  have cutB := hb.five (P:=U++A) (Q:=C++V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  have cutC := hc.five (P:=U++A++B) (Q:=V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  simp only [List.length_append] at cutB cutC
  have width := congrArg List.length parts
  have total := congrArg List.length word
  simp only [List.length_append] at width total
  have old := cp.oldBound
  have l := left.1
  have r' := right.1
  have lo : s < U.length := by
    by_contra! bad
    have ea := cutA 0 (by decide) (by omega)
    have eb := cutB 1 (by decide) (by omega)
    have ec := cutC 2 (by decide) (by omega)
    omega
  have hi : U.length+M.length < s+5*W.length := by
    by_contra! bad
    have ea := cutA 2 (by decide) l.le
    have eb := cutB 3 (by decide) (by omega)
    have ec := cutC 4 (by decide) (by omega)
    omega
  have small := cp.gridSlice.narrow word stream eq (by omega) (by omega) lo.le (by omega)
  have short := cp.gridSlice.long_seam (word.trans (by rw [parts])) eq hw phase rigid
    (by omega) (by omega) lo.le (by rw [←parts];omega) fa fc rt fb large
  rw [←parts] at short
  rcases guard small with a|a
  · have := left.2 a;omega
  have := right.2 a;omega

end Burnside253.Paths.Track
