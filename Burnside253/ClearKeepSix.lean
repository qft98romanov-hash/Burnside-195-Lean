import Burnside253.NextSeam201
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearTrim
import Burnside253.ClearLimits
import Burnside253.NextWindowMarks

/-! Six successive translations in an active gap. Once the arm ends
before the first three have been traversed, two complete translations
would each spend more than 31 periods on the seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N i j a b c d s w t u B : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {O Z : Config m} {S : Finset ℕ} {p : ℕ → ℕ}
open WindowTurn
structure Trims (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (Y : Config m) (a b B d e f : ℕ) : Prop where
  lo : 11*d ≤ e ∧ e ≤ 21*d
  hi : 11*d ≤ f ∧ f ≤ 21*d
  front : NoSpill (nextRoots T hn) Y.w a B e
  back : NoSpill (nextRoots T hn) (invRev Y.w) (Y.w.length-(b+B)) B f

namespace AtCut
variable {Y : Config m} {U M V : Wd m} {v z q e f : ℕ}
    {g : Cube T D hn N p O} {x : State}

theorem keep (h : AtCut T hn (g.v x) (active N x) q v j a d B z) (hz : 2 ≤ z) :
    ∃ e f s, Trims T hn (g.v x) a (a+z*v) B d e f ∧
      ClearCopy O (g.v x) (active N x) j (a+e) (z*v+B-(e+f)) s := by
  let Y := g.v x
  let S := active N x
  have fst : Bar (nextRoots T hn) Y.w d ⟨a,B⟩ := by
    simpa only [zero_mul,add_zero] using h.bars 0 (Nat.zero_le z)
  have last := h.bars z le_rfl
  have bound : a+z*v+B ≤ Y.w.length := last.bound
  have space := Nat.mul_le_mul_right v hz
  have big := h.wide
  have pd := h.pos
  have gap := h.step
  have rev : Bar (nextRoots T hn) (invRev Y.w) d ⟨Y.w.length-(a+z*v+B),B⟩ :=
    last.mirror g.rules.selected
  obtain ⟨e,el,eh,front,before⟩ : ∃ e, 11*d ≤ e ∧ e ≤ 21*d ∧
      NoSpill (nextRoots T hn) Y.w a B e ∧
      ∀ i ∈ S.filter (· ≤ j), (Y.s i).stop+10*d ≤ a+e := by
    rcases h.clean with full|ends
    · have clean := full 0 (by omega)
      rw [zero_mul,add_zero] at clean
      obtain ⟨e,el,eh,no,bf⟩ := trim_left fst clean (S.filter (· ≤ j)) Y.s (by
        intro i hi
        obtain ⟨src,le⟩ := Finset.mem_filter.mp hi
        exact ⟨_,(g.valid x).bar _ (mem_active.mp src).1,h.gap.1 _ src le⟩)
      exact ⟨e,by omega,eh,no,bf⟩
    refine ⟨_,le_refl _,by omega,noSpill_eighteen fst big,?_⟩
    intro i hi
    obtain ⟨src,le⟩ := Finset.mem_filter.mp hi
    have : (Y.s i).stop ≤ a+d := ends.1 _ src le
    omega
  obtain ⟨f,fl,fh,back,after⟩ : ∃ f, 11*d ≤ f ∧ f ≤ 21*d ∧
      NoSpill (nextRoots T hn) (invRev Y.w) (Y.w.length-(a+z*v+B)) B f ∧
      ∀ i ∈ S.filter (j < ·), ((Y.s i).reflect Y.w.length).stop+10*d ≤ Y.w.length-(a+z*v+B)+f := by
    rcases h.clean with full|ends
    · have backClean := (full z le_rfl).mirror (by decide) rev
      obtain ⟨f,fl,fh,no,af⟩ := trim_left rev backClean (S.filter (j < ·))
          (fun i => (Y.s i).reflect Y.w.length) (by
        intro i hi
        obtain ⟨src,le⟩ := Finset.mem_filter.mp hi
        have bar := (g.valid x).bar _ (mem_active.mp src).1
        exact ⟨_,bar.mirror g.rules.selected,(GapShield.reflect_lt last bar).mpr (h.gap.2 _ src le)⟩)
      exact ⟨f,by omega,fh,no,af⟩
    refine ⟨_,le_refl _,by omega,noSpill_eighteen rev big,?_⟩
    intro i hi
    obtain ⟨src,le⟩ := Finset.mem_filter.mp hi
    have : a+z*v+B ≤ (Y.s i).start+d := ends.2 _ src le
    have ib : (Y.s i).stop ≤ Y.w.length := ((g.valid x).bar _ (mem_active.mp src).1).bound
    rw [Span.end_refl ib]
    omega
  refine ⟨e,f,?_⟩
  suffices ∃ s, ClearCopy O Y S j (a+e) (z*v+B-(e+f)) s by
    obtain ⟨s,cp⟩ := this
    exact ⟨s,⟨⟨el,eh⟩,⟨fl,fh⟩,front,back⟩,cp⟩
  apply (g.reach x).clear_copy g.rules (by omega) (show _ < Y.w.length by omega)
  · intro i hi ij
    have cut : (Y.s i).stop+10*d ≤ a+e := before _ (Finset.mem_filter.mpr ⟨hi,ij⟩)
    refine ⟨a+e-10*d,?_,show (Y.s i).stop ≤ _ by omega⟩
    have gate := ClearGate.part (a:=a+e-10*d) fst
      (by dsimp;omega) (by dsimp [Span.stop];omega)
    rwa [Nat.sub_add_cancel (by omega)] at gate
  · intro i hi ji
    have cut := after _ (Finset.mem_filter.mpr ⟨hi,ji⟩)
    have ib : (Y.s i).stop ≤ Y.w.length := ((g.valid x).bar _ (mem_active.mp hi).1).bound
    rw [Span.end_refl ib] at cut
    refine ⟨_,ClearGate.part last (by dsimp;omega) (by dsimp [Span.stop];omega),?_⟩
    change _ ≤ (Y.s i).start
    omega

/- In a residual seam, the earlier translate cannot enter the right
short piece and the later cannot enter the left piece. -/
set_option maxHeartbeats 800000 in
private theorem distinct_in_seam {F : Roots (Fin m × Bool)} {c : ℕ}
    (seam : Seam F U M V) (first : Bar F (U++M++V) d ⟨a,B⟩)
    (last : Bar F (U++M++V) d ⟨c,B⟩) (big : 30*d < B)
    (left : U.length ≤ a) (right : c+B ≤ U.length+M.length)
    (sep : a+21*d < c) : False := by
  have pos := first.pos
  obtain ⟨_,x,cx,px,rx⟩ := first
  obtain ⟨_,y,cy,py,ry⟩ := last
  change Run _ x a (a+B) at rx
  change Run _ y c (c+B) at ry
  rcases seam with (small|⟨A,C,rfl,fa,fc⟩)|⟨A,G,C,rfl,fa,fc,z,l,r,cz,rz,le,ge,_,_⟩
  · have := inside small cx rx.toReads
    omega
  · have p := inside (P:=U) (Q:=C++V) fa cx
      (show Reads (U++A++(C++V)) x a (a+B) from by simpa only [List.append_assoc] using rx.toReads)
    have q := inside (P:=U++A) (Q:=V) fc cy
      (show Reads (U++A++C++V) y c (c+B) from by simpa only [List.append_assoc] using ry.toReads)
    simp only [List.length_append] at right p q
    omega
  have side (w : Line (Fin m × Bool)) (cw : F.family.current w) (b : ℕ)
      (r₀ : Run (U++(A++G++C)++V) w b (b+B))
      (pw : w.p=d) (lo : U.length ≤ b) (hi : b+B ≤ U.length+(A++G++C).length) :
      l ≤ b+10*w.p ∧ b+B ≤ r+10*w.p := by
    have p := inside (P:=U) (Q:=G++C++V) fa cw
      (show Reads (U++A++(G++C++V)) w b (b+B) from by simpa only [List.append_assoc] using r₀.toReads)
    have q := inside (P:=U++A++G) (Q:=V) fc cw
      (show Reads (U++A++G++C++V) w b (b+B) from by simpa only [List.append_assoc] using r₀.toReads)
    simp only [List.length_append] at p q hi
    omega
  have ax := side x cx _ rx px left (by omega)
  have ay := side y cy _ ry py (by omega) right
  have same (w : Line (Fin m × Bool)) (cw : F.family.current w) (b : ℕ)
      (r₀ : Run (U++(A++G++C)++V) w b (b+B))
      (room : max b l + 11*w.p ≤ min (b+B) r) : b=l := by
    have agr := r₀.common rz.toReads (l:=max b l) (r:=min (b+B) r)
      (by omega) (by omega) (by omega) (by omega)
    have wz : w=z := by
      by_contra ne
      have := (overlap cw cz ne agr).1
      omega
    subst w
    have := z.pos
    have := r₀.contains rz.toReads (by omega) (by omega)
    have := rz.contains r₀.toReads (by omega) (by omega)
    omega
  have xz := same x cx _ rx (by omega)
  have yz := same y cy _ ry (by omega)
  omega

/-- No two distinct bars of these widths can be contained in the seam.
The kept interval includes both blockers even for a bar at its edge. -/
private theorem no_pair (h : AtCut T hn Y S q v j a d B z)
    (tr : Trims T hn Y a (a+z*v) B d e f)
    (cp : ClearCopy O Y S j (a+e) (z*v+B-(e+f)) s)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T hn) U M V)
    (extra : 30*d < B ∨ SplitCenter (nextRoots T hn) M)
    (i r : ℕ) (ir : i < r) (rz : r ≤ z)
    (lo : 21*d ≤ i*v) (hi : r*v + 21*d ≤ z*v)
    (left : U.length ≤ s+(i*v-e)) (right : s+(r*v-e)+B ≤ U.length+M.length) :
    False := by
  have pos := h.pos
  have big := h.wide
  have := tr.lo
  have := tr.hi
  have gap := h.step
  have sep := Nat.mul_lt_mul_of_pos_right ir (show 0 < v by omega)
  have shift := Nat.mul_le_mul_right v (show i+1 ≤ r by omega)
  rw [Nat.succ_mul] at shift
  have first := cp.bar (h.bars i (ir.le.trans rz)) (by omega) (by omega)
  have last := cp.bar (h.bars r rz) (by omega) (by omega)
  rw [word] at first last
  rcases extra with large|split
  · apply distinct_in_seam seam first last large <;> omega
  apply split.not_pair first last <;> dsimp only [Span.stop] <;> omega

/-- In the left orientation the fourth and fifth translates are on the seam. -/
theorem six_left (h : AtCut T hn Y S q v j a d B 5)
    (tr : Trims T hn Y a (a+5*v) B d e f)
    (cp : ClearCopy O Y S j (a+e) (5*v+B-(e+f)) s)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T hn) U M V)
    (early : U.length < s+(2*v+B-22*d))
    (late : s+(5*v+B-(e+f)) ≤ U.length+M.length) : False := by
  have big := h.wide
  have := tr.lo
  have := tr.hi
  have gap := h.step
  apply h.no_pair tr cp word seam (.inl (h.extra (by decide))) 3 4 (by decide) (by decide) <;> omega

/-- In the right orientation take the second and third translates. -/
theorem six_right (h : AtCut T hn Y S q v j a d B 5)
    (tr : Trims T hn Y a (a+5*v) B d e f)
    (cp : ClearCopy O Y S j (a+e) (5*v+B-(e+f)) s)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T hn) U M V)
    (late : s+(5*v+B-(e+f)) < (O.w.length-V.length)+(2*v+B-22*d))
    (early : U.length ≤ s) : False := by
  have big := h.wide
  have := tr.lo
  have := tr.hi
  have gap := h.step
  rw [word,List.length_append,List.length_append] at late
  apply h.no_pair tr cp word seam (.inl (h.extra (by decide))) 1 2 (by decide) (by decide) <;> omega

/-- With eight translates, the arm bounds at both ends leave the
fourth and fifth bars wholly inside the seam. -/
theorem eight (h : AtCut T hn Y S q v j a d B 7)
    (tr : Trims T hn Y a (a+7*v) B d e f)
    (cp : ClearCopy O Y S j (a+e) (7*v+B-(e+f)) s)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T hn) U M V)
    (split : SplitCenter (nextRoots T hn) M)
    (early : U.length < s+(2*v+B-22*d))
    (late : s+(7*v+B-(e+f)) < (O.w.length-V.length)+(2*v+B-22*d)) : False := by
  have big := h.wide
  have := tr.lo
  have := tr.hi
  have gap := h.step
  rw [word,List.length_append,List.length_append] at late
  apply h.no_pair tr cp word seam (.inr split) 3 4 (by decide) (by decide) <;> omega

end AtCut
end Burnside253.Paths.Track
