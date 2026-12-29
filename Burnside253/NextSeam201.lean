-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextWindowHub
import Burnside253.NextWindowPath
import Burnside253.NextWindowMarks

/-! Two distinct bars of equal period cannot each occupy more than
twenty-one periods of a seam consisting of two free pieces and a
single central fragment.  The central fragment need not be maximal. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
variable {m q : ℕ} {D : Roots (Fin m × Bool)} {U M V A G B : Wd m} {I J : Span}

def SplitCenter (D : Roots (Fin m × Bool)) (M : Wd m) : Prop :=
  ∃ A G B, M=A++G++B ∧ Fits D.set 20 A ∧ Fits D.set 20 B ∧
    (Fits D.set 20 G ∨ ∃ a, a ∈ D.set ∧ FracPower a G)

private theorem touches (fa : Fits D.set 20 A) (fb : Fits D.set 20 B)
    {x : Line (Fin m × Bool)} (cx : D.family.current x) (px : x.p=q)
    (rx : Run (U++(A++G++B)++V) x I.start I.stop)
    (use : max I.start U.length + 21*q < min I.stop (U.length+(A++G++B).length)) :
    max I.start (U.length+A.length) + q < min I.stop (U.length+A.length+G.length) ∧
    (I.stop ≤ U.length+A.length+G.length ∨ U.length+A.length ≤ I.start →
      max I.start (U.length+A.length) + 11*q < min I.stop (U.length+A.length+G.length)) := by
  have fst := inside (P:=U) (Q:=G++B++V) fa cx
    (show Reads (U++A++(G++B++V)) x I.start I.stop from
      by simpa only [List.append_assoc] using rx.toReads)
  have snd := inside (P:=U++A++G) (Q:=V) fb cx
    (show Reads (U++A++G++B++V) x I.start I.stop from
      by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at fst snd use
  omega

theorem SplitCenter.not_pair (seam : SplitCenter D M)
    (first : Bar D (U++M++V) q I) (last : Bar D (U++M++V) q J)
    (lt : I.start < J.start) (gt : I.stop < J.stop)
    (use : max I.start U.length + 21*q < min I.stop (U.length+M.length))
    (use' : max J.start U.length + 21*q < min J.stop (U.length+M.length)) : False := by
  obtain ⟨A,G,B,rfl,fa,fb,fg⟩ := seam
  obtain ⟨_,x,cx,px,rx⟩ := first
  obtain ⟨_,z,cz,pz,rz⟩ := last
  have ov := (rx.ordered_overlap rz cx cz lt gt).2.2.2 (by omega)
  obtain ⟨l,f⟩ := touches (I:=I) fa fb cx px rx use
  obtain ⟨r,g⟩ := touches (I:=J) fa fb cz pz rz use'
  specialize f (.inl (by omega))
  specialize g (.inr (by omega))
  rcases fg with fg|⟨a,ha,frac⟩
  · have := inside (P:=U++A) (Q:=B++V) fg cx
      (show Reads (U++A++G++(B++V)) x I.start I.stop from
        by simpa only [List.append_assoc] using rx.toReads)
    rw [List.length_append] at this
    omega
  obtain ⟨t,rd⟩ := (frac_iff (D.primitive _ ha) (U++A) G (B++V)).mp frac
  let y := lineOf a (D.primitive _ ha) t
  have cy : D.family.current y := ⟨a,ha,t,rfl⟩
  have ry : Reads (U++(A++G++B)++V) y (U.length+A.length) (U.length+A.length+G.length) := by
    simpa only [List.append_assoc,List.length_append] using rd
  have xy : x=y := by
    by_contra ne
    have agr := rx.common ry (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
    have := (Geometry.overlap cx cy ne agr).1
    omega
  subst x
  exact rx.right (ry.at_pos I.stop (by omega) (by omega))

theorem SplitCenter.not_pair32 (seam : SplitCenter D M)
    (first : Bar D (U++M++V) q I) (last : Bar D (U++M++V) q J)
    (lt : I.start < J.start) (gt : I.stop < J.stop)
    (wide : 53*q < I.width) (wide' : 53*q < J.width)
    (low : U.length < I.start+32*q) (high : J.stop < U.length+M.length+32*q) :
    False := by
  obtain ⟨_,x,cx,px,rx⟩ := id first
  obtain ⟨_,z,cz,pz,rz⟩ := id last
  have ov := (rx.ordered_overlap rz cx cz lt gt).2.2.2 (by omega)
  exact seam.not_pair first last lt gt (by unfold Span.stop at *;omega)
    (by unfold Span.stop at *;omega)

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {D : Roots (Fin m × Bool)} {L A G B R M : Wd m}

/-- The middle cannot contain the central thirty periods of a
clean 87-period interval of a maximal current reading. -/
def ClearCross (D : Roots (Fin m × Bool)) (L M R : Wd m) : Prop :=
  ∀ (x : Line (Fin m × Bool)) (s t a : ℕ), D.family.current x →
    Run (L++M++R) x s t → s ≤ a → a+87*x.p ≤ t → x.clean a →
    L.length < a+30*x.p → a+60*x.p < L.length+M.length → False

def ClearSpans (D : Roots (Fin m × Bool)) (P Q X : Wd m) : Prop :=
  ∃ L M R, X=L++M++R ∧ L <+: P ∧ R <:+ Q ∧ ClearCross D L M R

def CheapInput (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z Y : Wd m) : Prop :=
  205 ≤ n ∨ ClearSpans (nextRoots T one) X Z Y

theorem ClearCross.of_fit (f : Fits D.set 60 M) : ClearCross D L M R := by
  intro x s t a cx rx l r _ lo hi
  have := inside f cx rx.toReads
  have hp := x.pos
  omega

/-- When a clean 87-period interval crosses the seam, its middle
ten periods lie in the central fragment, independently of its root. -/
theorem center_ten (fa : Fits D.set 20 A) (fb : Fits D.set 20 B)
    {x : Line (Fin m × Bool)} {s t a : ℕ} (cx : D.family.current x)
    (rx : Run (L++(A++G++B)++R) x s t) (l : s ≤ a) (r : a+87*x.p ≤ t)
    (lo : L.length < a+30*x.p) (hi : a+60*x.p < L.length+(A++G++B).length) :
    L.length+A.length < a+40*x.p ∧ a+50*x.p < L.length+A.length+G.length := by
  have fst := inside (P:=L) (Q:=G++B++R) fa cx
    (show Reads (L++A++(G++B++R)) x s t from
      by simpa only [List.append_assoc] using rx.toReads)
  have snd := inside (P:=L++A++G) (Q:=R) fb cx
    (show Reads (L++A++G++B++R) x s t from
      by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at fst snd hi
  have hp := x.pos
  omega

theorem WideSeamAt.clear (h : WideSeamAt 76 D L M R) : ClearCross D L M R := by
  obtain ⟨A,G,B,rfl,fa,fb,y,u,v,cy,ry,p,q,_,len⟩ := h
  intro x s t a cx rx l r clean lo hi
  obtain ⟨g,h⟩ := center_ten fa fb cx rx l r lo hi
  have agree := rx.common ry.toReads (l:=a+40*x.p) (r:=a+50*x.p)
    (by omega) (by omega) (by omega) (by omega)
  have xy : x=y := by
    by_contra ne
    exact agree.no_clean_left cx cy ne le_rfl (by omega) ((x.clean_mul a 40).mpr clean)
  subst y
  have := x.pos
  have := rx.coincide ry (by omega) (by omega)
  omega

end Burnside253.Paths.WindowTurn
