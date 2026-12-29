-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FlexInit
import Burnside253.Pin

/-! When a turn preserves both the length and the exterior, it also
preserves the phase test, even for intervals shorter than 52 periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar Rich)
open FreeGroup (invRev)
variable {m n k N i j t d q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J : Span} {O X : Config m} {s : Finset ℕ}

theorem Front.rich_same (h : Front q d A B I J) (a : Rich F A q I)
    (b : Bar F B q J) (w : I.width = J.width) : Rich F B q J := by
  have st := h.same
  have eq := h.full
  rw [←st] at eq
  have wide := a.width
  obtain ⟨x,_,px,rx,r⟩ := a
  obtain ⟨_,y,c,py,ry⟩ := b
  have same : Match x y I.start q := by
    intro i l u
    have hi : i < I.start+10*q := by omega
    have pre : A[i]? = B[i]? := by
      have z := congrArg (fun v => v[i]?) eq
      simpa only [List.getElem?_take_of_lt hi] using z
    exact Option.some.inj ((rx.at_pos i l (by unfold Span.stop;omega)).symm.trans
      (pre.trans (ry.at_pos i (by omega) (by unfold Span.stop;omega))))
  have ex := eq_of_one same (px.trans py.symm) px.le
  exact ⟨y,c,py,ry,by rw [←ex,← Span.eq st w];exact r⟩

theorem Back.rich_same (h : Back q d A B I J) (a : Rich (nextRoots T hn) A q I)
    (b : Bar (nextRoots T hn) B q J) (w : I.width = J.width) :
    Rich (nextRoots T hn) B q J := by
  have r := rich_mirror (Front.rich_same h (rich_mirror a)
    (b.mirror (D:=Burnside253.Step.withRoots T) rfl) w)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice b.bound] at r

theorem Reach.rich_untouched (h : Reach T D hn N p O s X) (ix : Index (nextRoots T hn) N p O)
    (hi : On N i) (off : ∀ j ∈ s, j+1 < i ∨ i+1 < j) :
    Rich (nextRoots T hn) X.w (p i) (X.s i) := by
  induction h with
  | base valid => exact ix.rich hi
  | @turn s A B j prev hj fresh valid move ih =>
    have old := ih (fun t ht => off t (Finset.mem_insert_of_mem ht))
    rcases off j (Finset.mem_insert_self j s) with lt|lt
    · have f := move.right i hi (by omega)
      apply Back.rich_same f old (valid.bar _ hi)
      have g := Front.gain f
      have l := Front.loss f
      simp only [Span.width_reflect,cost,ne_of_lt lt,↓reduceIte] at g l
      omega
    · have f := move.left i hi (by omega)
      apply f.rich_same old (valid.bar _ hi)
      have g := f.gain
      have l := f.loss
      simp only [cost,ne_of_lt lt,↓reduceIte] at g l
      omega

theorem Cube.rich_unmoved (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    {x : Descending.State} (hi : On N i) (left : i-1 ∉ active N x)
    (right : i+1 ∉ active N x) : Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) := by
  by_cases on : i ∈ active N x
  · have low := (g.valid x).turned i hi on
    simp only [debt,ite_eq_right left,ite_eq_right right,Nat.add_zero] at low
    have mark : g.mark x i 47 := Marked.of_long ((g.valid x).bar _ hi) (by omega)
    obtain ⟨z,c,per,r,m⟩ := mark
    exact ⟨z,c,per,r,by rw [←per] at m; exact m⟩
  apply (g.reach x).rich_untouched ix hi
  intro j hj
  have l : i-1 ≠ j := fun e => left (e.symm ▸ hj)
  have r : i+1 ≠ j := fun e => right (e.symm ▸ hj)
  have c : i ≠ j := fun e => on (e.symm ▸ hj)
  omega

end Burnside253.Paths.Track
