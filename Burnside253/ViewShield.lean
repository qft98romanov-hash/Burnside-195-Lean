-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewRight
import Burnside253.RichStable

/-! A tenth power between the last two images in an arbitrary cube
state protects the full 52 periods of the last image. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k d r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {P Q b A B : Wd m} {I J K : Span} {hn : 1 ≤ n}

/-- A bar preceding a separator in the output persists in the input,
including its right blocker. The separator need not be in the input. -/
theorem Square.Side.output_keep_before (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k)
    (e : B = P++ten b++Q) (hb : Selection.Root T k b)
    (endp : (P++ten b).length ≤ J.start)
    (bar : Bar (nextRoots T hn) B r K) (before : K.stop ≤ P.length) :
    Bar (nextRoots T hn) A r K := by
  obtain ⟨L,W,R,a,S,X,G,Y,w,f,_,rfl,rfl,_,st',_⟩ := ed
  obtain ⟨_,_,l,_,_,_,ch,_,lo,_⟩ := w.left_change_plus sel f
  have safe : P.length < l := by
    obtain ⟨u,h⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
    rw [← e] at h
    rw [List.length_append,st'] at endp
    by_contra! cut
    have cur : (nextRoots T w.pos).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
    have impossible := ch.newSide.bound cur h cut (endp.trans lo)
    rw [ten,length_flatten_replicate] at impossible
    exact (lt_irrefl _) impossible
  obtain ⟨⟨wide,closed⟩,x,cx,per,run⟩ := bar
  have protect : Closed (nextRoots T hn) (L++W++R) K.start K.stop := by
    intro y i j cy read lo hi
    have ord := run.order
    have le : l ≤ (X++G++Y).length := ch.newCut.trans (ch.newRead.order.trans ch.newRead.bound)
    have cp := (read.restrict (a:=i) (b:=min j l) le_rfl (by omega) (min_le_left ..)).copy
      ch.same (min_le_right ..) le
    have := closed cy cp lo (by omega)
    omega
  exact ⟨⟨wide,protect⟩,x,cx,per,run.copy (fun i lt => (ch.same i lt).symm)
    (before.trans_lt safe) (ch.oldCut.trans (ch.old.order.trans ch.old.bound))⟩

namespace Track
variable {N i j : ℕ} {p : ℕ → ℕ} {O C Z : Config m}

/-- Reflect the forward side. Its output cut now protects the entire
right-hand image from the separator onwards. -/
theorem Step.output_shield (ed : Step T D hn N p j C Z)
    (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p C) (out : Ordered (nextRoots T hn) N p Z)
    (hi : On N i) (lt : j < i)
    (e : Z.w = P++ten b++Q) (hb : Selection.Root T k b)
    (before : (Z.s j).stop ≤ P.length) (after : (P++ten b).length ≤ (Z.s i).start) :
    ((C.s i).reflect C.w.length) = ((Z.s i).reflect Z.w.length) := by
  have eq : invRev Z.w = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have target := out.bar _ hi
  have survived := (ed.side.mirror sel).output_keep_before sel eq (hb.inverse le_rfl)
    (by simp only [Span.reflect,e,List.length_append,FreeGroup.invRev_length,ten,
          length_flatten_replicate];omega)
    (target.mirror sel) (by
      rw [Span.end_refl target.bound,e,List.length_append,FreeGroup.invRev_length]
      omega)
  exact (((old.bar _ hi).mirror sel).inject survived (ed.right _ hi lt).same).1

namespace Cube
variable (g : Cube T D hn N p O) {x : Descending.State}

/-- The penultimate turn can be undone without any loss at the final
site. No conditions on the other bits, including the last bit. -/
theorem view_shield (ix : Index (nextRoots T hn) N p O) (last : On N N) (hj : On N j) (near : j+1 = N)
    (e : (g.v x).w = P++ten b++Q) (hb : Selection.Root T k b)
    (before : ((g.v x).s j).stop ≤ P.length)
    (after : (P++ten b).length ≤ ((g.v x).s N).start) :
    Square.Rich (nextRoots T hn) (g.v x).w (p N) ((g.v x).s N) := by
  have full (y : Descending.State) (off : y j = false) :
      Square.Rich (nextRoots T hn) (g.v y).w (p N) ((g.v y).s N) := by
    have left : N-1 ∉ active N y := by rw [show N-1=j by omega];simp [off]
    have right : N+1 ∉ active N y := fun h => by have := (mem_active.mp h).1.2;omega
    exact g.rich_unmoved ix last left right
  cases bit : x j with
  | false => exact full x bit
  | true =>
    have ed := g.pair hj x
    rw [← bit,Function.update_eq_self] at ed
    have shield := ed.output_shield g.rules.selected (g.valid _).toOrdered (g.valid x).toOrdered
      last (by omega) e hb before after
    have width := congrArg Span.width shield
    simp only [Span.width_reflect] at width
    exact Back.rich_same (ed.right _ last (by omega)) (full _ (Function.update_self ..)) ((g.valid x).bar _ last) width

end Cube
end Track
end Burnside253.Paths
