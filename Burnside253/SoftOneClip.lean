import Burnside253.SoftOneBridge
import Burnside253.SoftRawListGap
-- SPDX-License-Identifier: GPL-3.0-only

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
variable {b' : ℕ}

open Cube (patch)
variable {z N' : ℕ}
/-- The last cell I₀ untouched at a clipped end and the split cell I
yield two disjoint gates. We keep the exact position of the first
gate and the bound on the far edge of the second. -/
theorem GridSlice.last_two (sl : GridSlice D R c π L)
    (cells : Cells R P H) (sub : U <+: P)
    (left : 2 ≤ H.whole c d) (idx : H.ends d < H.size) (edge : H.hi (H.ends d) ≤ L) :
    ∃ A B C, D=A++U++B++U++C ∧ A.length = π+(H.lo (H.ends d-1)-c) ∧
      (A++U++B++U).length ≤ π+(H.hi (H.ends d)-c) := by
  let j := H.ends d-1
  unfold Grid.whole at left
  have succ : j+1 = H.ends d := by unfold j;omega
  have lo := ((H.contains_iff (a:=c) (b:=d) (i:=j)).mpr ⟨by omega,by omega⟩).2.1
  have old : H.starts (H.lo j)=j := by
    apply le_antisymm
    · exact Nat.le_of_not_gt (fun gt => Nat.lt_irrefl _ (H.starts_spec.mp gt).2)
    by_contra! bad
    have := H.starts_spec.mpr ⟨show H.starts (H.lo j) < H.size by omega,
      show H.lo (H.starts (H.lo j)) < H.lo j by
        unfold Grid.lo
        have := Nat.mul_lt_mul_of_pos_right bad (H.pos.trans_le H.fits)
        exact Nat.add_lt_add_left this _⟩
    omega
  have ok := H.ends_spec.mpr ⟨idx,edge⟩
  have small : 2 ≤ H.whole (H.lo j) L := by rw [Grid.whole,old];omega
  have stop : H.lo j ≤ L :=
    ((H.contains_iff (a:=c) (b:=L) (i:=j)).mpr ⟨by omega,by omega⟩).2.2.trans'
      (Nat.le_add_right _ _)
  obtain ⟨A,B,C,w,len,far⟩ := (sl.crop lo stop).initial_two cells sub small
  rw [old,Nat.sub_self,add_zero] at len
  rw [old,succ] at far
  have ord : H.lo j ≤ H.hi (H.ends d) := by
    rw [←succ]
    exact (Nat.le_add_right _ _).trans ((next_cell H j).trans (Nat.le_add_right _ _))
  exact ⟨_,_,_,w,len,by omega⟩

theorem Index.is_mark (ix : Index (nextRoots T one) N p O) (on : On N z) :
    Marks.marked (nextRoots T one).family O.w (O.s z).start (O.s z).stop := by
  obtain ⟨u,hit,sp,_⟩ := ix.label on
  rw [sp]
  exact ⟨u,hit,rfl,(Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order).symm⟩

/-- The last mark beginning before the clipped copy is followed
by both gates, and no next mark starts before the end of I. -/
theorem OneReturn.clipped (h : OneReturn T one X U O.w (mark.sheet F.length) F.length c π L d b)
    (sl : GridSlice O.w R c π L) (eq : R = F++ten W++G)
    (ix : Index (nextRoots T one) N p O) [fw : Directed ix] (clip : c=F.length)
    (on : On N z) (prev : (O.s z).start < π) :
    let H := mark.sheet F.length
    ∃ u A B C v, On N u ∧ z ≤ u ∧ (O.s u).start < π ∧ Selection.Root T k v ∧
      O.w=A++ten v++B++ten v++C ∧ (O.s u).stop ≤ A.length ∧ π ≤ A.length ∧
      (A++ten v).length ≤ π+(H.hi (H.ends d-1)-c) ∧
      (A++ten v++B++ten v).length ≤ π+(H.hi (H.ends d)-c) ∧
      (On N (u+1) → π+(H.hi (H.ends d)-c) < (O.s (u+1)).start) := by
  let H := mark.sheet F.length
  have left : 2 ≤ H.whole c d ∧ ∀ l r, eitherMark (nextRoots T one) O.w X l r →
      r ≤ π+(H.lo (H.ends d-1)-c) ∨ π+(H.hi (H.ends d-1)-c) ≤ l := by
    rcases h.receives with ⟨⟨_,lt,_⟩,_⟩ | ⟨_,counts⟩
    · omega
    exact counts
  have num : H.ends d + 3 < H.size := h.idx
  have ord (j : ℕ) : H.hi j ≤ H.hi (j+1) := (next_cell H j).trans (Nat.le_add_right _ _)
  have last : H.hi (H.ends d) ≤ L :=
    (ord _).trans ((ord _).trans ((ord _).trans h.last))
  obtain ⟨v,root,_,E,_,_,text⟩ := mark.phase_root
  obtain ⟨A,B,C,w,len,high⟩ := sl.last_two (mark.cells eq) (show ten v <+: P from ⟨E,text.symm⟩)
    left.1 (show H.ends d < H.size by omega) last
  let S := (Finset.range (N+1)).filter (fun i => 0 < i ∧ (O.s i).start < π)
  have hit : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le on.2),on.1,prev⟩
  let u := S.max' ⟨_,hit⟩
  obtain ⟨mem,good,lt⟩ := Finset.mem_filter.mp (S.max'_mem ⟨_,hit⟩)
  have live : On N u := ⟨good,Nat.le_of_lt_succ (Finset.mem_range.mp mem)⟩
  have stop := (left.2 _ _ (.inl (ix.is_mark live))).resolve_right (by
    change (O.s u).start < π at lt
    omega)
  refine ⟨u,A,B,C,v,live,Finset.le_max' S z hit,lt,root,w,stop.trans len.ge,
    (Nat.le_add_right _ _).trans len.ge,?_,high,?_⟩
  · have j : c ≤ H.lo (H.ends d - 1) := by
      have count := left.1
      unfold Grid.whole at count
      exact ((H.contains_iff (a:=c) (b:=d) (i:=H.ends d-1)).mpr ⟨by omega,by omega⟩).2.1
    have width : H.width = P.length := (mark.cells eq).width
    have le := (show ten v <+: P from ⟨E,text.symm⟩).length_le
    change (A++ten v).length ≤ π+(H.hi (H.ends d-1)-c)
    change A.length = π+(H.lo (H.ends d-1)-c) at len
    rw [List.length_append,len,Grid.hi];omega
  intro next
  have lb : π ≤ (O.s (u+1)).start := by
    by_contra! bad
    have m' : u+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le next.2),next.1,bad⟩
    exact Nat.not_succ_le_self u (Finset.le_max' S _ m')
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le_sub_right ((ord _).trans (next_cell H _)) _) _)
    (h.clear _ _ (ix.is_mark next) lb)

/-- The statement needed at a clipped end, on two actual cubes. The
whole marked list before z is the same in the two words. The assumption
prev specifies any site beginning before the copy. -/
theorem OneReturn.pair {f : Cube T (withRoots T) one N' p' O'}
    (h : OneReturn T one O'.w U O.w (mark.sheet F.length) F.length c π L d b)
    (sl : GridSlice O.w R c π L) (eq : R = F++ten W++G)
    (ix : Index (nextRoots T one) N p O) [fw : Directed ix] (iy : Index (nextRoots T one) N' p' O') [fy : Directed iy]
    (clip : c=F.length) (on : On N z) (prev : (O.s z).start < π)
    (pre : U <+: O'.w) (src : U <+: O.w)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length) :
    ∃ u K a A B C, z ≤ u ∧ ReturnPair g f u (U++K).length ∧
      (∀ l s, g.w (patch u l s false) u = g.w (patch u l s true) u) ∧
      Ready T (withRoots T) (U++K) A B a C ∧ O'.w=U++K++A++B ∧
      21*a.length ≤ A.length ∧ ReturnGap (nextRoots T one) O'.w π (U++K).length 22 ∧
      (O.s u).start < π ∧
      ∃ Q v, Selection.Root T k v ∧ Q++ten v <+: U++K ∧
      (O'.s u).stop ≤ Q.length ∧ π ≤ (Q++ten v).length ∧
      (On N' (u+1) → (Q++ten v).length ≤ (O'.s (u+1)).start) := by
  obtain ⟨u,Q,D,E,v,live,zu,early,rv,w,stop,lo,before,len,next⟩ := h.clipped sl eq ix clip on prev
  have flat := g.barrier_flat live w rv rv stop (fun act => len.trans (next act).le)
  have e : O.w = Q++ten v++(D++ten v++E) := by simp only [w,List.append_assoc]
  obtain ⟨H,turned,late⟩ := g.single_barrier live e rv stop true
  have ew : (g.v (patch u false true false)).w = H++D++ten v++E := by
    simp only [turned,List.append_assoc]
  obtain ⟨K,a,free,A,B,C,P',J,Z,old,large,_,ready,corr,back,fit⟩ := h.result
  have head : Q++ten v++D++ten v <+: P' := by
    have raw := List.prefix_iff_eq_take.mp (show Q++ten v++D++ten v <+: O.w from ⟨E,w.symm⟩)
    have same := congrArg (List.take (Q++ten v++D++ten v).length) back
    rw [List.take_take,List.take_take,Nat.min_eq_left len] at same
    exact List.prefix_iff_eq_take.mpr (raw.trans same)
  have pair := g.return_pair f ix iy live w ew (stop.trans (by simp only [List.length_append];omega))
    (by rw [List.length_append];omega) rv ready corr old head
  have cut := h.cut
  have ar := h.arm
  have bound : d ≤ L := by
    have early := h.edge.2
    have endp := h.last
    let I := mark.sheet F.length
    have ord (j : ℕ) : I.hi j ≤ I.hi (j+1) := (next_cell I j).trans (Nat.le_add_right _ _)
    exact early.le.trans ((ord _).trans ((ord _).trans ((ord _).trans endp)))
  have gap := GridSlice.return_gap (Y:=plain R) (O:=O) (d:=d) sl pre src
    (by omega) bound st eq clip.ge hi
  have tail : Geometry.Side (nextRoots T one).family O'.w U.length (U++K).length := by
    rw [old,List.length_append]
    simpa only [List.append_assoc] using side_of_free (nextRoots T one) free U (A++B)
  let I := mark.sheet F.length
  have untouched : 2 ≤ I.whole c d ∧ ∀ l r, eitherMark (nextRoots T one) O.w O'.w l r →
      r ≤ π+(I.lo (I.ends d-1)-c) ∨ π+(I.hi (I.ends d-1)-c) ≤ l := by
    rcases h.receives with ⟨⟨_,lt,_⟩,_⟩ | ⟨_,counts⟩
    · omega
    exact counts
  have num := untouched.1
  unfold Grid.whole at num
  have older := (I.ends_spec.mp (show I.ends d-1 < I.ends d by omega)).2
  change (Q++ten v).length ≤ π+(I.hi (I.ends d-1)-c) at before
  have bound' : (Q++ten v).length ≤ U.length := by omega
  have prefix' : Q++ten v <+: U := List.prefix_of_prefix_length_le
    (show Q++ten v <+: O.w from ⟨_,e.symm⟩) src bound'
  refine ⟨_,_,_,_,_,_,zu,pair,flat,ready,old,large,gap.append (ReturnGap.side tail),early,
    Q,v,rv,prefix'.trans (List.prefix_append _ _),?_,by rw [List.length_append];omega,?_⟩
  · rw [←(pair.marks _ live.1 le_rfl).1];exact stop
  intro act
  by_contra! bad
  have first := (untouched.2 _ _ (.inr (iy.is_mark act))).resolve_right (by omega)
  have wid : I.lo (I.ends d-1) < I.hi (I.ends d-1) := Nat.lt_add_of_pos_right I.pos
  have prevStart : c ≤ I.lo (I.ends d-1) :=
    ((I.contains_iff (a:=c) (b:=d) (i:=I.ends d-1)).mpr ⟨by omega,by omega⟩).2.1
  obtain ⟨_,ea⟩ := pre
  obtain ⟨_,eb⟩ := src
  obtain ⟨real,same,_⟩ := iy.prefix_site ix ea.symm eb.symm act (by omega)
  have nx := next real
  rw [same] at bad
  simp only [List.length_append] at len bad
  omega

end Burnside253.Paths.Track
