import Burnside253.SoftProtectLoss
-- SPDX-License-Identifier: GPL-3.0-only

/-! A common tail with different predecessors. Choose the phase right at
the start of the common tail, retaining its literal left extension in the
donor. The same extension is blocked in the receiving word. -/
namespace Burnside253.Paths.Track.Protect
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {L P Y A U R b c K S E : Wd m}

/-- The two halves of a fractional power are respectively a suffix
and prefix of a single phased power of the same selected root. -/
theorem donor_phase (hn : 1 ≤ n) (rt : Selection.Root T k b)
    (read : FracPower b (Y++K)) :
    ∃ c N, Selection.Root T k c ∧ c.length=b.length ∧
      Y <:+ (List.replicate N c).flatten ∧ K <+: (List.replicate N c).flatten := by
  obtain ⟨j,N,C,h⟩ := S44b.frac_prefix_rot rt.prim.length_pos read
  have rx := rt.rotate hn le_rfl j
  have eq : K++C++Y = (List.replicate N ((b.rotate j).rotate Y.length)).flatten := by
    rw [←L515.pow_rotate rx.prim.length_pos,←h,List.append_assoc Y K C,
      List.rotate_append_length_eq]
  refine ⟨_,N,rx.rotate hn le_rfl _,by simp only [List.length_rotate],
    ⟨_,eq⟩,⟨C++Y,?_⟩⟩
  rw [←List.append_assoc,eq]

/-- Two left extensions on the same phase have a common last letter
unless one is empty. A reduced junction excludes that common letter. -/
theorem donor_block (red : FreeGroup.reduce (P++invRev L) = P++invRev L)
    (endp : Y <:+ P) (live : 0 < Y.length)
    (prev : Y <:+ (List.replicate N c).flatten)
    (head : E <:+ L) (alt : E <:+ (List.replicate M c).flatten) : E = [] := by
  have first : Y <:+ (List.replicate (M+N) c).flatten :=
    prev.trans (by rw [flatten_replicate_add];exact List.suffix_append _ _)
  have second : E <:+ (List.replicate (M+N) c).flatten :=
    alt.trans (by rw [Nat.add_comm M,flatten_replicate_add];exact List.suffix_append _ _)
  have apart {W : Wd m} (hP : W <:+ P) (hL : W <:+ L) : W.length ≤ 0 := by
    apply S71d.cancel_bound (X:=[]) (B:=invRev L) (V:=invRev L)
      (by simp : P=P++[]) (by simp) (FreeGroup.IsReduced.of_reduce_eq red) hP
    rwa [FreeGroup.invRev_invRev]
  rcases le_total E.length Y.length with left|right
  · have sub := (List.suffix_of_suffix_length_le second first left).trans endp
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (apart sub head))
  have sub := (List.suffix_of_suffix_length_le first second right).trans head
  exact (Nat.not_le_of_gt live (apart endp sub)).elim

/-- Maximal extension, with both the original `K` and its left phase retained.
The quantitative argument uses only the old canonical word and the
doubled bound n+44 for readings in it. -/
theorem donor_extend (lb : 106 ≤ n) (fixed : Strip T (withRoots T) 44 A)
    (pre : L++K <+: A) (red : FreeGroup.reduce (P++invRev L) = P++invRev L)
    (rt : Selection.Root T k b) (read : FracPower b (Y++K))
    (wide : 11*b.length ≤ K.length) (cost : Y.length ≤ n*b.length)
    (endp : Y <:+ P) (live : 0 < Y.length) :
    ∃ U R c S, A=L++U++R ∧ Ready T (withRoots T) L U R c S ∧
      K <+: U ∧ 2*U.length ≤ (n+44)*c.length ∧
      invRev Y <+: invRev (List.replicate n c).flatten ∧ c.length=b.length := by
  have hn : 1 ≤ n := by omega
  obtain ⟨c,N,rc,per,prev,next⟩ := donor_phase hn rt read
  have fr : FracPower c K := ⟨N,next.isInfix⟩
  have fit := fixed.2
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit
  have size := fit c rc K (List.infix_append_right.trans pre.isInfix) fr
  have floor := Nat.mul_le_mul_right c.length lb
  have base : K <+: (List.replicate n c).flatten :=
    S44b.prefix_pow_comparable next (List.prefix_refl _)
      (by rw [length_flatten_replicate];rw [Nat.add_mul] at size;omega)
  obtain ⟨tail,ht⟩ := base
  obtain ⟨D,hd⟩ := pre
  have current := (at_root (D:=withRoots T) rfl hn).mpr rc
  obtain ⟨H,E,J,R,eh,ed,mx⟩ :=
    extend_occ ((setData T (withRoots T)).toTower.ctxS (k+1) 10) L K D ⟨c,current,fr⟩
  obtain ⟨a,ha,occ⟩ := mx.1
  obtain ⟨M,left,right,reach,_⟩ := Paths.align hn rc ((at_root (D:=withRoots T) rfl hn).mp ha)
    (L:=[]) (by simpa using ht : []++K++tail=(List.replicate n c).flatten)
    (by omega) occ
  rw [List.append_nil] at left
  have nil := donor_block red endp live prev (show E <:+ L from ⟨H,eh.symm⟩) left
  subst E
  rw [List.append_nil] at eh
  subst H
  rw [List.nil_append] at reach mx
  have word : A=L++(K++J)++R := by rw [←hd,ed];simp only [List.append_assoc]
  have len := fit c rc _ (by rw [word];exact List.infix_append_right.trans List.infix_append_left) reach
  obtain ⟨V,hv⟩ := right
  have pw : K++J <+: (List.replicate (n+M) c).flatten :=
    ⟨V,by rw [flatten_replicate_add,←ht,List.append_assoc,List.append_assoc,hv]⟩
  have lim := len
  rw [Nat.add_mul] at lim
  obtain ⟨S,hs⟩ := S44b.prefix_pow_comparable pw
    (List.prefix_refl (List.replicate n c).flatten) (by rw [length_flatten_replicate];omega)
  refine ⟨_,_,_,_,word,⟨by rw [←word];exact fixed.1,rc,mx,hs,by rw [List.length_append];omega,
    by omega⟩,List.prefix_append _ _,len,?_,per⟩
  have inv := prefix_invRev_of_suffix prev
  rw [S41.invRev_pow] at inv ⊢
  exact S44b.prefix_pow_comparable inv (List.prefix_refl _)
    (by rw [length_flatten_replicate,FreeGroup.invRev_length,FreeGroup.invRev_length,per];exact cost)

/-- The receiving arm of the common tail, with exact backward letters
for the complementary extension. No fixedness assumption on the donor
is needed once its reading and its predecessor are specified. -/
theorem donor_ready (lb : 146 ≤ n) (fixed : A ∈ Decided.fixedWords T)
    (pre : L++K <+: A) (red : FreeGroup.reduce (P++invRev L) = P++invRev L)
    (rt : Selection.Root T k b) (read : FracPower b (Y++K))
    (wide : 21*b.length ≤ K.length) (cost : Y.length ≤ 22*b.length)
    (endp : Y <:+ P) (live : 0 < Y.length) :
    ∃ U R c S, A=L++U++R ∧ Ready T (withRoots T) L U R c S ∧
      21*c.length ≤ U.length ∧ 2*U.length ≤ (n+44)*c.length ∧
      invRev Y <+: invRev (List.replicate n c).flatten ∧ c.length=b.length := by
  obtain ⟨U,R,c,S,word,h,pref,high,back,per⟩ :=
    donor_extend (by omega) (TailChart.fixed_strip lb fixed) pre red rt read
      (by omega) (cost.trans (Nat.mul_le_mul_right _ (by omega))) endp live
  exact ⟨U,R,c,S,word,h,by rw [per];exact wide.trans pref.length_le,high,back,per⟩

end Burnside253.Paths.Track.Protect
