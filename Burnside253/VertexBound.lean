-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairMarks

/-! Bounds and internal marks on a framed periodic block.
A single occurrence of a selected tenth power inside one period
rules out every long crossing, including a crossing of larger period.
No assumption on the two outside words is used. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open Geometry Windows Marks LocalGeometry Paths

variable {m n i K q s e : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
    {E : Roots (Fin m × Bool)} {a b L U V : Wd m} {x : Line (Fin m × Bool)}
    {u : Mark (Fin m × Bool)}

/-- Fine–Wilf with the actual new normal subgroup, before any choice
of the new canonical language. -/
theorem selected_read {Z : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
    (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel Z i)
    (live : FreeGroup.mk a ^ n ∉ relN (setData Z D).Rel (i+1))
    (root : Selection.Root Z i b) (fa : FracPower a V) (fb : FracPower b V) :
    V.length < a.length+b.length := by
  obtain ⟨_,sub⟩ := fa
  by_contra! long
  obtain ⟨j,r,eq⟩ := fw_power root.prim (ne_nil_of_pow_not_mem live) fb sub long
  apply live
  rw [eq]
  apply pow_mem_of_root (l:=i+1) le_rfl
  rw [setData_rel_succ,sel,Selection.root_iff hn]
  exact root.rotate hn le_rfl j

/-- A run with 52 clean cuts cannot lie inside a primitive
periodic block of period at most 46 times its own period. -/
theorem rich_bound {α : Type} {x y : Line α} {s t : ℕ}
    (rich : x.rich s t) (hit : Match x y s (t-s)) (fine : t < s+y.p+x.p) :
    46*x.p < y.p := by
  obtain ⟨a,lo,hi,clean⟩ := rich
  have pos := x.pos
  by_contra! bad
  by_cases eq : y.p = 46*x.p
  · have per := y.shift_bound (r:=a) x.pos (by
      intro j l r
      by_cases sm : j+x.p < a+y.p
      · rw [←hit _ (by omega) (by omega),←hit _ (by omega) (by omega),x.periodic]
      let z := j+x.p-y.p
      have add : z+y.p = j+x.p := Nat.sub_add_cancel (by omega)
      rw [←add,y.periodic,←hit _ (by unfold z;omega) (by unfold z;omega),
        ←hit _ (by omega) (by omega)]
      rw [show j=z+46*x.p by omega,periodic_add_mul x.periodic])
    omega
  let d := 46*x.p-y.p
  apply clean d (by unfold d;omega) (by unfold d;omega)
  intro j lt
  have p : a+x.p+j-d+46*x.p=a+j+y.p := by unfold d;omega
  rw [← periodic_add_mul x.periodic (a+x.p+j-d) 46,p,
    hit _ (by omega) (by unfold d at lt;omega),y.periodic,
    hit _ (by omega) (by unfold d at lt;omega)]

theorem rich_block (pa : Primitive a)
    (ok : Marks.Good E.family (L ++ (List.replicate q a).flatten ++ U) u)
    (l : L.length ≤ u.start) (r : u.stop ≤ L.length+q*a.length)
    (fine : u.stop < u.start+a.length+u.line.p) : 46*u.line.p < a.length := by
  have txt : FracPower a (List.replicate q a).flatten := ⟨q,List.infix_refl _⟩
  obtain ⟨j,block⟩ := (frac_iff pa L _ U).mp txt
  rw [length_flatten_replicate] at block
  exact rich_bound ok.rich (ok.run.common block le_rfl l le_rfl r) fine

namespace Frame

/-- Exact clipping at both endpoints.  The first bound is Fine–Wilf.
For the second, the first ten copies of the selected root in the
frame give a forbidden pattern recurring along the entire block. -/
theorem clip (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hq : 1 ≤ q) (hk : 31 ≤ K) (pa : Primitive a)
    (cur : E.family.current x)
    (read : Reads (L ++ (List.replicate q a).flatten ++ U) x s e) :
    let d := min e (L.length+q*a.length) - max s L.length
    d < a.length+x.p ∧ d+1 < 2*a.length := by
  obtain ⟨b,hb,small,pre,_⟩ := h
  have root : b ∈ E.set := eq.symm ▸ hb
  have pos := (E.primitive b root).length_pos
  have short : 10*b.length < a.length :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 10 ≤ K-1)) small
  have txt : FracPower a (List.replicate q a).flatten := ⟨q,List.infix_refl _⟩
  obtain ⟨r,block⟩ := (frac_iff pa L _ U).mp txt
  rw [length_flatten_replicate] at block
  have first := S41.pow_prefix_pow a hq
  rw [S41.pow_one] at first
  obtain ⟨H,word⟩ := ((S41.pow_prefix_pow b (by omega : 10 ≤ K-21)).trans pre).trans first
  obtain ⟨z,tag⟩ := (frac_iff (E.primitive b root) L _ (H++U)).mp
    (show FracPower b (List.replicate 10 b).flatten from ⟨10,List.infix_refl _⟩)
  rw [length_flatten_replicate,← List.append_assoc _ H U,List.append_assoc L,word] at tag
  let w := lineOf b (E.primitive b root) z
  let v := lineOf a pa r
  have cw : E.family.current w := ⟨b,root,z,rfl⟩
  have pw : w.p = b.length := rfl
  have pv : v.p = a.length := rfl
  have head : Match w v L.length (10*w.p) := by
    have len := Nat.mul_le_mul_right a.length hq
    rw [one_mul] at len
    have start := tag.common block le_rfl le_rfl le_rfl (by omega)
    rw [Nat.add_sub_cancel_left] at start
    exact start
  have ne : v ≠ x := by
    intro bad
    apply E.family.exclude cw cur (by rw [← bad,pv,pw];omega) L.length L.length
    intro j hj
    rw [← bad]
    exact head _ (by omega) (by omega)
  let d := min e (L.length+q*a.length) - max s L.length
  have hit : Match v x (max s L.length) d :=
    block.common read (le_max_right ..) (le_max_left ..) (min_le_right ..) (min_le_left ..)
  have fine : d < v.p+x.p := Nat.lt_of_not_ge fun bad => ne (eq_of_sum hit bad)
  have hard := special_overlap cw cur ne head hit
  change d < a.length+x.p ∧ d+1 < 2*a.length
  omega


/-- A mark starting at least two periods before the end stays inside.
Its own period is actually less than 1/52 of the block period. -/
theorem bound (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hk : 31 ≤ K) (pa : Primitive a)
    (hit : u ∈ Marks.all E.family (L ++ (List.replicate q a).flatten ++ U))
    (left : L.length ≤ u.start) (right : u.start+2*a.length ≤ L.length+q*a.length) :
    u.stop < L.length+q*a.length ∧ u.width < a.length+u.line.p ∧
    u.width+1 < 2*a.length ∧ 46*u.line.p < a.length := by
  have hq : 1 ≤ q := by
    have pos := pa.length_pos
    by_contra! bad
    rw [show q = 0 by omega,zero_mul] at right
    omega
  have ok := mem_iff.mp hit
  obtain ⟨fine,hard⟩ := h.clip eq hq hk pa ok.current ok.run.toReads
  have long := ok.long
  have := rich_block pa ok (by omega) (by omega) (by omega)
  unfold Mark.width
  omega

/-- Symmetric estimate at the left endpoint; the same directed
reading can be used without reversing the word. -/
theorem bound_stop (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hk : 31 ≤ K) (pa : Primitive a)
    (hit : u ∈ Marks.all E.family (L ++ (List.replicate q a).flatten ++ U))
    (left : L.length+2*a.length ≤ u.stop) (right : u.stop ≤ L.length+q*a.length) :
    L.length < u.start ∧ u.width < a.length+u.line.p ∧
    u.width+1 < 2*a.length ∧ 46*u.line.p < a.length := by
  have hq : 1 ≤ q := by
    have pos := pa.length_pos
    by_contra! bad
    rw [show q = 0 by omega,zero_mul] at right
    omega
  have ok := mem_iff.mp hit
  obtain ⟨fine,hard⟩ := h.clip eq hq hk pa ok.current ok.run.toReads
  have long := ok.long
  have := rich_block pa ok (by omega) (by omega) (by omega)
  unfold Mark.width
  omega

/-- The second seam already suffices for an interior mark. Its two
blockers are internal even in a cube. -/
theorem inner (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hq : 3 ≤ q) (hk : 52 ≤ K) (pa : Primitive a) :
    ∃ u ∈ Marks.all E.family (L ++ (List.replicate q a).flatten ++ U),
      L.length < u.start ∧ u.stop < L.length+q*a.length ∧
      K*u.line.p ≤ u.width ∧ u.width < a.length+u.line.p ∧
      u.start+21*u.line.p ≤ L.length+2*a.length ∧
      L.length+2*a.length+(K-21)*u.line.p ≤ u.stop := by
  obtain ⟨b,hb,lt,⟨G,eg⟩,⟨F,ef⟩⟩ := h
  have root : b ∈ E.set := eq.symm ▸ hb
  have pos := (E.primitive b root).length_pos
  let P := L ++ a ++ F
  let Q := G ++ (List.replicate (q-3) a).flatten ++ U
  have atP : P.length + 21*b.length = L.length+2*a.length := by
    have len := congrArg List.length ef
    rw [List.length_append,length_flatten_replicate] at len
    unfold P
    rw [List.length_append,List.length_append]
    omega
  have word : L ++ (List.replicate q a).flatten ++ U = P ++ (List.replicate K b).flatten ++ Q := by
    have rep : (List.replicate q a).flatten =
        a ++ (F ++ (List.replicate 21 b).flatten) ++
        ((List.replicate (K-21) b).flatten ++ G) ++ (List.replicate (q-3) a).flatten := by
      rw [ef,eg,← S41.pow_two,← Sec72.flatten_replicate_succ,← flatten_replicate_add,
        show 2+1+(q-3) = q by omega]
    have mid : (List.replicate K b).flatten =
        (List.replicate 21 b).flatten ++ (List.replicate (K-21) b).flatten := by
      rw [← flatten_replicate_add,Nat.add_sub_of_le (by omega : 21 ≤ K)]
    rw [rep,mid]
    simp only [P,Q,List.append_assoc]
  obtain ⟨u,hit,per,lo,hi,len⟩ := Marks.cover root
    (show FracPower b (List.replicate K b).flatten from ⟨K,List.infix_refl _⟩)
    word (by rw [length_flatten_replicate];exact Nat.mul_le_mul_right _ hk)
  rw [length_flatten_replicate] at hi len
  have frame : Frame T i K a := ⟨b,hb,lt,⟨G,eg⟩,⟨F,ef⟩⟩
  have ok := mem_iff.mp hit
  have fine := (frame.clip eq (by omega : 1 ≤ q) (by omega) pa ok.current ok.run.toReads).1
  rw [per] at fine
  have room := Nat.mul_le_mul_right a.length hq
  have large := Nat.mul_le_mul_right b.length hk
  have fit := Nat.mul_le_mul_right b.length (show 1 ≤ K-1 by omega)
  rw [one_mul] at fit
  have start : L.length < u.start := by
    by_contra! bad
    rw [max_eq_right bad] at fine
    have bound : L.length + 2*a.length ≤ min u.stop (L.length+q*a.length) :=
      le_min (by omega) (by omega)
    omega
  rw [max_eq_left start.le] at fine
  have stop : u.stop < L.length+q*a.length := by
    by_contra! bad
    rw [min_eq_right bad] at fine
    omega
  rw [min_eq_left stop.le] at fine
  refine ⟨u,hit,?_⟩
  rw [per,Nat.sub_mul]
  unfold Mark.width at len ⊢
  omega

/-- Uniform copies follow without a cutoff on readings, global
canonicality, or a condition on the order of the period class. -/
theorem band (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hq : 3 ≤ q) (hk : 52 ≤ K) (pa : Primitive a) :
    Band E (L ++ (List.replicate q a).flatten ++ U) L.length a.length K q := by
  obtain ⟨u,hit,lo,hi,len,small,_⟩ := h.inner (L:=L) (U:=U) eq hq hk pa
  obtain ⟨r,block⟩ := (frac_iff pa L _ U).mp
    (show FracPower a (List.replicate q a).flatten from ⟨q,List.infix_refl _⟩)
  rw [length_flatten_replicate] at block
  have big := Nat.mul_le_mul_right u.line.p hk
  exact band_of_inner (V:=lineOf a pa r) block hit lo hi len
    (by change u.line.p ≤ a.length;omega)

end Frame
section Live
variable {Z : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}

/-- Without a frame, the resolution test alone bounds the reading
by eleven periods of the live word, even if the root itself is huge. -/
theorem selected_read_eleven (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel Z i)
    (live : FreeGroup.mk a ^ n ∉ relN (setData Z D).Rel (i+1)) (pa : Primitive a)
    (root : Selection.Root Z i b) (fa : FracPower a V) (fb : FracPower b V) :
    V.length < 11*a.length := by
  have fine := selected_read hn sel live root fa fb
  by_contra! long
  obtain ⟨r,sub⟩ := S44.rot_pow_prefix pa.length_pos fa (by omega : 10*a.length ≤ V.length)
  obtain ⟨t,pre⟩ := S41.fracPower_cycle (Sec72.fracPower_infix fb sub.isInfix)
    (by rw [length_flatten_replicate,List.length_rotate];omega)
  obtain ⟨j,_,hj,old⟩ := root.resolved _ (L515.primitive_rotate pa r) ⟨t,pre.isInfix⟩
  obtain ⟨l,back⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate r) from ⟨r,rfl⟩)
  have rel := Z.ih3_shift j (rk_mono hj le_rfl) _ old l
  rw [L515.pow_rotate (by simpa using pa.length_pos : 0 < (a.rotate r).length),back] at rel
  apply live
  rw [← Tower.mk_flatten_replicate]
  apply Subgroup.subset_normalClosure
  refine Set.mem_image_of_mem _ ⟨j,by omega,?_⟩
  rwa [setData_rel_of_le Z D hj]

/-- Clipping a reading against the repeated word, with no frame. -/
theorem selected_clip (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel Z i)
    (live : FreeGroup.mk a ^ n ∉ relN (setData Z D).Rel (i+1)) (pa : Primitive a)
    (cur : (nextRoots Z hn).family.current x)
    (read : Reads (L ++ (List.replicate q a).flatten ++ U) x s e) :
    let d := min e (L.length+q*a.length) - max s L.length
    d < a.length+x.p ∧ d < 11*a.length := by
  obtain ⟨b,root,r,rfl⟩ := cur
  change Selection.Root Z i b at root
  let W := L ++ (List.replicate q a).flatten ++ U
  let l := max s L.length
  let t := min e (L.length+q*a.length)
  let d := t-l
  change d < a.length+b.length ∧ d < 11*a.length
  have pos := pa.length_pos
  by_cases ord : l ≤ t
  · let M := (W.drop l).take d
    let P := W.take l
    let Q := (W.drop l).drop d
    have lt : t ≤ W.length := le_trans (min_le_left ..) read.bound
    have m : M.length = d := by
      unfold M
      rw [List.length_take,List.length_drop,min_eq_left (by unfold d;omega)]
    have p : P.length = l := by unfold P;rw [List.length_take,min_eq_left (by omega)]
    have text : P++M++Q = W := by
      unfold P M Q
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    have fb : FracPower b M := by
      refine (frac_iff root.prim P M Q).mpr ⟨r,?_⟩
      rw [text,p,m,show l+d=t from Nat.add_sub_of_le ord]
      exact read.restrict (le_max_left ..) ord (min_le_left ..)
    have fa : FracPower a M := by
      obtain ⟨z,block⟩ := (frac_iff pa L _ U).mp
        (show FracPower a (List.replicate q a).flatten from ⟨q,List.infix_refl _⟩)
      rw [length_flatten_replicate] at block
      refine (frac_iff pa P M Q).mpr ⟨z,?_⟩
      rw [text,p,m,show l+d=t from Nat.add_sub_of_le ord]
      exact block.restrict (le_max_right ..) ord (min_le_right ..)
    rw [← m]
    exact ⟨selected_read hn sel live root fa fb,selected_read_eleven hn sel live pa root fa fb⟩
  · unfold d
    omega

/-- Either two periods of space with a known period bound, or eleven
periods of space without one, suffice to keep the whole mark inside. -/
theorem selected_bound (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel Z i)
    (live : FreeGroup.mk a ^ n ∉ relN (setData Z D).Rel (i+1)) (pa : Primitive a)
    (hit : u ∈ Marks.all (nextRoots Z hn).family (L ++ (List.replicate q a).flatten ++ U))
    (left : L.length ≤ u.start)
    (room : (u.line.p ≤ a.length ∧ u.start+2*a.length ≤ L.length+q*a.length) ∨
      u.start+11*a.length ≤ L.length+q*a.length) :
    u.stop < L.length+q*a.length ∧ u.width < a.length+u.line.p ∧
      u.width < 2*a.length ∧ 46*u.line.p < a.length := by
  have ok := mem_iff.mp hit
  obtain ⟨fine,bound⟩ := selected_clip hn sel live pa ok.current ok.run.toReads
  have long := ok.long
  have := rich_block pa ok (by omega) (by omega) (by omega)
  unfold Mark.width
  omega

end Live
end Burnside253.Pair
