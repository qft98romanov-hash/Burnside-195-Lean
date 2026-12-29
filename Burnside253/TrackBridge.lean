-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerStep

/-! A marked reading strictly between two turns gives a literal splice in
the old canonical language. It also fixes the position of that reading
on the two opposite sides of the square. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n}

namespace Bridge
variable {U V W Z : Wd m} {I J K : Span} {q d e : ℕ}

/-- A fixed phased line agrees up to the shorter of the two actual lengths. -/
theorem keep_actual {F : Roots (Fin m × Bool)} (a : Bar F U q I) (b : Bar F V q J)
    (f : Front q d U V I J) :
    U.take (I.stop - (I.width - J.width)) = V.take (I.stop - (I.width - J.width)) := by
  have st := f.same
  have eq := f.full
  rw [←st] at eq
  have pre (i : ℕ) (hi : i < I.start+10*q) : U[i]? = V[i]? := by
    have h := congrArg (fun v => v[i]?) eq
    simpa only [List.getElem?_take_of_lt hi] using h
  obtain ⟨l,x,_,px,rx⟩ := a
  obtain ⟨r,y,_,py,ry⟩ := b
  have same : Match x y I.start q := by
    intro i h k
    exact Option.some.inj ((rx.at_pos i h (by unfold Span.stop;omega)).symm.trans
      ((pre i (by omega)).trans (ry.at_pos i (by omega) (by unfold Span.stop;omega))))
  have ex := eq_of_one same (px.trans py.symm) px.le
  subst y
  apply List.ext_getElem?
  intro i
  by_cases hi : i < I.stop - (I.width-J.width)
  · rw [List.getElem?_take_of_lt hi,List.getElem?_take_of_lt hi]
    by_cases inside : i < I.start+10*q
    · exact pre i inside
    exact (rx.at_pos i (by omega) (by omega)).trans
      (ry.at_pos i (by omega) (by unfold Span.stop at hi ⊢;omega)).symm
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]

/-- The common segment after deleting the two possible losses contains
ten literal powers of an old-rank fresh root, starting at the left cut. -/
theorem block (bar : Bar (nextRoots T hn) U q I)
    (large : d + e + 10*q ≤ I.width) :
    ∃ L b R : Wd m, Selection.Root T k b ∧ b.length = q ∧ L.length = I.start + d ∧
      U = L ++ (List.replicate 10 b).flatten ++ R := by
  obtain ⟨_,x,⟨c,hc,r,rfl⟩,px,run⟩ := bar
  change Selection.Root T k c at hc
  change c.length = q at px
  let a := I.start + d
  let L := U.take a
  let M := (U.drop a).take (10*q)
  let R := (U.drop a).drop (10*q)
  have room : a+10*q ≤ I.stop := by unfold a Span.stop;omega
  have bound := run.bound
  have hL : L.length = a := by unfold L;rw [List.length_take,Nat.min_eq_left (by omega)]
  have hM : M.length = 10*q := by
    unfold M
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have hU : U = L ++ M ++ R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have frac : FracPower c M := by
    apply (frac_iff hc.prim L M R).mpr
    refine ⟨r,?_⟩
    rw [← hU,hL,hM]
    exact run.restrict (by unfold a;omega) (by omega) room
  obtain ⟨z,hz⟩ := Sec72.eq_rotate_pow_of_frac (k:=10) frac (by rw [hM,px])
  exact ⟨L,c.rotate z,R,hc.rotate hn le_rfl z,by rw [List.length_rotate,px],hL,by rw [← hz,hU]⟩

private theorem keep_prefix {P : Wd m} (keep : U.take d = V.take d) (sub : P <+: U)
    (len : P.length ≤ d) : P <+: V := by
  apply List.prefix_iff_eq_take.mpr
  have eq := congrArg (List.take P.length) keep
  simp only [List.take_take,Nat.min_eq_left len] at eq
  exact (List.prefix_iff_eq_take.mp sub).trans eq

/-- The middle block is completely unaffected on both surviving sides. -/
theorem cut (bar : Bar (nextRoots T hn) U q I)
    (v : Bar (nextRoots T hn) V q J) (w : Bar (nextRoots T hn) W q K)
    (back : Back q d U V I J) (front : Front q e U W I K)
    (large : (I.width-J.width)+(I.width-K.width)+10*q ≤ I.width) :
    ∃ L H b R S : Wd m, Selection.Root T k b ∧
      U = L ++ ten b ++ R ∧ V = H ++ ten b ++ R ∧ W = L ++ ten b ++ S := by
  obtain ⟨L,b,R,root,size,atL,word⟩ := block bar large
  change U = L ++ ten b ++ R at word
  have len : (ten b).length = 10*q := by rw [ten,length_flatten_replicate,size]
  obtain ⟨S,hS⟩ := keep_prefix (keep_actual bar w front)
    (show L ++ ten b <+: U by rw [word];exact List.prefix_append _ _)
    (by rw [List.length_append,atL,len,Span.stop];omega)
  have suf : ten b ++ R <:+ U := ⟨L,by rw [← List.append_assoc,← word]⟩
  have rev := keep_actual (bar.mirror (D:=Burnside253.Step.withRoots T) rfl)
    (v.mirror (D:=Burnside253.Step.withRoots T) rfl) back
  simp only [Span.width_reflect] at rev
  rw [Span.end_refl bar.bound] at rev
  obtain ⟨H,hH⟩ := keep_prefix rev (prefix_invRev_of_suffix suf)
    (by rw [FreeGroup.invRev_length,word,List.length_append,List.length_append,
      List.length_append,atL];omega)
  have v := congrArg invRev hH
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev,
    ← List.append_assoc] at v
  exact ⟨L,invRev H,b,R,S,root,word,v.symm,hS.symm⟩

theorem can_eq (hu : U ∈ T.Can k) (hv : V ∈ T.Can k)
    (h : T.toTower.cls k U = T.toTower.cls k V) : U = V := by
  have eq := (T.toTower.cls_eq_iff le_rfl).mp h
  rw [T.ih6 k le_rfl _ hu,T.ih6 k le_rfl _ hv] at eq
  exact eq

/-- IH11 at the old rank certifies the fourth corner, without
normalizing the splice again. -/
theorem length (bar : Bar (nextRoots T hn) U q I)
    (v : Bar (nextRoots T hn) V q J) (w : Bar (nextRoots T hn) W q K)
    (back : Back q d U V I J) (front : Front q e U W I K)
    (large : (I.width-J.width)+(I.width-K.width)+10*q ≤ I.width)
    (hv : V ∈ T.Can k) (hw : W ∈ T.Can k) (hz : Z ∈ T.Can k)
    (ex : T.toTower.cls k Z = T.toTower.cls k V * (T.toTower.cls k U)⁻¹ * T.toTower.cls k W) :
    Z.length + U.length = V.length + W.length := by
  obtain ⟨L,H,b,R,S,root,hu,ev,ew⟩ := cut bar v w back front large
  rw [ev] at hv
  rw [ew] at hw
  have fixed : H ++ ten b ++ S ∈ T.Can k :=
    T.ih11 k le_rfl b H R L S root.prim root.red root.fresh hv hw 10 le_rfl
  have ez : Z = H ++ ten b ++ S := by
    apply can_eq hz fixed
    rw [ex,ev,hu,ew]
    simp only [T.toTower.cls_append]
    group
  rw [ez,hu,ev,ew]
  simp only [List.length_append]
  omega


/-- In a fixed word the same period on an entire period of overlap
forces equality, including both maximal endpoints. -/
theorem common {F : Roots (Fin m × Bool)} (u : Bar F U q I) (v : Bar F U q J)
    {a : ℕ} (il : I.start ≤ a) (ir : a+q ≤ I.stop)
    (jl : J.start ≤ a) (jr : a+q ≤ J.stop) : I = J := by
  have pos := u.pos
  obtain ⟨_,x,_,px,rx⟩ := u
  obtain ⟨_,y,_,py,ry⟩ := v
  have matchxy := rx.common ry.toReads il jl ir jr
  have eq := eq_of_one matchxy (px.trans py.symm) (by omega)
  subst y
  obtain ⟨ss,ee⟩ := rx.coincide ry (by omega) (by omega)
  exact Span.eq ss.symm (by unfold Span.stop at ee;omega)

/-- Once the word lengths are known, the four outer coordinates and
the loss bounds leave a common period in the two resulting marks. -/
theorem mark {F : Roots (Fin m × Bool)} {L M : Span}
    (u : Bar F U q I) (v : Bar F V q J) (w : Bar F W q K)
    (x : Bar F Z q L) (y : Bar F Z q M)
    (back : Back q d U V I J) (front : Front q e U W I K)
    (front' : Front q e V Z J L) (back' : Back q d W Z K M)
    (large : d + e + q ≤ I.width)
    (len : Z.length + U.length = V.length + W.length) :
    L = M ∧ L.width + I.width = J.width + K.width := by
  have a := u.bound
  have b := v.bound
  have c := w.bound
  have f := y.bound
  obtain ⟨s₁,l₁,_,_⟩ := back
  obtain ⟨s₂,l₂,_,_⟩ := front
  obtain ⟨s₃,l₃,_,_⟩ := front'
  obtain ⟨s₄,l₄,_,_⟩ := back'
  simp only [Span.reflect,Span.stop] at a b c f s₁ l₁ s₄ l₄
  have same := common x y (a:=J.stop - (I.width - d))
    (by unfold Span.stop;omega) (by unfold Span.stop;omega)
    (by unfold Span.stop;omega) (by unfold Span.stop;omega)
  exact ⟨same,by subst M;omega⟩

/-- The two costs to be paid and all losses already paid together
amount to at most 42 periods, including the case t ∈ s. -/
theorem room {s : Finset ℕ} {w : ℕ}
    (low : 47*q ≤ w + debt s t q) (ni : i ∉ s) (nj : j ∉ s) :
    cost i t q + cost t j q + 5*q ≤ w := by
  have left : cost i t q + (if t-1 ∈ s then 21*q else 0) ≤ 21*q := by
    unfold cost
    split
    · next h => rw [show t-1=i by omega,ite_eq_right ni];omega
    · split <;> omega
  have right : cost t j q + (if t+1 ∈ s then 21*q else 0) ≤ 21*q := by
    unfold cost
    split
    · next h => rw [h,ite_eq_right nj];omega
    · split <;> omega
  unfold debt at low
  omega
theorem actual_room {A B C : Config m} {p : ℕ → ℕ} {s : Finset ℕ}
    (ha : Reserve n N p s A) (ord : Ordered (nextRoots T hn) N p A)
    (ob : Ordered (nextRoots T hn) N p B) (oc : Ordered (nextRoots T hn) N p C)
    (sel : D.Rel = Selection.nextRel T k)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (hi : On N i) (hj : On N j) (ni : i ∉ s) (nj : j ∉ s) (ht : On N t)
    (it : i < t) (tj : t < j) :
    ((A.s t).width-(B.s t).width)+((A.s t).width-(C.s t).width)+10*p t ≤ (A.s t).width := by
  have back := l.right t ht it
  have front := r.left t ht tj
  have left : (A.s t).width-(B.s t).width ≤
      (if t-1 ∈ s then 0 else 10*p t+(if t ∈ s then touch N A (t-1) else charge (p t) (touch N A (t-1)))) := by
    by_cases near : i+1 = t
    · have eq : t-1=i := by omega
      have loss := l.side.loss_right sel (ord.bar t ht) (ob.bar t ht) (Front.same back)
        (ha.left_need ht hi ni near)
      rw [touch_left ht (eq.symm ▸ hi),eq,if_neg ni]
      have := charge_ge (p t) ((A.s i).contact (A.s t))
      split <;> omega
    have loss := Front.loss back
    simp only [cost,if_neg near,Span.width_reflect] at loss
    omega
  have right : (A.s t).width-(C.s t).width ≤
      (if t+1 ∈ s then 0 else 10*p t+(if t ∈ s then touch N A t else charge (p t) (touch N A t))) := by
    by_cases near : t+1 = j
    · have loss := r.side.loss_left sel (ord.bar t ht) (oc.bar t ht) front.same
        (ha.right_need ht hj nj near)
      rw [touch_right ht (near.symm ▸ hj),near,if_neg nj]
      have := charge_ge (p t) ((A.s t).contact (A.s j))
      split <;> omega
    have loss := front.loss
    simp only [cost,if_neg near] at loss
    omega
  have keep := ha.keep t ht
  unfold remaining at keep
  by_cases active : t ∈ s <;> simp only [active,ite_true,ite_false] at keep left right <;> omega
end Bridge

variable {A B C X Y : Config m} {p : ℕ → ℕ}

/-- Commutation at a mark lying strictly between the two turns.
As well as the mark itself we recover the exact change of its width. -/
theorem bridge_of_class {s : Finset ℕ}
    (ha : Valid T hn N p s A) (hb : Valid T hn N p (insert i s) B)
    (hc : Valid T hn N p (insert j s) C)
    (hx : Valid T hn N p (insert j (insert i s)) X)
    (hy : Valid T hn N p (insert i (insert j s)) Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (_hi : On N i) (_hj : On N j) (ni : i ∉ s) (nj : j ∉ s)
    (hr : On N t) (it : i < t) (tj : t < j)
    (ex : T.toTower.cls k X.w = T.toTower.cls k B.w *
      (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w)
    (ey : T.toTower.cls k Y.w = T.toTower.cls k X.w) :
    X.w = Y.w ∧ X.s t = Y.s t ∧
      (X.s t).width + (A.s t).width = (B.s t).width + (C.s t).width := by
  have same := Bridge.can_eq hy.can hx.can ey
  have large := Bridge.room (ha.low t hr) ni nj
  have back := l.right t hr it
  have front := r.left t hr tj
  have bounds := Bridge.actual_room ha.reserve ha.toOrdered hb.toOrdered hc.toOrdered sel l r
    _hi _hj ni nj hr it tj
  have len := Bridge.length (ha.bar t hr) (hb.bar t hr) (hc.bar t hr) back front bounds hb.can hc.can hx.can ex
  have out := hy.bar t hr
  have back' := l'.right t hr it
  rw [same] at out back'
  exact ⟨same.symm,Bridge.mark (ha.bar t hr) (hb.bar t hr) (hc.bar t hr)
    (hx.bar t hr) out back front (r'.left t hr tj) back' (by omega) len⟩

end Burnside253.Paths.Track

