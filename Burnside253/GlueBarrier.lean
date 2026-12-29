-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GlueVertex
import Burnside253.TagLink
import Burnside253.ReflectCoord
import Burnside253.TransportReverse

/-! Two disjoint tenth powers separate a left-hand table from all
right neighbours.  A forward side suffices on the unturned row.
For the turned row the reverse move bounds the extended image. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open FreeGroup (invRev)
open Descending (State SetB)
open Square (Span Bar)
variable {m n k N N' i j d r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {A B P Q U U' b c : Wd m} {I J K H : Span}

namespace Square.Side

private theorem cut {s t : ℕ} (e : A = P++ten b++Q)
    (hb : Selection.Root T k b)
    (side : Geometry.Side (nextRoots T hn).family A s t)
    (endp : (P++ten b).length ≤ t) : P.length < s := by
  subst A
  obtain ⟨u,h⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
  rw [List.length_append] at endp
  by_contra! le
  have cur : (nextRoots T hn).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
  have impossible := side.bound cur h le endp
  rw [ten,length_flatten_replicate] at impossible
  exact (lt_irrefl _) impossible

/-- A single separator retains the old maximal reading, including its
right blocker. No lower bound on either span beyond the definition of
a bar or a side is needed. -/
theorem keep_before (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k)
    (e : A = P++ten b++Q) (hb : Selection.Root T k b)
    (endp : (P++ten b).length ≤ I.start)
    (old : Bar (nextRoots T hn) A r K) (before : K.stop ≤ P.length) :
    Bar (nextRoots T hn) B r K := by
  obtain ⟨L,W,R,a,S,X,G,Y,w,f,_,rfl,rfl,st,_⟩ := ed
  obtain ⟨_,_,l,_,_,_,ch,_⟩ := w.left_change sel f
  have lt := cut e hb ch.oldSide (st ▸ endp)
  obtain ⟨big,x,cx,px,run⟩ := old
  have cl : Closed (nextRoots T hn) (X++G++Y) K.start K.stop := by
    intro v s t cv rd le ge
    have := ch.oldCut
    have bnd := ch.old.bound
    have ord := ch.old.order
    have rev : SamePrefix (X++G++Y) (L++W++R) l := fun j hj => (ch.same j hj).symm
    have pre := (rd.restrict (a:=s) (b:=min t l) le_rfl
      (by have := run.order;omega) (by omega)).copy rev (by omega) (by omega)
    have := big.2 cv pre le (by omega)
    omega
  exact ⟨⟨big.1,cl⟩,x,cx,px,run.copy ch.same (before.trans_lt lt)
    (ch.newCut.trans (ch.newRead.order.trans ch.newRead.bound))⟩

private theorem prefix_inj (can : A ∈ T.Can k) (l : P <+: A) (r : Q <+: A)
    (eq : T.can k P = T.can k Q) : P = Q := by
  have part {X Y : Wd m} (x : X <+: A) (y : Y <+: A) (e : T.can k X = T.can k Y)
      (le : X.length ≤ Y.length) : X = Y := by
    obtain ⟨U,rfl⟩ := List.prefix_of_prefix_length_le x y le
    by_cases nil : U = []
    · rw [nil,List.append_nil]
    apply False.elim
    apply T.ih9 k le_rfl A U can ((List.suffix_append _ _).isInfix.trans y.isInfix) nil
    exact (T.toTower.cls_eq_one_iff k U).mp (by
      have ec := (T.toTower.cls_eq_iff le_rfl).mpr e
      rw [Tower.cls_append] at ec
      exact mul_left_cancel (by rw [mul_one,←ec]))
  rcases le_total P.length Q.length with le|le
  · exact part l r eq le
  exact (part r l eq.symm le).symm

set_option maxHeartbeats 1600000 in
/-- For a fifty-period turn, the reverse middle need not have eleven
periods. Its first anchor of ten periods is still available, and fixes
the start of the old run by comparison on a single period. -/
theorem prefix_barrier (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k) (large : 47*d ≤ I.width)
    (e : A = P++ten b++Q) (hb : Selection.Root T k b)
    (endp : (P++ten b).length ≤ I.start) :
    ∃ V, B = P++V ∧ P.length < J.start := by
  have can := ed.can
  obtain ⟨L,U,R,a,S,X,G,Y,h,g,qa,rfl,rfl,st,st',wd,wd'⟩ := ed
  rw [st] at endp
  have upper := (h.cost sel g).2.1
  have lower := (h.cost sel g).2.2.1
  obtain ⟨c,W,rc,pc,pow,out⟩ := h.reverse_at sel g (by omega)
  obtain ⟨K,⟨F,hf⟩,hc⟩ := Track.Transport.back_anchor h sel g pow (.inr (by omega)) pc
  have ax := selected_axioms h.pos sel
  have root := (at_root sel h.pos).mpr rc
  have compl : ((setData T D).toTower.ctxS (k+1) 10).IsCompl c G (invRev W) :=
    ⟨W,pow,(TowerGlue.winv_linv _).symm⟩
  have ctx : X++G++Y ∈ ((setData T D).toTower.ctxS (k+1) 10).Can := by
    change X++G++Y ∈ (setData T D).Can k
    rw [setData_Can_of_le T D le_rfl]; exact can
  obtain ⟨L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',cut'⟩ :=
    ax.lemma_4_25 c root X G Y _ ctx g.1 compl
      (show 10*c.length ≤ G.length by omega)
      (show G.length+2*(10*c.length) ≤ n*c.length by rw [pc]; omega)
  obtain ⟨hd,he,eq⟩ := ax.cost_sides root compl cut'
  change d₂.length < 10*c.length at hd
  change e₁.length < 10*c.length at he
  have size := congrArg List.length pow
  have invsize := congrArg List.length cut'.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have room : G.length+27*c.length+2 ≤ n*c.length := by rw [pc];omega
  have len : 11*c.length ≤ d₂.length+V.length := by omega
  have long : 11 ≤ n := by
    by_contra! hn
    have := Nat.mul_le_mul_right c.length (show n ≤ 10 by omega)
    have := rc.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev c)).flatten := by
    rw [← S41.invRev_pow,← pow,FreeGroup.invRev_append,cut'.hv]
    exact ⟨e₁++invRev G,by simp only [List.append_assoc]⟩
  let b := ten (invRev c)
  have lb : b.length = 10*c.length := ten_size c
  have twice : b++invRev c <+: (List.replicate n (invRev c)).flatten := by
    rw [show b++invRev c = (List.replicate (10+1) (invRev c)).flatten by
      rw [flatten_replicate_add,S41.pow_one];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++invRev c <+: d₂++V :=
    List.prefix_of_prefix_length_le twice base (by simp only [List.length_append,lb,FreeGroup.invRev_length];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ _).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++invRev c++E = V := by
    have aux : d₂++(C++invRev c++E) = d₂++V := calc
      _ = (d₂++C)++invRev c++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have hp : T.can k (L'++d₃++C) = T.can k (X++b) := by
    rw [cut'.hL,← hC,← setData_can_of_le T D le_rfl]
    apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
    have tr := (setData T D).toTower.triAt_cls (i:=k) cut'.triD
    simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
  have old : L++U++R = L++K++b++(F++R) := by
    rw [← hf];simp only [b,List.append_assoc]
  have out' : L++U++R = L'++d₃++V++(e₃++R') := by
    have ev := cut'.hres
    change (setData T D).can k _ = _ at ev
    rw [setData_can_of_le T D le_rfl,out] at ev
    simpa only [List.append_assoc] using ev
  have label := rc.inverse le_rfl
  have oldpre : L++K <+: L++U++R := by
    rw [old,List.append_assoc (L++K)]
    exact List.prefix_append _ _
  have newpre : L'++d₃++C <+: L++U++R := by
    rw [out',←hv]
    exact ⟨invRev c++E++(e₃++R'),by simp only [List.append_assoc]⟩
  have equal := prefix_inj h.can oldpre newpre (hc.trans hp.symm)
  have anchor := congrArg List.length equal
  have len1 := congrArg List.length hf
  have len2 := congrArg List.length hv
  simp only [List.length_append,lb,ten_size,FreeGroup.invRev_length] at anchor len1 len2
  have sub : V <:+: invRev W := ⟨d₂,e₁,cut'.hv.symm⟩
  have fv : FracPower (invRev c) V :=
    ⟨n,sub.trans (show invRev W <+: (List.replicate n (invRev c)).flatten
      from ⟨invRev G,by rw [← S41.invRev_pow,← pow,FreeGroup.invRev_append]⟩).isInfix⟩
  obtain ⟨r,read⟩ := (frac_iff label.prim (L'++d₃) V (e₃++R')).mp fv
  rw [← out',List.length_append] at read
  obtain ⟨x,_,_,_,_,px,ch,_⟩ := h.left_change sel g
  have pos := rc.prim.length_pos
  have mat := ch.old.common read (l:=L.length+K.length) (r:=L.length+K.length+c.length)
    (by omega) (by omega) (by omega) (by omega)
  have xy := eq_of_one mat
    (show x.p = (lineOf (invRev c) label.prim r).p from
      px.trans (pc.symm.trans FreeGroup.invRev_length.symm)) (by omega)
  rw [← xy] at read
  have lo := (ch.old.contains read (by omega) (by omega)).1
  have free : Sec72.Free (nextRoots T h.pos).set 10 d₃ := by
    rw [nextRoots_ctx T D h.pos sel]
    exact ax.side_runs d₃ ⟨_,_,_,cut'.triD,.inr (.inr rfl)⟩
  have side : Geometry.Side (nextRoots T h.pos).family (L++U++R)
      L'.length (L'.length+d₃.length) := by
    rw [out',List.append_assoc (L'++d₃)]
    exact side_of_free _ free _ _
  have lt := cut e hb side (endp.trans lo)
  have pre : P <+: L' := by
    have ppre : P <+: L++U++R := by
      rw [e,List.append_assoc]
      exact List.prefix_append _ _
    have lpre : L' <+: L++U++R := by
      rw [out'];simp only [List.append_assoc];exact List.prefix_append _ _
    exact List.prefix_of_prefix_length_le ppre lpre lt.le
  obtain ⟨Z,hz⟩ := pre
  rw [st',cut'.hL]
  exact ⟨Z++d₁++G++Y,by rw [← hz];simp only [List.append_assoc],
    by rw [List.length_append];omega⟩

theorem suffix_barrier (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k) (large : 47*d ≤ I.width)
    (e : A = P++ten b++Q) (hb : Selection.Root T k b)
    (before : I.stop ≤ P.length) :
    ∃ V, B = V++Q ∧ J.stop < V.length := by
  have eq : invRev A = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  obtain ⟨W,out,bound⟩ := (ed.mirror sel).prefix_barrier sel large eq
    (hb.inverse le_rfl) (by
      simp only [Span.reflect,e,List.length_append,FreeGroup.invRev_length,
        ten,length_flatten_replicate];omega)
  have after : B = invRev W ++ Q := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using congrArg invRev out
  refine ⟨_,after,?_⟩
  simp only [Span.reflect,after,List.length_append,FreeGroup.invRev_length] at bound
  rw [FreeGroup.invRev_length]
  omega

end Square.Side


namespace Track
open Cube (patch)
variable {O O' Y : Config m}
local notation "cv" => T.toTower.cls k

theorem Step.keeps_suffix (ed : Step T D hn N p i O Y)
    (sel : D.Rel = Selection.nextRel T k)
    (o : Ordered (nextRoots T hn) N p O) (y : Ordered (nextRoots T hn) N p Y)
    (e : O.w = P++ten b++Q) (hb : Selection.Root T k b)
    (before : (O.s i).stop ≤ P.length)
    (hj : On N j) (lt : i < j)
    (after : (P++ten b).length ≤ (O.s j).start) :
    Y.w.length - (Y.s j).start ≤ Q.length := by
  have eq : invRev O.w = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have old := o.bar _ hj
  have other := (ed.side.mirror sel).keep_before sel eq (hb.inverse le_rfl) (by
      simp only [Span.reflect,e,List.length_append,FreeGroup.invRev_length,ten,
        length_flatten_replicate];omega)
    (old.mirror sel) (by
      rw [Span.end_refl old.bound,e,List.length_append,FreeGroup.invRev_length]
      omega)
  have got := y.bar _ hj
  have same := (other.inject (got.mirror sel) (ed.right _ hj lt).same).1
  have stop := congrArg Span.stop same
  rw [Span.end_refl old.bound,Span.end_refl got.bound] at stop
  rw [← stop,e,List.length_append,Nat.sub_le_iff_le_add]
  omega

theorem Step.keeps_prefix (ed : Step T D hn N p j O Y)
    (sel : D.Rel = Selection.nextRel T k)
    (o : Ordered (nextRoots T hn) N p O) (y : Ordered (nextRoots T hn) N p Y)
    (e : O.w = P++ten b++Q) (hb : Selection.Root T k b)
    (after : (P++ten b).length ≤ (O.s j).start)
    (hi : On N i) (lt : i < j)
    (before : (O.s i).stop ≤ P.length) : O.s i = Y.s i := by
  have other := ed.side.keep_before sel e hb after (o.bar _ hi) before
  exact (other.inject (y.bar _ hi) (ed.left _ hi lt).same).1

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

private theorem single_step (hi : On N i) :
    Step T D hn N p i O (g.v (patch i false true false)) := by
  have e : patch i false true false = Function.update zero i true := by
    funext j
    by_cases h : j = i
    · simp [patch,h]
    · simp [patch,zero,h]
  have st := g.next (x:=zero) hi rfl
  rwa [g.start,← e] at st

/-- The first separator lies between the site and all right neighbours.
After the single turn its image still lies before the second separator. -/
theorem single_barrier (hi : On N i) (e : O.w = P++ten b++Q)
    (hb : Selection.Root T k b) (before : (O.s i).stop ≤ P.length)
    (s : Bool) :
    ∃ V, (g.v (patch i false s false)).w = V++Q ∧
      ((g.v (patch i false s false)).s i).stop < V.length := by
  cases s
  · rw [base_patch,g.start]
    have pos := hb.prim.length_pos
    exact ⟨_,e,by rw [List.length_append,ten,length_flatten_replicate];omega⟩
  have val := g.valid zero
  rw [g.start,active_zero] at val
  have large := val.low _ hi
  simp only [debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at large
  exact (g.single_step hi).side.suffix_barrier g.rules.selected (by omega) e hb before

theorem barrier_flat (hi : On N i) (e : O.w = P++ten b++Q++ten c++U)
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (l s : Bool) :
    g.w (patch i l s false) i = g.w (patch i l s true) i := by
  by_cases hj : On N (i+1)
  swap
  · unfold w;rw [g.flatR hj l s]
  have init : O.w = P++ten b++(Q++ten c++U) := by
    simp only [e,List.append_assoc]
  obtain ⟨V,out,lo⟩ := g.single_barrier hi init hb before s
  have hi' : (V++Q++ten c).length ≤ ((g.v (patch i false s false)).s (i+1)).start := by
    have ord := (g.valid zero).toOrdered
    rw [g.start] at ord
    have moved := (g.valid (patch i false s false)).toOrdered
    have size : (g.v (patch i false s false)).w.length -
        ((g.v (patch i false s false)).s (i+1)).start ≤ U.length := by
      cases s
      · rw [base_patch,g.start,init,Nat.sub_le_iff_le_add]
        have on := after hj
        simp only [List.length_append] at on ⊢
        omega
      · exact (g.single_step hi).keeps_suffix g.rules.selected ord moved e hc
          (by simp only [List.length_append];omega) hj (by omega) (after hj)
    rw [out,Nat.sub_le_iff_le_add] at size
    simp only [List.length_append] at size ⊢
    omega
  have step := g.next (x:=patch i false s false) hj (by
    simp [patch,show i+1 ≠ i-1 by omega])
  rw [updR] at step
  have same := step.keeps_prefix g.rules.selected (g.valid _).toOrdered
    (g.valid _).toOrdered (P:=V++Q) (Q:=U) (by simpa only [List.append_assoc] using out)
    hc hi' hi (by omega) (by rw [List.length_append];omega)
  have base : g.w (patch i false s false) i = g.w (patch i false s true) i :=
    congrArg Span.width same
  have add := g.additive hi s
  cases l <;> omega


/-- The literal prefixes of the two singleton outputs agree up to the
second separator.  The cut inside the changed site is then located by
its retained eleven periods. -/
theorem barrier_single (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length) (span : O.s i = O'.s i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (s : Bool) :
    (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
    g.leftAt i s false = f.leftAt i s false := by
  let x := patch i false s false
  obtain ⟨V,out,lo⟩ := g.single_barrier hi (Q:=Q++ten c++U)
    (by simp only [e,List.append_assoc]) hb before s
  obtain ⟨W,out',lo'⟩ := f.single_barrier hi' (Q:=Q++ten c++U')
    (by simp only [e',List.append_assoc]) hb (span ▸ before) s
  have op : (g.v x).w = V++Q++ten c++U := by simpa only [List.append_assoc] using out
  have oq : (f.v x).w = W++Q++ten c++U' := by simpa only [List.append_assoc] using out'
  have a := g.single_jump hi s
  have b' := f.single_jump hi' s
  change cv (g.v x).w = _ at a
  change cv (f.v x).w = _ at b'
  rw [op,e,phase,pr] at a
  rw [oq,e'] at b'
  rw [Tower.cls_append,T.toTower.cls_append k (P++ten b++Q++ten c),← mul_assoc] at a b'
  have z := (mul_right_cancel a).trans (mul_right_cancel b').symm
  rw [Tower.cls_append,T.toTower.cls_append k (W++Q)] at z
  have can := (g.valid x).can
  have can' := (f.valid x).can
  rw [op] at can
  rw [oq] at can'
  have gate : Pair.Gate (T.Can k) (ten c) :=
    Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl hc.prim hc.red hc.fresh
  obtain rfl := List.append_cancel_right (gate.left_eq (T:=T.toTower)
    le_rfl can can' (mul_right_cancel z))
  have equal : (g.v x).w.take V.length = (f.v x).w.take V.length := by
    rw [op,oq];simp only [List.append_assoc,List.take_left]
  have link := g.link f (x:=x) (y:=x) hi hi' phase rfl (z:=1)
    (by rw [one_mul,pr])
  have clean : ∀ t, On N t → t < i → x t = false :=
    fun t _ lt => by simp [x,patch,lt.ne]
  rw [g.corr_initial hi clean,f.corr_initial hi' (fun t _ lt => by simp [x,patch,lt.ne]),
    mul_one,inv_one,mul_one] at link
  have per : p i = p' i := by rw [← g.phase_length hi,← f.phase_length hi',phase]
  have other := (f.valid x).bar _ hi'
  rw [← per] at other
  obtain ⟨d,l,r,l',r',_⟩ := link.prefix (g.valid x).can (f.valid x).can ((g.valid x).bar _ hi) other
  have bars := Transport.same_bar ((g.valid x).bar _ hi) other (s:=0) (s':=0)
    (t:=V.length) (t':=V.length) (d:=d)
    (by omega) lo.le (by omega) lo'.le
    (by simpa only [Transport.part,List.drop_zero,Nat.sub_zero] using equal)
    (by omega) (by omega) (by omega) (by omega)
  have eq : (g.v x).s i = (f.v x).s i := by
    simp [Transport.atCut] at bars
    exact Span.eq bars.1 bars.2
  have preEq : (g.v x).pre i = (f.v x).pre i := by
    have le : ((g.v x).s i).start ≤ V.length := by
      change ((g.v x).s i).stop < V.length at lo
      unfold Span.stop at lo;omega
    rw [Config.pre,Config.pre,← eq]
    simpa only [List.take_take,Nat.min_eq_left le] using
      congrArg (List.take ((g.v x).s i).start) equal
  have val := congrArg cv preEq
  unfold x at val
  rw [g.single_pre hi,f.single_pre hi',← phase,← pr] at val
  exact ⟨eq,Priority.walk_injective T (g.phase_root hi) (mul_left_cancel val)⟩


/-- Common column at zero and equal priority even if a right neighbour
passes through one of the separators. -/
private theorem barrier_column_core (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s r, g.w (patch i l s r) i = f.w (patch i l s r) i →
      (g.mark (patch i l s r) i 87 ↔ f.mark (patch i l s r) i 87)) := by
  have ord := (g.valid zero).toOrdered
  rw [g.start] at ord
  have data (j : ℕ) (hj : 0 < j) (le : j ≤ i) :
      O.phase p j = O'.phase p' j ∧ cv (O.pre j) = cv (O'.pre j) := by
    obtain ⟨span,per⟩ := marks j hj le
    have on : On N j := ⟨hj,le.trans hi.2⟩
    have stop : (O.s j).stop ≤ P.length := by
      rcases le.lt_or_eq with lt|rfl
      · exact (((ord.bar _ on).order (ord.bar _ hi) (ord.lt _ _ on hi lt)).le.trans before)
      · exact before
    unfold Span.stop at stop
    have large := (ord.bar _ on).1
    have atHead : (O.s j).start+p j ≤ P.length := by omega
    have left : (O.s j).start ≤ P.length := by omega
    constructor
    · simp only [Config.phase,e,e',← span,← per,List.take_drop,List.append_assoc,
        List.take_append_of_le_length atHead]
    · simp only [Config.pre,e,e',← span,List.append_assoc,List.take_append_of_le_length left]
  obtain ⟨span,per⟩ := marks i hi.1 le_rfl
  obtain ⟨phase,pr⟩ := data i hi.1 le_rfl
  have single := g.barrier_single f hi hi' e e' hb hc before span phase pr
  have head (s : Bool) : g.w (patch i false s false) i = f.w (patch i false s false) i :=
    congrArg Span.width (single s).1
  have same (s : Bool) : g.leftAt i s = f.leftAt i s := by
    funext l
    by_cases pos : 1 < i
    · have left : On N (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi.2⟩
      have left' : On N' (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi'.2⟩
      obtain ⟨ph,pre⟩ := data (i-1) left.1 (Nat.sub_le i _)
      have eq := g.consecutive f (x:=patch i l s false) (y:=patch i l s false) (z:=1)
        left (by rw [Nat.sub_add_cancel hi.1];exact hi) left'
        (by rw [Nat.sub_add_cancel hi'.1];exact hi') ph
      rw [Nat.sub_add_cancel hi.1] at eq
      exact eq phase rfl rfl (by rw [one_mul,pre]) (by rw [one_mul,pr])
    have a := g.leftAt_diff hi s false true
    have b₀ := f.leftAt_diff hi' s false true
    unfold w at a b₀
    rw [g.flatL (by unfold On;omega)] at a
    rw [f.flatL (by unfold On;omega)] at b₀
    have := (single s).2
    cases l <;> cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
  refine ⟨?_,?_,?_⟩
  · intro l s
    have x := g.leftAt_diff hi s l false
    have y := f.leftAt_diff hi' s l false
    rw [same,head] at x
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at x y <;> omega
  · funext L R
    unfold priority center
    rw [per,phase,same false,same true]
  intro l s r wd
  have eq : (g.v (patch i l s r)).phase p i = (f.v (patch i l s r)).phase p' i := by
    rw [g.vertex_phase hi,f.vertex_phase hi',g.coord_actual hi,f.coord_actual hi',phase,same]
  have bg := (g.valid (patch i l s r)).bar _ hi
  have bf := (f.valid (patch i l s r)).bar _ hi'
  unfold Config.phase at eq
  unfold Cube.mark
  rw [per] at bg eq ⊢
  exact ⟨fun h => h.of_phase bf eq wd,fun h => h.of_phase bg eq.symm wd.symm⟩

theorem barrier_tag_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s, g.mark (patch i l s false) i 87 ↔ f.mark (patch i l s false) i 87) := by
  obtain ⟨col,tie,tags⟩ := g.barrier_column_core f hi hi' e e' hb hc before marks code
  exact ⟨col,tie,fun l s => tags l s false (col l s)⟩

theorem barrier_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i := by
  obtain ⟨col,tie,_⟩ := g.barrier_tag_column f hi hi' e e' hb hc before marks code
  exact ⟨col,tie⟩

theorem barrier_data (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (after' : On N' (i+1) → (P++ten b++Q++ten c).length ≤ (O'.s (i+1)).start)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s r, g.w (patch i l s r) i = f.w (patch i l s r) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s r, g.mark (patch i l s r) i 87 ↔ f.mark (patch i l s r) i 87) := by
  obtain ⟨column,tie,tags⟩ := g.barrier_column_core f hi hi' e e' hb hc before marks code
  have width (l s r) : g.w (patch i l s r) i = f.w (patch i l s r) i := by
    cases r
    · exact column l s
    have before' : (O'.s i).stop ≤ P.length := (marks i hi.1 le_rfl).1 ▸ before
    rw [← g.barrier_flat hi e hb hc before after,
      ← f.barrier_flat hi' e' hb hc before' after',column]
  exact ⟨width,tie,fun l s r => tags l s r (width l s r)⟩

end Cube

namespace Records
open Descending (Chain live entry site flat)
variable {R S : Chain} {code : Wd m → ℕ} {g : Cube T D hn N p O}
    {f : Cube T D' hn N' p' O'}

theorem barrier_entry (h : Records g R) (hf : Records f S)
    (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (after' : On N' (i+1) → (P++ten b++Q++ten c).length ≤ (O'.s (i+1)).start)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (tg : ∀ j, live R j → (entry R j).tie = g.priority code j)
    (tf : ∀ j, live S j → (entry S j).tie = f.priority code j) :
    entry R i = entry S i ∧ flat (site R i true) ∧
      ∀ L V V' : SetB, (entry R i).tie L V = (entry S i).tie L V' := by
  have data := g.barrier_data f hi hi' e e' hb hc before after after' marks code
  have eq := h.entry_of_data hf hi hi' (marks i hi.1 le_rfl).2 data tg tf
  refine ⟨eq,?_,?_⟩
  · intro l s
    change (entry R i).F l s false = (entry R i).F l s true
    rw [h.reading _ (h.isOn.mpr hi),h.reading _ (h.isOn.mpr hi),
      g.barrier_flat hi e hb hc before after]
  intro L V V'
  rw [← eq,tg _ (h.isOn.mpr hi)]
  rfl

end Records
end Track
end Burnside253.Paths

