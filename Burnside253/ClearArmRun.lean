-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearLimits
import Burnside253.ClearArmRight

/-! A 32-period reading on the infinite stream creates eight full
maximal runs in the window. In the absence of strict active images
all eight starts lie at a single cut of the active list. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j s q d B a : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {x : State} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z M b P : Wd m}

theorem Track.stream_short_of {D : Roots (Fin m × Bool)} {y : Line (Fin m × Bool)} {a b : ℕ} {cost : ℕ → ℕ}
    (stream : ∀ {v : Wd m}, v ∈ D.set → ∀ {P : Wd m},
      FracPower W P → FracPower v P → P.length < cost v.length)
    (eq : X = F++ten W++G) (cy : D.family.current y) (rd : Reads X y a b)
    (lo : F.length ≤ a) (hi : b ≤ F.length+10*W.length) :
    b < a+cost y.p := by
  obtain ⟨v,root,u,rfl⟩ := cy
  have vp := (D.primitive _ root).length_pos
  change b < a+cost v.length
  let P := Transport.part X a b
  have size : P.length = b-a := Transport.size rd.bound
  have pv : FracPower v P := by
    apply fracPower_of_letters vp (ρ:=u+a)
    intro j hj
    rw [size] at hj
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,
      rd.at_pos _ (by omega) (by omega),lineOf_pw,Nat.add_assoc]
  have pw : FracPower W P := by
    by_cases pos : 0 < W.length
    · apply fracPower_of_letters pos (ρ:=a-F.length)
      intro j hj
      rw [size] at hj
      unfold P
      rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,eq,
        show a+j = F.length+(a-F.length+j) by omega,
        at_middle F _ G (by rw [ten,length_flatten_replicate];omega),ten,
        Sec72.getElem?_pow (by omega)]
    have empty : P = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty]
    exact ⟨0,List.infix_refl _⟩
  have := stream root pw pv
  omega

theorem Track.stream_short {D : Roots (Fin m × Bool)} {y : Line (Fin m × Bool)} {a b c : ℕ}
    (stream : ∀ {v : Wd m}, v ∈ D.set → ∀ {P : Wd m},
      FracPower W P → FracPower v P → P.length < c*v.length)
    (eq : X = F++ten W++G) (cy : D.family.current y) (rd : Reads X y a b)
    (lo : F.length ≤ a) (hi : b ≤ F.length+10*W.length) :
    b < a+c*y.p :=
  stream_short_of (cost:=fun p => c*p) stream eq cy rd lo hi

def Hub.Stream32 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (W : Wd m) : Prop :=
  ∀ {b : Wd m}, b ∈ (nextRoots T one).set → ∀ {P : Wd m},
    FracPower W P → FracPower b P → 22*b.length < P.length →
      ¬Marked (nextRoots T one) P b.length ⟨0,P.length⟩ 22

theorem Track.complete_run {y : Line (Fin m × Bool)} (h : Reads P y 0 P.length) :
    Run P y 0 P.length :=
  ⟨h,fun i hi => by omega,by simp⟩

theorem Hub.Stream32.width (st : Stream32 T one W)
    (root : b ∈ (nextRoots T one).set) (hw : FracPower W P) (hb : FracPower b P) :
    P.length ≤ 31*b.length := by
  by_contra! long
  obtain ⟨u,read⟩ := (frac_iff root.prim [] P []).mp hb
  simp only [List.nil_append,List.append_nil,List.length_nil,zero_add] at read
  apply st root hw hb (by omega)
  apply Marked.of_long _ (by dsimp;omega)
  exact Bar.of_long (by dsimp;omega) ⟨b,root,u,rfl⟩ rfl (by simpa only [Span.stop,zero_add] using complete_run read)

theorem Hub.Stream32.to53 (st : Stream32 T one W) : Stream53 T one W := by
  refine ⟨?_,?_⟩
  swap
  · intro Y A B eq q mq lo hi
    have good := Marks.mem_iff.mp mq
    have bd := stream_short_of (cost:=fun p => 31*p+1)
      (by intro v h P pw pv; exact Nat.lt_succ_of_le (st.width h pw pv)) eq good.current good.run.toReads lo.le hi.le
    have := good.long
    have := q.line.pos
    omega
  intro b root P hw hb
  have := st.width root hw hb
  have := root.prim.length_pos
  omega

namespace Track

theorem Ordered.window_split {D : Roots (Fin m × Bool)}
    (ord : Ordered D N p Y) (none : innerTurns N Y x q s = ∅) :
    ∃ j, j ≤ N ∧ (∀ i, On N i → i ≤ j → (Y.s i).start ≤ q) ∧
      ∀ i ∈ active N x, j < i → q+10*s ≤ (Y.s i).stop := by
  classical
  let good i := On N i ∧ (Y.s i).start ≤ q
  let j := Nat.findGreatest good N
  refine ⟨j,Nat.findGreatest_le _,?_,?_⟩
  · intro i hi le
    have last : good j := Nat.findGreatest_of_ne_zero (P:=good) (n:=N) rfl
      (hi.1.trans_le le).ne'
    rcases le.eq_or_lt with rfl|lt
    · exact last.2
    exact (ord.lt _ _ hi last.1 lt).le.trans last.2
  intro i mem lt
  obtain ⟨on,bit⟩ := mem_active.mp mem
  have left : q < (Y.s i).start := by
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P:=good) lt on.2 ⟨on,bad⟩
  by_contra! bad
  have inner : i ∈ innerTurns N Y x q s := mem_innerTurns.mpr ⟨⟨on,left,bad⟩,bit⟩
  rw [none] at inner
  exact Finset.notMem_empty i inner

/-- Leave a visible part of the preceding and following translates.
An active site coming from the boundary must stop at that preceding
copy, even if only its last eleven periods are present. -/
def Buffered (Y : Config m) (q v a d B : ℕ) : Prop :=
  ∃ V : Line (Fin m × Bool), V.p=v ∧ Reads Y.w V q (q+10*v) ∧
    q+v+11*d ≤ a+B ∧ a+8*v+11*d ≤ q+10*v

private theorem guard_left {I : Span} {p v : ℕ} {V : Line (Fin m × Bool)}
    (block : Reads Y.w V q (q+10*v)) (per : V.p=v)
    (fst : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (before : Bar (nextRoots T one) Y.w p I)
    (lo : q+v+11*d ≤ a+B) (hi : a+B < q+10*v) (wide : 22*d < B)
    (gap : B < v+d) (start : I.start ≤ q) :
    I.stop ≤ a+d := by
  by_contra! long
  obtain ⟨_,z,cz,pz,rz⟩ := fst
  obtain ⟨_,y,cy,_,ry⟩ := before
  change Run _ z a (a+B) at rz
  obtain ⟨u,cu,_,align⟩ := (nextRoots T one).translate cy 0 v
  have shared (i : ℕ) (le : a+B-11*d ≤ i) (lt : i ≤ a+B) :
      Y.w[i]? = some (u.letter i) := by
    have e := align (i-v)
    rw [Nat.add_sub_of_le (by omega),zero_add] at e
    rw [e,←ry.at_pos _ (by omega) (by omega),block.at_pos i (by omega) (by omega),
      block.at_pos (i-v) (by omega) (by omega)]
    have line := V.periodic (i-v)
    rw [per,Nat.sub_add_cancel (by omega)] at line
    rw [line]
  have agree : Match z u (a+B-11*d) (11*d) := by
    intro i le lt
    apply Option.some.inj
    rw [←rz.at_pos _ (by omega) (by omega)]
    exact shared _ le (by omega)
  have id : z=u := by
    by_contra ne
    have := (overlap cz cu ne agree).1
    omega
  exact rz.right (by rw [id];exact shared _ (by omega) le_rfl)

private theorem guard_right {I : Span} {p v : ℕ} {V : Line (Fin m × Bool)}
    (block : Reads Y.w V q (q+10*v)) (per : V.p=v)
    (last : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (after : Bar (nextRoots T one) Y.w p I)
    (hi : a+v+11*d ≤ q+10*v) (lo : q < a) (wide : 22*d < B)
    (gap : B < v+d) (stop : q+10*v ≤ I.stop) :
    a+B ≤ I.start+d := by
  by_contra! long
  obtain ⟨_,z,cz,pz,rz⟩ := last
  obtain ⟨_,y,cy,_,ry⟩ := after
  change Run _ z a (a+B) at rz
  obtain ⟨u,cu,_,align⟩ := (nextRoots T one).translate cy v 0
  have shared (i : ℕ) (le : a-1 ≤ i) (lt : i < a+11*d) :
      Y.w[i]? = some (u.letter i) := by
    have e := align i
    rw [zero_add,Nat.add_comm v] at e
    rw [e,←ry.at_pos _ (by omega) (by omega),block.at_pos i (by omega) (by omega),
      block.at_pos (i+v) (by omega) (by omega)]
    have line := V.periodic i
    rw [per] at line
    rw [line]
  have agree : Match z u a (11*d) := by
    intro i le lt
    apply Option.some.inj
    rw [←rz.at_pos _ (by omega) (by omega)]
    exact shared _ (by omega) lt
  have id : z=u := by
    by_contra ne
    have := (overlap cz cu ne agree).1
    omega
  exact rz.left (a-1) (by omega) (by rw [id];exact shared _ le_rfl (by omega))

theorem EightRuns.empty_cut (run : EightRuns T one Y q s a d B)
    (ord : Ordered (nextRoots T one) N p Y) (big : 22*d < B)
    (clean : Buffered Y q s a d B)
    (none : innerTurns N Y x q s = ∅) :
    ∃ j, AtCut T one Y (active N x) q s j a d B 7 := by
  obtain ⟨j,_,left,right⟩ := ord.window_split none
  have lo : q < a := by simpa using (run.copies 0 (by decide)).1
  have fst : Bar (nextRoots T one) Y.w d ⟨a,B⟩ := by
    simpa using (run.copies 0 (by decide)).2.2
  obtain ⟨last,hi,bar⟩ := run.copies 7 (by decide)
  obtain ⟨V,per,block,l,r⟩ := clean
  refine ⟨j,run.pos,big,by omega,run.step,lo,hi,⟨?_,?_⟩,.inr ⟨?_,?_⟩,fun t ht => (run.copies t (by omega)).2.2⟩
  · intro i active le
    exact (left i (mem_active.mp active).1 le).trans_lt lo
  · intro i active lt
    have last := right _ active lt
    have hit := ord.bar _ (mem_active.mp active).1
    by_contra! bad
    rcases bad.eq_or_lt with e|e
    · rw [(hit.inject bar e).1] at last
      exact hi.not_ge last
    exact hi.not_ge (last.trans (hit.order bar e).le)
  · intro i active le
    have on := (mem_active.mp active).1
    exact guard_left block per fst (ord.bar _ on) l (by omega) big run.step (left i on le)
  intro i active lt
  exact guard_right block per bar (ord.bar _ (mem_active.mp active).1) (by omega) last big
    run.step (right _ active lt)

private theorem marked_at_part {H K : Wd m} {y : Line (Fin m × Bool)}
    (h : Marked (nextRoots T one) P y.p ⟨0,P.length⟩ 22)
    (cut : Y.w = H++P++K) (read : Reads Y.w y H.length (H.length+P.length)) :
    ∃ a, H.length ≤ a ∧ a+22*y.p ≤ H.length+P.length ∧ y.clean a := by
  obtain ⟨x,cx,px,rx,a,l,r,cl⟩ := h
  obtain ⟨v,cv,pv,align⟩ := (nextRoots T one).translate cx 0 H.length
  change a+22*y.p ≤ 0+P.length at r
  have rel : v=y := by
    apply eq_of_one (s:=H.length) (n:=P.length) _ (pv.trans px) (by omega)
    intro i lo hi
    let j := i-H.length
    have e : H.length+j=i := Nat.add_sub_of_le lo
    have match₁ := align j
    rw [e,Nat.zero_add] at match₁
    rw [match₁]
    apply Option.some.inj
    have lt : j < P.length := by unfold j;omega
    rw [←read.at_pos i lo hi,cut,←e,at_middle H _ K lt]
    exact (rx.at_pos j (Nat.zero_le _) (by change j < 0+P.length;omega)).symm
  subst v
  refine ⟨H.length+a,by omega,by omega,?_⟩
  apply (Line.clean_transfer px.symm (fun j => ?_)).mpr cl
  simpa only [Nat.add_assoc,zero_add] using align (a+j)

set_option maxHeartbeats 800000 in
private theorem eight_marked {V y : Line (Fin m × Bool)}
    (block : Reads Y.w V q (q+10*V.p)) (cy : (nextRoots T one).family.current y)
    (run : Run Y.w y s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p)
    (step : B < V.p+y.p)
    (cl : ∃ t, s ≤ t ∧ t+22*y.p ≤ s+B ∧ y.clean t) :
    ∃ a, EightRuns T one Y q V.p a y.p B ∧
      Buffered Y q V.p a y.p B := by
  obtain ⟨t,l,r,clean⟩ := cl
  let a₀ := q+1+(s-q-1)%V.p
  let k₀ := (s-q-1)/V.p
  have left₀ : q < a₀ := by unfold a₀; omega
  have right₀ : a₀ ≤ q+V.p := by
    have := Nat.mod_lt (s-q-1) V.pos
    unfold a₀; omega
  have rep : s = a₀+k₀*V.p := by
    have := Nat.mod_add_div' (s-q-1) V.p
    unfold a₀ k₀; omega
  have pos := y.pos
  obtain ⟨a,left,right,bf,trans⟩ : ∃ a, q < a ∧ a+8*V.p+11*y.p ≤ q+10*V.p ∧
      q+V.p+11*y.p ≤ a+B ∧ ∀ i, V.letter (a-1+i) = V.letter (a₀-1+i) := by
    by_cases ok : q+V.p+11*y.p ≤ a₀+B
    · exact ⟨a₀,left₀,by omega,ok,fun _ => rfl⟩
    exact ⟨a₀+V.p,by omega,by omega,by omega,fun i => by
      rw [show a₀+V.p-1+i=a₀-1+i+V.p by omega,V.periodic]⟩
  have inside (j : ℕ) (le : j ≤ 7) : q < a+j*V.p ∧ a+j*V.p+B < q+10*V.p := by
    have := Nat.mul_le_mul_right V.p le
    omega
  suffices all : ∀ j, j ≤ 7 → Marked (nextRoots T one) Y.w y.p ⟨a+j*V.p,B⟩ 22 by
    refine ⟨a,⟨pos,by omega,step,?_⟩,⟨V,rfl,block,bf,right⟩⟩
    intro j hj
    obtain ⟨z,cz,pz,rz,_⟩ := all j (by omega)
    exact ⟨(inside j (by omega)).1,(inside j (by omega)).2,
      Bar.of_long (by dsimp;omega) cz pz rz⟩
  intro j hj
  obtain ⟨lo,hi⟩ := inside j hj
  obtain ⟨z,cz,pz,ez⟩ := (nextRoots T one).translate cy (s-1) (a+j*V.p-1)
  have copy (i : ℕ) (fit : i ≤ B+1) : Y.w[a+j*V.p-1+i]? = Y.w[s-1+i]? := by
    rw [block.at_pos _ (by omega) (by omega), block.at_pos _ (by omega) (by omega)]
    rw [show a+j*V.p-1+i = a-1+i+j*V.p by omega,
        show s-1+i = a₀-1+i+k₀*V.p by omega,
        periodic_add_mul V.periodic, periodic_add_mul V.periodic,trans]
  refine ⟨z,cz,pz,?_,a+j*V.p+(t-s),by dsimp;omega,by dsimp [Span.stop];omega,?_⟩
  · change Run Y.w z (a+j*V.p) (a+j*V.p+B)
    refine ⟨⟨by omega,by have := block.bound;omega,?_⟩,?_,?_⟩
    · intro i le lt
      let u := i-(a+j*V.p-1)
      have hu : a+j*V.p-1+u = i := by unfold u; omega
      have cp := copy u (by omega)
      rw [hu] at cp
      rw [cp,run.at_pos _ (by omega) (by omega),←hu,ez]
    · intro i h
      have cp := copy 0 (by omega)
      have letter := ez 0
      simp only [add_zero] at cp letter
      rw [show i=a+j*V.p-1 by omega,cp,letter]
      exact run.left _ (by omega)
    · have cp := copy (B+1) le_rfl
      have letter := ez (B+1)
      rw [show a+j*V.p-1+(B+1) = a+j*V.p+B by omega,
        show s-1+(B+1) = s+B by omega] at cp letter
      rw [cp,letter]
      exact run.right
  · apply (Line.clean_transfer pz (fun i => ?_)).mpr clean
    have lin := ez (t-s+1+i)
    rw [show s-1+(t-s+1+i)=t+i by omega,
      show a+j*V.p-1+(t-s+1+i)=a+j*V.p+(t-s)+i by omega] at lin
    exact lin


/-- The threshold 11 is enough to place eight runs.  The maximal
extension may be longer than the sample. -/
theorem EightRuns.of_cube (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (root : b ∈ (nextRoots T one).set) (frac : FracPower b P)
    (occ : P <:+: (List.replicate 3 W).flatten) (large : 11*b.length ≤ P.length)
    (mark : Marked (nextRoots T one) P b.length ⟨0,P.length⟩ 22) :
    ∃ a B, P.length ≤ B ∧ EightRuns T one Y F.length W.length a b.length B ∧
      Buffered Y F.length W.length a b.length B := by
  have len := occ.length_le
  rw [length_flatten_replicate] at len
  have pos := ((nextRoots T one).primitive _ root).length_pos
  have small : b.length < W.length := by omega
  obtain ⟨L,R,sub⟩ := occ
  let H := F ++ (List.replicate 1 W).flatten ++ L
  let K := R ++ (List.replicate 6 W).flatten ++ G
  have cut : Y.w = H ++ P ++ K := by
    have split : ten W = (List.replicate 1 W).flatten ++ (List.replicate 3 W).flatten ++
        (List.replicate 6 W).flatten := by
      rw [←flatten_replicate_add,←flatten_replicate_add];rfl
    rw [eq,split,←sub]
    simp only [H,K,List.append_assoc]
  have mlen := congrArg List.length sub
  simp only [List.length_append,length_flatten_replicate] at mlen
  have lower : F.length+W.length ≤ H.length := by simp [H]
  have upper : H.length+P.length+W.length ≤ F.length+10*W.length := by
    simp only [H,List.length_append,length_flatten_replicate,one_mul];omega
  obtain ⟨V,vp,block⟩ := ten_reads hw F G
  unfold ten at eq
  rw [←eq] at block
  obtain ⟨t,rd⟩ := (frac_iff ((nextRoots T one).primitive _ root) H P K).mp frac
  rw [←cut] at rd
  let y := lineOf b ((nextRoots T one).primitive _ root) t
  have py : y.p=b.length := rfl
  have cur : (nextRoots T one).family.current y := ⟨b,root,t,rfl⟩
  have diff : V ≠ y := fun e => small.ne (py.symm.trans ((congrArg Line.p e.symm).trans vp))
  obtain ⟨l,r,lo,hi,run⟩ := Windows.maximal (show Reads Y.w y _ _ from rd)
  have left : F.length < l := by
    by_contra! bad
    have both := block.common run.toReads (l:=F.length) (r:=H.length+P.length)
      le_rfl bad (by omega) hi
    exact diff (eq_of_sum both (by omega))
  have right : r < F.length+10*W.length := by
    by_contra! bad
    have both := block.common run.toReads (l:=H.length) (r:=F.length+10*W.length)
      (by omega) lo le_rfl bad
    exact diff (eq_of_sum both (by omega))
  have extended : Run Y.w y l (l+(r-l)) := by rw [Nat.add_sub_of_le run.order];exact run
  rw [←vp] at block
  have endp : l+(r-l)<F.length+10*V.p := by omega
  have fit := run_fit block extended left endp
  obtain ⟨c,lc,rc,cl⟩ := marked_at_part (T:=T) (one:=one) (y:=y) mark cut rd
  obtain ⟨a,run',all⟩ := eight_marked block cur extended left endp fit.1
    ⟨c,by omega,by omega,cl⟩
  rw [vp,py] at run' all
  exact ⟨a,r-l,by omega,run',all⟩

theorem EightRuns.of_stream (hw : NewFree T W) (old : Y.w ∈ T.Can k)
    (eq : Y.w = F++ten W++G) (root : b ∈ (nextRoots T one).set)
    (pw : FracPower W P) (frac : FracPower b P) (large : 11*b.length ≤ P.length)
    (mark : Marked (nextRoots T one) P b.length ⟨0,P.length⟩ 22) :
    ∃ a B, P.length ≤ B ∧ EightRuns T one Y F.length W.length a b.length B ∧
      Buffered Y F.length W.length a b.length B := by
  have short := (hw.stream_bounds one old ⟨F,G,eq.symm⟩ root pw frac).2
  obtain ⟨j,d,pre⟩ := S44b.frac_prefix_rot hw.1.length_pos pw
  have two : P <+: (List.replicate 2 (W.rotate j)).flatten :=
    S44b.prefix_pow_comparable pre (List.prefix_refl _)
      (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact of_cube hw.1 eq root frac (two.isInfix.trans (rotation_infix W j 2)) large mark

end Track
end Burnside253.Paths

