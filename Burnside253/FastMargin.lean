import Burnside253.Redirect
import Burnside253.FastProtect
-- SPDX-License-Identifier: GPL-3.0-only

open Burnside253.Paths.Hub
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live)
open Track.Cube (patch)
variable {m n k N M z i σ c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y O' : Config m} {A B : Chain}
    {D D' : RankData m} {g : Cube T D hn N p O} {f : Cube T D' hn M q O'}
    {P Q a F G W X U : Wd m}

namespace Track.Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (src : U <+: O.w) (bit : z ∈ active N (Incoming.solve A n))
    (face : LeftFace T hn O Y z σ c π d)
    (single : SingleFace T hn O (g.v (patch z false true false)) z π)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T hn W a P Q i) (hw : Primitive W)
    (num : 4 ≤ (mark.sheet F.length).whole c d)
include h ix fw tg src bit face single stream eq lo hi mark hw num


theorem soft_reader53Fast [NarrowBound T] (lb : 195 ≤ n) (hf : Records f B) (iy : Index (nextRoots T hn) M q O') [fy : Directed iy]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (test : Incoming.ZeroTest B n) (pre : U <+: O'.w)
    (fit : mark.pinEnd F.length c π ≤ U.length) :
    On M (z+1) ∧ (O'.s (z+1)).start < mark.pinEnd F.length c π ∧
      2*max π (O'.s (z+1)).start + 87*q (z+1) < 2*(O'.s (z+1)).stop ∧
      ReaderBound (nextRoots T hn) O'.w (max π (O'.s (z+1)).start)
        (O'.s (z+1)).stop (q (z+1)) := by
  obtain ⟨on,win⟩ := mem_active.mp bit
  obtain ⟨L,b,J,R,ex,root,per,old,two⟩ := face.soft_pair eq mark (by omega)
  have first : (L++ten b).length = mark.pinEnd F.length c π := by
    rw [List.length_append,ten,length_flatten_replicate,old,per];rfl
  have start : π ≤ L.length := (Nat.le_add_right _ _).trans old.ge
  have ex' : O.w = L++ten b++(J++ten b++R) := by simp only [ex,List.append_assoc]
  have common : L++ten b <+: O'.w :=
    (List.prefix_of_prefix_length_le (show L++ten b <+: O.w from ⟨_,ex'.symm⟩)
      src (first.le.trans fit)).trans pre
  obtain ⟨S,ey⟩ := common
  have yes := h.allowed_next hf ix iy tg tf test on ex ey.symm root root
    (face.old.trans start) (fun alt => two.trans
      (face.soft_two_inner eq mark ix on stream hw lo hi num alt)) (single.kept ex' start) win
  have visible := (mark.pin_before (π:=π) (by omega : 1 ≤ (mark.sheet F.length).whole c d)).1.trans_le fit
  obtain ⟨on',span,per,absorb⟩ := ix.grid_prefix iy on pre src face.old face.absorbed visible
  have hand := g.handover f on on' ex' ey.symm root span per start single
  obtain ⟨live',wide⟩ := hf.reader216 (by omega) on' absorb hand yes
  have early := h.soft_reader ix tg src bit face single stream eq lo hi mark hw num hf iy tf test
    pre fit
  exact ⟨live',early.2.1,wide,hf.reader_guard (by omega) on' absorb hand yes⟩

end Track.Records
end Burnside253.Paths


namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live)
open Track.Cube (patch)
variable {m n k N M z i σ c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y O' : Config m} {A B : Chain}
    {D D' : RankData m} {g : Cube T D hn N p O} {f : Cube T D' hn M q O'}
    {P Q a F G W X U : Wd m}

namespace Track.Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (src : U <+: O.w) (bit : z ∈ active N (Incoming.solve A n))
    (face : LeftFace T hn O Y z σ c π d)
    (single : SingleFace T hn O (g.v (patch z false true false)) z π)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T hn W a P Q i) (hw : Primitive W)
    (num : 4 ≤ (mark.sheet F.length).whole c d)
include h ix fw tg src bit face single stream eq lo hi mark hw num



theorem soft_armFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (lb : 195 ≤ n) (short : Stream12 T hn W)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X)
    (fit : mark.pinEnd F.length c π ≤ U.length)
    (full : U.length ≤ π+(d-c)) : ArmReader T hn X U := by
  obtain ⟨M,q,O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed hn fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre ⊢
  obtain ⟨after,early,long,shield⟩ := h.soft_reader53Fast ix tg src bit face single stream eq lo hi mark
    hw num lb hf iy tf test pre fit
  obtain ⟨_,_,ex⟩ := h.soft_reader ix tg src bit face single stream eq lo hi mark
    hw num hf iy tf test pre fit
  obtain ⟨u,hit,span,per⟩ := iy.label after
  have bar : Square.Bar (nextRoots T hn) O'.w (q (z+1)) (O'.s (z+1)) := by
    rw [span,per];exact Square.marked_bar hit
  obtain ⟨_,y,cy,py,run⟩ := bar
  let t := max π (O'.s (z+1)).start
  have visible := (mark.pin_before (π:=π) (by omega : 1 ≤ (mark.sheet F.length).whole c d)).1.trans_le fit
  have start : t < U.length := max_lt visible (early.trans_le fit)
  have last := ex full
  have rd := run.toReads.restrict (a:=t) (b:=(O'.s (z+1)).stop) (le_max_right ..)
    (start.trans last).le le_rfl
  refine ⟨y,t,_,cy,rd,start,?_,?_,by unfold t;omega⟩
  swap
  · rw [py]
    exact .inr shield
  have sub := face.slice.of_prefix (e:=c+(U.length-π)) pre src (by omega) (by omega) (by omega)
  have part := rd.restrict (b:=U.length) le_rfl start.le last.le
  obtain ⟨y',cy',py',rd'⟩ := sub.transfer cy part (le_max_left ..) (by omega)
  have ord := face.order
  have le : π ≤ t := le_max_left ..
  have := stream_short (c:=12) short.short eq cy' rd' (by omega) (by omega)
  omega

end Track.Records
end Burnside253.Paths


namespace Burnside253.Incoming
open Descending Adaptive Paths
variable {A B : Chain} {n : ℤ} {i j : ℕ}


end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site flat)
open Square (Span Bar)
open Cube (patch)
variable {m n k i j N N' K : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {p p' : ℕ → ℕ}
    {O O' : Config m} {L U R a S V P X b : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
    {code : Wd m → ℕ}

theorem ReturnPair.keepFast [NarrowBound T] (pair : ReturnPair g f i L.length) (hf : Records f B)
    (lb : 195 ≤ n) (h : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (gap : ReturnGap (nextRoots T hn) O'.w (O'.s i).stop L.length K)
    (cost : K ≤ 32) (l r : Bool) (yes : Incoming.allow B n zero i true r = true) :
    f.w (patch i l false false) i = f.w (patch i l false r) i := by
  cases r
  · rfl
  obtain ⟨_,_,π,cut⟩ := (f.pin_step pair.on').side.face_cut (one:=hn) f.rules.selected
  obtain ⟨on,wide⟩ := hf.reader216 (by omega) pair.on' cut.absorbed (.of_cut cut) yes
  rcases lt_trichotomy (O'.s (i+1)).start L.length with early|hit|late
  · obtain ⟨_,x,cx,per,run⟩ := f.pin_start.bar _ on
    have small := gap.short32 cost (ready_bar h f.rules.selected init) rfl cx run.toReads early
    have := cut.old
    omega
  · exact pair.flat on hit l false
  obtain ⟨Z,hz⟩ := ready_gate h
  apply f.unturned pair.on' (P:=L) (U:=Z++R) (by rw [init,←hz];simp only [List.append_assoc])
    h.root pair.earlier.le _ l
  exact fun _ => ready_after h f.rules.selected init long f.pin_start on late

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) [fw : Directed ix] (iy : Index (nextRoots T hn) N' p' O') [fy : Directed iy]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j)
    (fixed : Incoming.ZeroTest B n)
    (pair : ReturnPair g f i L.length)
    (ready : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (flatA : ∀ l s, g.w (patch i l s false) i = g.w (patch i l s true) i)
include h hf ix iy fw fy tg tf fixed pair ready init long flatA

theorem return_fullFast [NarrowBound T] (lb : 195 ≤ n)
    (gap : ReturnGap (nextRoots T hn) O'.w (O'.s i).stop L.length K)
    (cost : K ≤ 32) : Incoming.solve A n i = false := by
  obtain ⟨_,_,_,e,e',stop⟩ := pair.pre
  have pref := h.prefix_match hf ix iy e e' pair.on stop tg tf
  obtain ⟨col,tie,tags⟩ := g.return_tag_column f pair code
  refine h.last_from_columns hf pref fixed col tags ?_ ?_ ?_
  · intro l s
    change (entry A i).F l s false = (entry A i).F l s true
    rw [h.reading _ pref.lastA,h.reading _ pref.lastA,flatA]
  · intro l r yes
    rw [hf.reading _ pref.lastB,hf.reading _ pref.lastB,
      pair.keepFast hf lb ready init long gap cost l r yes]
  · intro left right other
    rw [tg _ pref.lastA,tf _ pref.lastB,tie]
    rfl

end Records
end Burnside253.Paths.Track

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


theorem Records.directed_margin [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : Records g A) (ix : Index (nextRoots T one) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 195 ≤ n) (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream32 T one W) (short : Stream12 T one W) (hw : Primitive W)
    (miss : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (hull : MarkFrame g (Incoming.solve A n) mark F G j l r s) :
    ∃ c π, Margin mark F X U O.w (g.v (Incoming.solve A n)).w l r s c π := by
  let S := active N (Incoming.solve A n)
  let D := S.filter (· ≤ j)
  have cp := hull.copy
  have le := hull.order
  have low := hull.low
  by_cases ex : D.Nonempty
  swap
  · have none : ∀ u ∈ S, j < u :=
      fun u hu => lt_of_not_ge (fun le => ex ⟨u,Finset.mem_filter.mpr ⟨hu,le⟩⟩)
    have len := cp.toClearCopy.no_previous none src miss (by omega)
    have := cp.first none
    exact ⟨_,_,le_refl _,low,by omega,GridSlice.grow_head cp.toClearCopy none low le,
      .inl rfl,.inr ⟨rfl,fun h => (h.not_ge len).elim,.inl len⟩⟩
  let z := D.max' ex
  obtain ⟨bit,zj⟩ := Finset.mem_filter.mp (D.max'_mem ex)
  have last : ∀ u ∈ S, u ≤ j → u ≤ z :=
    fun u hu le => Finset.le_max' _ u (Finset.mem_filter.mpr ⟨hu,le⟩)
  obtain ⟨u,v,first,lv,early⟩ := hull.left
  obtain ⟨b,e,second,br,late⟩ := hull.right
  obtain ⟨start,stop⟩ := early z bit zj
  obtain ⟨f,c,π,face,cut,solo,off⟩ :=
    cp.left_face bit first second stop (by omega)
      (fun w hw zw => (late _ hw (lt_of_not_ge (fun le => zw.not_ge (last _ hw le)))).2) zj last
  have on := (mem_active.mp bit).1
  have sl := face.slice.reduce_end (show c ≤ r by omega) (by omega)
  by_cases clip : c < F.length
  · have old : (O.s z).stop ≤ π := face.old
    have early : (O.s z).start ≤ π+(F.length-c) := by unfold Span.stop at old;omega
    exact ⟨_,_,le_refl _,low,by omega,sl.crop clip.le (by omega),.inl rfl,
      .inr ⟨rfl,(fun _ _ => ⟨N,p,O,A,g,rfl,rfl,ix,fw,h,tg,z,bit,_,_,_,_,face,solo,
        stop.trans (first.bounds.1.le.trans (lv.trans (le.trans (br.trans (Nat.le_succ _))))),clip.le,rfl,by intro bad;omega⟩),.inr (h.clear_left ix tg fixed pre src bit early)⟩⟩
  have vc := first.bounds.1
  have hi : r ≤ F.length+10*W.length := hull.high
  have cl : F.length ≤ c := by omega
  refine ⟨c,π,cl,by omega,off,sl,.inr (face.wall (g.pin_start.bar _ on)),.inl ?_⟩
  have sub : LeftFace T one O (g.v (Incoming.solve A n)) z f c π r :=
    ⟨face.old,face.absorbed,face.start,face.stop,face.cut,face.output,
      sl.order,sl.bound,sl.oldBound,sl.copy⟩
  let H := mark.sheet F.length
  have num := hull.count
  have four : 4 ≤ H.whole c r := by
    have := H.starts_mono (show c ≤ l by omega)
    change 4 ≤ H.whole l r at num
    unfold Grid.whole at num ⊢;omega
  have cap := h.soft_full ix tg src bit sub solo.single stream hull.eq cl hi mark hw four fixed pre
  have fc := face.cut
  refine ⟨max F.length f,le_max_left ..,by omega,
    ⟨N,p,O,A,g,rfl,rfl,ix,fw,h,tg,z,bit,_,_,_,_,face,solo,
      stop.trans (first.bounds.1.le.trans (lv.trans (le.trans (br.trans (Nat.le_succ _))))),le_rfl,by omega,
      fun _ => ⟨rfl,rfl,rfl⟩⟩,?_,?_,cap,?_,?_⟩
  · have pos := mark.mark_pos
    by_cases yes : F.length ≤ f
    · obtain ⟨_,y,cy,_,run⟩ := (g.valid _).bar _ on
      rw [max_eq_right yes]
      exact mark.leftOK hw hull.eq _ cy _ (by omega)
        (run.toReads.restrict start yes face.stop)
    intro bad
    omega
  · simpa only [max_eq_right cl] using (face.flank ((g.valid _).bar _ on) start).2
  swap
  · intro d fit sum
    have limit := ((H.contains_iff (a:=c) (b:=r) (i:=H.starts c+2)).mpr
      ⟨by omega,by unfold Grid.whole at four;omega⟩).2.2
    change U.length < π+(H.hi (H.starts c+2)-c) at cap
    apply h.full_donor ix tg fixed pre src bit sub solo.single fit (by omega)
      short hull.eq mark hw cl hi four
    rcases le_total F.length f with a|a
    · rwa [max_eq_right a] at sum
    rw [max_eq_left a] at sum
    have z := H.ends_le_starts F.length
    have z' : H.starts F.length = 0 := sheet_zero mark _
    have w := H.ends_mono a
    change H.ends d = H.ends F.length + 4 at sum
    change H.ends d = H.ends f + 4
    omega
  intro fit
  apply h.soft_armFast ix tg src bit sub solo.single stream hull.eq cl hi mark hw four lb short fixed pre fit
  change U.length < π+(H.hi (H.starts c+2)-c) at cap
  have bound := ((H.contains_iff (a:=c) (b:=r) (i:=H.starts c+2)).mpr
    ⟨by omega,by unfold Grid.whole at four;omega⟩).2.2
  omega

theorem Records.marginFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 195 ≤ n) (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream32 T one W) (short : Stream12 T one W) (hw : Primitive W)
    (miss : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (hull : MarkFrame g (Incoming.solve A n) mark F G j l r s) :
    ∃ c π, Margin mark F X U O.w (g.v (Incoming.solve A n)).w l r s c π := by
  obtain ⟨M,q,H,B,u,iy,word,hf,tf,front,v,hv,out,copy,pairs⟩ :=
    h.redirect ix tg hull.copy
  have reroute : MarkFrame u (Incoming.solve B n) mark F G v l r s := by
    refine ⟨out.trans hull.eq,hv,hull.order,hull.low,hull.high,copy,hull.count,?_,?_⟩
    · obtain ⟨a,b,gate,fit,early⟩ := hull.left
      refine ⟨a,b,out.symm ▸ gate,fit,?_⟩
      intro x hx le
      obtain ⟨j,hj,order,same⟩ := pairs x hx
      rw [←same]
      exact early _ hj (order.mpr le)
    obtain ⟨a,b,gate,fit,late⟩ := hull.right
    refine ⟨a,b,out.symm ▸ gate,fit,?_⟩
    intro x hx lt
    obtain ⟨j,hj,order,same⟩ := pairs x hx
    rw [←same]
    exact late _ hj (by omega)
  rw [←word] at src ⊢
  rw [←out] at miss ⊢
  exact hf.directed_margin iy tf lb fixed pre src stream short hw miss reroute

#print axioms Records.marginFast
end Burnside253.Paths.Track
