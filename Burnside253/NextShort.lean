-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraIndependent
import Burnside253.NextSeam201
import Burnside253.PhasePrice
import Burnside253.ExtraSpread
import Burnside253.NextBudgetSwitch
import Burnside253.NextLeftChart
import Burnside253.ShortGate49
import Burnside253.MirrorFront49
import Burnside253.MirrorInit
import Burnside253.NextNeighbor
import Burnside253.ReflectCoord
import Burnside253.Lower227Join

/-! Short active images. For a single active site only the zero
column is needed on the fixed side. Two separators beyond its end
supply this column, even when their source site is absent from
the other index. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {n : ℤ} {A B : Chain} {i : ℕ}

/-- An unmarked output uses more than n−112 periods at the source. -/
theorem short_source (v : Valid A n) (hi : live A i) {x : State}
    (bit : x i = true) (peak : ∀ a b, (entry A i).F a (x i) b < 88*(entry A i).p) :
    (n-112)*(entry A i).p < Sweep.len A zero i := by
  have up := peak false false
  have sum := ((v.table _ hi true).sum false false false).1
  simp only [Sweep.len,zero,site,Site.H,Bool.not_false,↓reduceIte,bit] at up sum ⊢
  rw [sub_mul]
  omega

/-- At a fixed word the minimizing row can still use the zero
column, and the minimizing column costs less than 12 from there.
It suffices that the alternative row agree in the zero column. -/
theorem long_of_column (v : Valid A n) (w : Valid B n) (lb : 195 ≤ n)
    (fixed : ZeroTest B n) (hi : live A i) (hj : live B i)
    (per : (entry A i).p = (entry B i).p)
    (col : ∀ l, (entry A i).F l true false = (entry B i).F l true false)
    {C : Prop} (cost : (entry B i).p < (entry B (i+1)).p ∨
      (∀ l b, (entry B i).F l b false = (entry B i).F l b true) ∨
      C)
    {x : State} (bit : x i = true)
    (wins : ∀ l, (paySite B i true).F l true false < (paySite B i true).F l false false) :
    C ∧ 60*(entry A i).p < (entry A i).F (x (i-1)) true false ∧
      ∃ l, 72*(entry A i).p < (entry A i).F l true false := by
  obtain ⟨l,b,best⟩ := w.best hj
  have z : Usable B n i true false := by
    have a := w.actual i true
    rw [show solve B n (next i true) = false by rw [zero_iff.mpr fixed];rfl] at a
    exact a
  have sum := ((w.table _ hj true).sum l false b).1
  have low := (w.rectangle hj (.inr best.left) z best).2.1 true
  have near := w.cheap hj (.inr best.right) z l true
  rw [zero_iff.mpr fixed] at low
  have tab := v.table _ hi true
  have left := tab.row l (x (i-1)) true false
  have size := mul_le_mul_of_nonneg_right lb (Int.natCast_nonneg (entry A i).p)
  simp only [Sweep.len,zero,site,Site.H,Bool.not_false,↓reduceIte,bit,← per]
    at sum low near left ⊢
  rw [← col] at low near
  have paid := (w.pay_rectangle hj (.inr best.left) z best).2.1 true
  rw [zero_iff.mpr fixed] at paid
  simp only [zero] at paid
  have top := wins l
  rcases cost with lg|flat|cheap
  · have eq : b = false := by
      have allow' := best.right
      rw [allow,zero_iff.mpr fixed] at allow'
      simpa [next,lg,zero] using allow'
    rw [eq] at paid
    exact (top.not_ge paid).elim
  · have eq : (paySite B i true).F l false b = (paySite B i true).F l false false := by
      cases b
      · rfl
      symm
      by_cases safe : eligible B i
      · rw [pay_as safe,pay_as safe]
        exact (safe true l false false true).2.2 (flat _ _) (flat _ _)
      rw [pay_plain safe]
      exact flat _ _
    rw [eq] at paid
    exact (top.not_ge paid).elim
  exact ⟨cheap,by omega,l,by omega⟩

end Burnside253.Incoming


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub WindowTurn
open Descending (Chain entry live State)
open Decided (fixedWords)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N i j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {g : Cube T (withRoots T) hn N p O}
    {A : Chain} {L U M V X Y : Wd m} {x : State}

namespace Records
private theorem doors {z : ℕ} {I : Square.Span}
    (bar : Square.Bar (nextRoots T hn) X d I) (lg : z+20*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧ e.length = d ∧
      X = H++ten c++[]++ten e++R ∧ H.length = I.start+z ∧
      (H++ten c++[]++ten e).length = I.start+z+20*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=z) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=z+10*d) (e:=0) bar (by omega)
  have a : H++ten c <+: X := ⟨U,s.symm⟩
  have b : K <+: X := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp a,List.prefix_iff_eq_take.mp b]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,le,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega

variable (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
include h

theorem short_input (hi : On N i) (bit : x i = true)
    (small : ¬g.Carried x i) :
    n*p i < (O.s i).width + 112*p i := by
  have li := h.isOn.mpr hi
  have row (l r : Bool) : (entry A i).F l (x i) r < 88*(entry A i).p := by
    rw [h.reading _ li,h.period _ li]
    suffices g.w (Cube.patch i l (x i) r) i < 88*p i by exact_mod_cast this
    by_contra! big
    have yes := (h.tags _ li l (x i) r).mpr (Marked.of_long ((g.valid _).bar _ hi) big)
    rw [h.untagged_carried hi small] at yes
    contradiction
  have lt := Incoming.short_source h.force_valid li bit row
  rw [h.period _ li,h.length_at li,g.start,sub_mul] at lt
  omega

include ix
/-- The state can be arbitrary here. Neither the short site nor
the later site has to occur with its full image in another chart. -/
theorem long_before_at [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] {z : ℕ} (lb : 195 ≤ n) (mem : X ∈ fixedWords T)
    (u : U <+: O.w) (u' : U <+: X) (hi : On N i) (hj : On N j) (lt : i < j)
    (before : (O.s i).stop ≤ (O.s j).start+z)
    (step : 10*p j ≤ z) (fits : z+20*p j ≤ (O.s j).width)
    (room : (O.s j).start+z+17*p j ≤ U.length)
    (gate : (O.s j).start+z+20*p j ≤ U.length ∨ Splice6 T) (bit : x i = true) :
    g.Carried x i := by
  obtain ⟨N',q,Y,B,f,iy,word,hf,_,front,fixed⟩ := front_fixed hn mem
  letI := front U.length
  obtain ⟨P,left⟩ := u
  obtain ⟨Q,right⟩ := u'
  have ey := (right.trans word.symm).symm
  have early := ix.viewer_earlier hj hi lt
  have pos := (g.pin_start.bar _ hj).pos
  have mks := ix.prefix_sites iy left.symm ey hi (by omega)
  obtain ⟨hi',_,per⟩ := mks i hi le_rfl
  obtain ⟨H,b,e,R,hb,he,ep,s,lh,le⟩ := doors (g.pin_start.bar _ hj) fits
  have both : (∀ l b, g.w (Cube.patch i l b false) i = f.w (Cube.patch i l b false) i) ∧
      (∀ l b, g.mark (Cube.patch i l b false) i 87 ↔ f.mark (Cube.patch i l b false) i 87) := by
    rcases gate with enough|six
    · have share : H++ten b++[]++ten e <+: U := List.prefix_of_prefix_length_le
        (show H++ten b++[]++ten e <+: O.w from ⟨R,s.symm⟩) ⟨P,left⟩ (by omega)
      obtain ⟨R',r⟩ := share.trans (show U <+: Y.w from ⟨_,ey.symm⟩)
      obtain ⟨cols,_,tags⟩ := g.barrier_tag_column f hi hi' s r.symm hb he (by omega)
        (fun a lo le => (mks a ⟨lo,le.trans hi.2⟩ le).2) listCode
      exact ⟨cols,tags⟩
    letI : Splice6 T := six
    have div : ten e = (List.replicate 6 e).flatten ++ (List.replicate 4 e).flatten :=
      flatten_replicate_add 6 4 e
    rw [div,← List.append_assoc,List.append_assoc (H++ten b++[]++_)] at s
    rw [div,← List.append_assoc,List.length_append,length_flatten_replicate,ep] at le
    have share : H++ten b++[]++(List.replicate 6 e).flatten <+: U :=
      List.prefix_of_prefix_length_le
        (show H++ten b++[]++(List.replicate 6 e).flatten <+: O.w from ⟨_,s.symm⟩) ⟨P,left⟩ (by omega)
    obtain ⟨R',r⟩ := share.trans (show U <+: Y.w from ⟨_,ey.symm⟩)
    obtain ⟨cols,_,tags⟩ := g.barrier_six_tag_column f hi hi' s r.symm hb he (by omega)
      (fun a lo le => (mks a ⟨lo,le.trans hi.2⟩ le).2) listCode
    exact ⟨cols,tags⟩
  obtain ⟨cols,tags⟩ := both
  have a := h.isOn.mpr hi
  have liveB := hf.isOn.mpr hi'
  by_contra missing
  obtain ⟨cheap,large,l,peak⟩ := Incoming.long_of_column h.force_valid hf.force_valid
    (by exact_mod_cast lb) fixed a liveB (by rw [h.period _ a,hf.period _ liveB,per])
    (fun l => by rw [h.reading _ a,hf.reading _ liveB,cols])
    (h.neighbor_cost hf ix iy left.symm ey hi hi' hj lt (by omega)) bit (by
      intro l
      apply hf.paid_low hf.force_valid liveB lb (l:=l) (s:=true) (b:=false)
      rw [Bool.eq_false_iff,Ne,hf.tags _ liveB,←tags,←h.tags _ a]
      have low := h.untagged_carried hi (x:=x) missing l false
      rw [bit] at low
      rw [low]
      decide)
  rw [h.period _ a,h.reading _ a] at large peak
  have mark : g.mark (Function.update x (i+1) false) i 59 := by
    apply Marked.of_long ((g.valid (Function.update x (i+1) false)).bar _ hi)
    change 60*p i ≤ g.w (Function.update x (i+1) false) i
    rw [g.reduce hi]
    simp only [Function.update_self,Function.update_of_ne (show i ≠ i+1 by omega),
      Function.update_of_ne (show i-1 ≠ i+1 by omega),bit]
    exact_mod_cast large.le
  apply missing
  intro _
  have next : On N (i+1) := ⟨by omega,lt.trans_le hj.2⟩
  have edge := g.pair next x
  have old := (g.valid (Function.update x (i+1) false)).toOrdered
  have now := (g.valid (Function.update x (i+1) true)).toOrdered
  have move : g.mark (Function.update x (i+1) false) i 59 →
      g.mark (Function.update x (i+1) true) i 48 :=
    (Marked.slide_near_front cheap edge.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hi next (by omega)) (now.lt _ _ hi next (by omega))
        (edge.left _ hi (by omega)) (by decide : 47 ≤ 48) (by unfold cost;split <;> omega)).1
  have base : g.mark (Function.update x (i+1) (x (i+1))) i 48 := by
    cases x (i+1)
    · exact Marked.weaken (d:=11) mark
    exact move mark
  rw [Function.update_eq_self] at base
  right
  refine ⟨Marked.weaken (d:=1) base,l,false,?_⟩
  rw [bit]
  exact_mod_cast peak


theorem long_before [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] (lb : 195 ≤ n) (mem : X ∈ fixedWords T)
    (u : U <+: O.w) (u' : U <+: X) (hi : On N i) (hj : On N j) (lt : i < j)
    (room : (O.s j).start+31*p j ≤ U.length) (bit : x i = true) :
    g.Carried x i := by
  have early := ix.viewer_earlier hj hi lt
  have size := ix.width_lower hj
  exact h.long_before_at ix (z:=11*p j) lb mem u u' hi hj lt early.le (by omega)
    (by omega) (by omega) (.inl (by omega)) bit

omit h ix in
private theorem inv_mem [Burnside253.Paths.Hub.Stable T] (lb : 144 ≤ n) (mem : X ∈ fixedWords T) :
    invRev X ∈ fixedWords T := by
  have c : Computed T X X := mem
  have strip := (c.input lb).inv
  obtain ⟨Y,b⟩ := (Computed.domain lb).mpr strip
  have eq := c.reflection b rfl
  rw [eq] at b
  exact b

omit h in
/-- Right-hand form of the preceding estimate. -/
theorem long_after_at [Burnside253.Paths.Hub.Stable T] [back : Backward ix V.length] {z : ℕ} (lb : 195 ≤ n) (mem : Y ∈ fixedWords T)
    (v : V <:+ O.w) (v' : V <:+ Y) (hi : On N i) (hj : On N j) (lt : j < i)
    (before : (O.s j).stop ≤ (O.s i).start+z)
    (step : 10*p j ≤ z) (fits : z+20*p j ≤ (O.s j).width)
    (room : O.w.length-(O.s j).stop+z+17*p j ≤ V.length)
    (gate : O.w.length-(O.s j).stop+z+20*p j ≤ V.length ∨ Splice6 T) (bit : x i = true) :
    g.Carried x i := by
  obtain ⟨q,Z,B,f,base,iy,hf,_⟩ := g.reversed_chart ix (by omega)
  letI : Forward iy (invRev V).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iy
  let y : State := fun a => x (N+1-a)
  have bits (a) (on : On N a) : y (N+1-a) = x a := by
    unfold y
    rw [show N+1-(N+1-a)=a by have := on.2;omega]
  have out := g.reflect_from f base bits
  have pre : invRev V <+: Z.w := by rw [base.word];exact prefix_invRev_of_suffix v
  have len := hf.long_before_at iy (z:=z) lb (inv_mem (by omega) mem) pre
    (prefix_invRev_of_suffix v') hi.reverse hj.reverse (by have := hi.2;omega)
    (by
      have bound := (g.pin_start.bar _ hj).bound
      rw [base.stop hi (g.pin_start.bar _ hi).bound, base.start hj]
      omega)
    (by rw [base.period j hj];exact step)
    (by rw [base.period j hj,base.width hj];exact fits)
    (by rw [base.start hj,base.period j hj,FreeGroup.invRev_length];exact room)
    (by rw [base.start hj,base.period j hj,FreeGroup.invRev_length];exact gate)
    ((bits i hi).trans bit)
  intro no
  have old := len (fun l r hit => no r l (by rw [bits i hi] at hit;exact ((g.reflected_at f base hi).tags r (x i) l).mpr hit))
  rcases old with full|⟨mk,l,r,wide⟩
  · left
    unfold Cube.mark at full ⊢
    rw [out.word,out.span i hi,out.period i hi] at full
    exact Marked.unmirror ((g.valid x).bar _ hi) (by decide) full
  right
  refine ⟨?_,r,l,?_⟩
  · unfold Cube.mark at mk ⊢
    rw [out.word,out.span i hi,out.period i hi] at mk
    exact Marked.unmirror ((g.valid x).bar _ hi) (by decide) mk
  rw [base.period i hi,bits i hi] at wide
  rw [(g.reflected_at f base hi).widths]
  exact wide

omit h in
theorem long_after [Burnside253.Paths.Hub.Stable T] [back : Backward ix V.length] (lb : 195 ≤ n) (mem : Y ∈ fixedWords T)
    (v : V <:+ O.w) (v' : V <:+ Y) (hi : On N i) (hj : On N j) (lt : j < i)
    (room : O.w.length-(O.s j).stop+31*p j ≤ V.length) (bit : x i = true) :
    g.Carried x i := by
  have contact := ((g.pin_start.bar _ hj).contact (g.pin_start.bar _ hi) (ix.strict hj hi lt).1).1
  have size := ix.width_lower hj
  unfold Square.Span.contact at contact
  exact long_after_at (g:=g) ix (z:=11*p j) lb mem v v' hi hj lt (by omega) (by omega)
    (by omega) (by omega) (.inl (by omega)) bit

end Records

open scoped Classical in
noncomputable def Cube.shortSites (g : Cube T (withRoots T) hn N p O) (x : State) : Finset ℕ :=
  (active N x).filter fun i => ¬g.Carried x i

theorem Cube.mem_shortSites : i ∈ g.shortSites x ↔
    (On N i ∧ x i = true) ∧ ¬g.Carried x i := by
  simp [Cube.shortSites]

namespace Cube
variable (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O) (lb : 205 ≤ n)
    (ha : X ∈ fixedWords T) (hb : Y ∈ fixedWords T)
    (pre : U <+: X) (suf : V <:+ Y) (e : O.w = U++M++V)
    (seam : Seam (nextRoots T hn) U M V)

include ix lb ha hb pre suf e
/-- Every index strictly between two short active sites has too
little room on both fixed sides, hence touches the seam. -/
theorem short_between [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] {t : ℕ} (hi : i ∈ g.shortSites x) (hj : j ∈ g.shortSites x)
    (lo : i < t) (up : t < j) :
    U.length < (O.s t).start+31*p t ∧
    (O.s t).stop < U.length+M.length+31*p t ∧ Meets U M (O.s t) := by
  obtain ⟨⟨oi,bi⟩,si⟩ := mem_shortSites.mp hi
  obtain ⟨⟨oj,bj⟩,sj⟩ := mem_shortSites.mp hj
  obtain ⟨_,h,_⟩ := g.frames ix (g.priority listCode)
  have on : On N t := ⟨oi.1.trans lo,up.le.trans oj.2⟩
  have l : U.length < (O.s t).start+31*p t := by
    by_contra! room
    have sub : U <+: O.w := ⟨M++V,by rw [e,List.append_assoc]⟩
    exact si (h.long_before ix (by omega) ha sub pre oi on lo room bi)
  have r : (O.s t).stop < U.length+M.length+31*p t := by
    have room : V.length < O.w.length - (O.s t).stop + 31*p t := by
      by_contra! no
      exact sj (Records.long_after (g:=g) ix (by omega) hb ⟨U++M,e.symm⟩ suf oj on up no bj)
    rw [e,List.length_append,List.length_append] at room
    have bound := (g.pin_start.bar t on).bound
    rw [e,List.length_append,List.length_append] at bound
    omega
  refine ⟨l,r,?_⟩
  have := ix.width_lower on
  unfold Meets Square.Span.stop
  unfold Square.Span.stop at r
  omega



include seam
/-- Every intermediate site has width strictly less than 93 periods.
Indeed an interval of width 93 would use over 31 periods of the seam
and so be the unique exceptional interval, itself below 93. -/
theorem short_middle [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] {t : ℕ} (hi : i ∈ g.shortSites x) (hj : j ∈ g.shortSites x)
    (lo : i < t) (up : t < j) : (O.s t).width < 93*p t := by
  obtain ⟨l,r,_⟩ := g.short_between ix lb ha hb pre suf e hi hj lo up
  have on : On N t := ⟨(mem_shortSites.mp hi).1.1.1.trans lo,
      up.le.trans (mem_shortSites.mp hj).1.1.2⟩
  have bar := g.pin_start.bar t on
  rw [e] at bar
  obtain ⟨_,_,recog⟩ := seam.recognize
  by_contra! bad
  have long : max (O.s t).start U.length + 31*p t <
      min (O.s t).stop (U.length+M.length) := by
    have := bar.pos
    unfold Square.Span.stop at r ⊢
    omega
  exact bad.not_gt (recog bar long).2.2

theorem no_three_short [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] {t : ℕ} (hi : i ∈ g.shortSites x) (ht : t ∈ g.shortSites x)
    (hj : j ∈ g.shortSites x) (lo : i < t) (up : t < j) : False := by
  have small := g.short_middle ix lb ha hb pre suf e seam hi hj lo up
  obtain ⟨_,h,_⟩ := g.frames ix (g.priority listCode)
  obtain ⟨⟨on,bit⟩,short⟩ := mem_shortSites.mp ht
  have large := h.short_input on bit short
  have := Nat.mul_le_mul_right (p t) lb
  omega

theorem short_span [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] (hi : i ∈ g.shortSites x) (hj : j ∈ g.shortSites x) : j ≤ i+4 := by
  by_contra! far
  have u := (mem_shortSites.mp hi).1.1.1
  have v := (mem_shortSites.mp hj).1.1.2
  have a := (g.short_between ix lb ha hb pre suf e hi hj
    (show i < i+1 by omega) (by omega)).2.2
  have b := (g.short_between ix lb ha hb pre suf e hi hj
    (show i < i+4 by omega) (by omega)).2.2
  have := seam.three ix e ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ a b
  omega

/-- Uniform in the state, including intermediate vertices of the
cube. -/
theorem short_count [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] (x : State) : (g.shortSites x).card ≤ 2 := by
  let s := g.shortSites x
  by_cases ne : s.Nonempty
  · let a := s.min' ne
    let b := s.max' ne
    have sa : a ∈ s := s.min'_mem ne
    have sb : b ∈ s := s.max'_mem ne
    have sub : s ⊆ {a,b} := by
      intro t ht
      have lo : a ≤ t := s.min'_le t ht
      have up : t ≤ b := s.le_max' t ht
      rcases lo.eq_or_lt with rfl|lo
      · simp
      rcases up.eq_or_lt with rfl|up
      · simp
      exact (g.no_three_short ix lb ha hb pre suf e seam sa ht sb lo up).elim
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le a {b}).trans (by simp))
  change s.card ≤ 2
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  decide

end Cube
namespace Cube
variable (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O)
    (lb : 195 ≤ n)
    (ha : X ∈ fixedWords T) (hb : Y ∈ fixedWords T)

include ix lb

/-- If a turned image is missing, the input has a clean interval of
87 periods. This preserves phase information at both ends. -/
theorem short_input_mark (hi : i ∈ g.shortSites x) :
    Marked (nextRoots T hn) O.w (p i) (O.s i) 87 := by
  obtain ⟨⟨on,bit⟩,no⟩ := mem_shortSites.mp hi
  obtain ⟨_,h,_⟩ := g.frames ix (g.priority listCode)
  have off := h.untagged_carried on (x:=x) no false false
  rw [bit] at off
  rcases complementary_marks (hn:=hn) (j:=87) (g.pin_step on).side g.rules.selected
      (by omega) with mark|mark
  · exact mark
  have yes := (h.tags i (h.isOn.mpr on) false true false).mpr mark
  rw [off] at yes
  contradiction

include ha hb

/-- The left pair fits in thirty periods, the right in twenty-nine
periods measured from a *clean* endpoint. Their complement has
more than thirty periods on the seam. -/
theorem no_three203 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] [Splice6 T] (pre : U <+: X) (suf : V <:+ Y) (e : O.w = U++M++V)
    (seam : ClearCross (nextRoots T hn) U M V)
    {t : ℕ} (hi : i ∈ g.shortSites x) (ht : t ∈ g.shortSites x)
    (hj : j ∈ g.shortSites x) (lo : i < t) (up : t < j) : False := by
  obtain ⟨⟨oi,bi⟩,si⟩ := mem_shortSites.mp hi
  obtain ⟨⟨oj,bj⟩,sj⟩ := mem_shortSites.mp hj
  obtain ⟨_,h,_⟩ := g.frames ix (g.priority listCode)
  have ot := (mem_shortSites.mp ht).1.1
  obtain ⟨z,cz,pz,rz,a,l,r,c⟩ := g.short_input_mark ix lb ht
  have bar := g.pin_start.bar _ ot
  have bound := bar.bound
  have pos := bar.pos
  obtain ⟨_,u,cu,_,ru⟩ := g.pin_start.bar _ oi
  obtain ⟨_,v,cv,_,rv⟩ := g.pin_start.bar _ oj
  have good : Marks.Good _ _ ⟨z,(O.s t).start,(O.s t).stop⟩ :=
    ⟨cz,rz,a,l,by change a+47*z.p ≤ (O.s t).stop;omega,c⟩
  obtain ⟨ll,le⟩ := ix.strict oi ot lo
  obtain ⟨rl,re⟩ := ix.strict ot oj up
  have before : (O.s i).stop < a+10*z.p := good.before cu ru ll le l c
  have after : a+40*z.p+37*z.p < (O.s j).start :=
    good.after cv rv rl re (by change a+40*z.p+47*z.p ≤ (O.s t).stop;omega) ((z.clean_mul a 40).mpr c)
  have smallL : U.length < a+30*p t := by
    by_contra! room
    have sub : U <+: O.w := ⟨M++V,by rw [e,List.append_assoc]⟩
    apply si
    apply h.long_before_at ix (z:=a+10*p t-(O.s t).start) lb ha sub pre oi ot lo
      (by omega) (by omega) _ (by omega) (.inl (by omega)) bi
    unfold Square.Span.stop at r
    omega
  have smallR : a+60*p t < U.length+M.length := by
    by_contra! room
    rw [e,List.length_append,List.length_append] at bound
    apply sj
    apply Records.long_after_at (g:=g) ix (z:=(O.s t).stop-(a+77*p t))
      lb hb ⟨U++M,e.symm⟩ suf oj ot up (by omega) (by omega) _
      (by rw [e,List.length_append,List.length_append];omega) (.inr ‹Splice6 T›) bj
    unfold Square.Span.stop at r ⊢
    omega
  rw [e] at rz
  exact seam z _ _ a cz rz l (by omega) c (by omega) (by omega)

end Cube
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub WindowTurn
open Descending (Chain entry live State)
open Decided (fixedWords)
open Burnside253.Step (withRoots)
variable {m n k N K i j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O Y : Config m} {p q : ℕ → ℕ} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn K q Y} {A B : Chain} {L U M V X Z : Wd m} {x : State}

theorem Cube.rich_carried (g : Cube T (withRoots T) hn N p O) (hi : On N i)
    (seen : g.Carried x i) : Square.Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) := by
  apply rich_iff_mark.mpr
  by_cases basic : ∀ l r, ¬g.mark (Cube.patch i l (x i) r) i 87
  · rcases seen basic with full|⟨mk,_⟩
    · exact Marked.weaken (d:=3) full
    exact mk
  push Not at basic
  obtain ⟨l,r,yes⟩ := basic
  let y := Function.update x (i+1) r
  have pos := hi.1
  have mark : g.mark (Function.update y (i-1) l) i 87 := by
    rw [g.mark_reduce hi]
    simp only [y,Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
      Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i+1 ≠ i-1 by omega)]
    exact yes
  have mid : g.mark y i 67 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) mark
  exact g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O)
  (tg : ∀ i, live A i → (entry A i).tie = g.priority listCode i)
include h ix tg

theorem transfer_count [st : Stable T] (hf : Records f B) (iy : Index (nextRoots T hn) K q Y)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority listCode i) (w : Y.w = O.w) :
    (g.unmarkedActive (Incoming.solve A n)).card ≤ (f.shortSites (Incoming.solve B n)).card := by
  have c : Contact g f zero := ⟨by rw [g.start];exact w.symm⟩
  have ga := h.force_valid
  have gb := hf.force_valid
  have pin := c.pin_left208 h ga iy st.mix (by have := st.lb;omega)
  have pin' := c.edge_right208 st.mix ix hf st.lb
  have same := c.edge_sync h hf pin pin' listCode_injective st.ho st.hs st.hk tg tf
  have bits : MatchBits N K (g.v zero) Y (Incoming.solve A n) (Incoming.solve B n) := by
    refine ⟨?_,?_,?_⟩
    · intro i j hit
      have eq := same.solve_eq (ga.relabel zero) gb hit
      rw [ga.relabel_solve zero (h.isOn.mpr hit.1)] at eq
      exact eq
    · intro i hi active
      by_contra! miss
      have e := (pin i (((Incoming.relabel_mirror A zero).places i).mpr (h.isOn.mpr hi)) miss).1
      rw [ga.relabel_solve zero (h.isOn.mpr hi)] at e
      exact Bool.noConfusion (active.symm.trans e)
    · intro j hj active
      by_contra! miss
      rw [(pin' j (hf.isOn.mpr hj) miss).1] at active
      contradiction
  have after := c.after_iff bits
  let a := Incoming.solve A n
  let b := Incoming.solve B n
  have out : (g.v a).w = (f.v b).w := after.1
  have lift (i : ℕ) (hi : i ∈ g.unmarkedActive a) :
      ∃ j ∈ f.shortSites b, MatchSites N K (g.v a) (f.v b) i j := by
    obtain ⟨⟨on,bit⟩,lost⟩ := Cube.mem_unmarkedActive.mp hi
    obtain ⟨j,hit⟩ := bits.2.1 _ on bit
    have next : MatchSites N K (g.v a) (f.v b) i j := (after.2 _ _).mp hit
    refine ⟨j,Cube.mem_shortSites.mpr ⟨⟨hit.2.1,(bits.1 i j hit).symm.trans bit⟩,?_⟩,next⟩
    intro seen
    obtain ⟨eq,per⟩ := next.span_period (g.valid _).toOrdered (f.valid _).toOrdered out
    apply lost
    rw [eq,per,out]
    exact f.rich_carried hit.2.1 seen
  choose! send inside hits using lift
  apply Finset.card_le_card_of_injOn send
  · exact fun _ hi => inside _ hi
  intro i hi j hj eq
  have hs := hits i hi
  rw [eq] at hs
  exact hs.left_unique (hits _ hj) (g.valid _).toOrdered

theorem short_count203 [Stable T] [Splice6 T] (lb : 195 ≤ n)
    (ha : X ∈ fixedWords T) (hb : Z ∈ fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (e : O.w = U++M++V)
    (seam : Seam (nextRoots T hn) U M V)
    (window : CheapInput T hn X Z O.w) :
    (g.unmarkedActive (Incoming.solve A n)).card ≤ 2 := by
  have comp := Computed.make g ix h tg
  rcases window with high|⟨U',M',V',e',l,r,thin⟩
  · obtain ⟨K,q,Y,B,f,iy,w,hf,tf,front,back,_⟩ :=
      flex_ends (d:=U.length) (e:=V.length) hn comp (by rw [e,List.length_append,List.length_append];omega)
    exact (h.transfer_count ix tg hf iy tf w).trans (f.short_count iy high ha hb pre suf (w.trans e) seam _)
  obtain ⟨K,q,Y,B,f,iy,w,hf,tf,front,back,_⟩ :=
    flex_ends (d:=U'.length) (e:=V'.length) hn comp (by rw [e',List.length_append,List.length_append];omega)
  apply le_trans (h.transfer_count ix tg hf iy tf w)
  let s := f.shortSites (Incoming.solve B n)
  by_cases ne : s.Nonempty
  · let a := s.min' ne
    let b := s.max' ne
    have sa : a ∈ s := s.min'_mem ne
    have sb : b ∈ s := s.max'_mem ne
    have sub : s ⊆ {a,b} := by
      intro t ht
      have lo : a ≤ t := s.min'_le t ht
      have up : t ≤ b := s.le_max' t ht
      rcases lo.eq_or_lt with rfl|lo
      · simp
      rcases up.eq_or_lt with rfl|up
      · simp
      exact (f.no_three203 iy lb ha hb l r (w.trans e') thin sa ht sb lo up).elim
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le a {b}).trans (by simp))
  change s.card ≤ 2
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  decide

#print axioms transfer_count
#print axioms short_count203
end Records
end Burnside253.Paths.Track
