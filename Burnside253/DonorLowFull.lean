-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorLowExpose
import Burnside253.CoreReturn
import Burnside253.MirrorInit
import Burnside253.NextOnePay
import Burnside253.DonorLowRestore
import Burnside253.PinMix209
import Burnside253.NextCentral
import Burnside253.NextBudgetEqual

/-! Matching all interior indices in the sole surviving phase, with a
relative peak in place of the absolute bound of 95 periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


open Descending (State)
variable {x : State}

set_option maxHeartbeats 1200000 in
theorem Contact.edge_of_free232 [Stable T] (ct : Contact g l x)
    (h : Records g A) (ix : Index (nextRoots T one) N p O) (il : Index (nextRoots T one) K v Y)
    (hc : Records l C) (per : Incoming.Repeated C t u 1)
    (lb : 195 ≤ n) (ss : StrictShift Y v K F.length W.length t u 1)
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (len : t+7 ≤ u) (late : t+2 ≤ j) (early : j+2 ≤ u)
    (narrow : ∀ i c, MatchSites N K (g.v x) Y i c → t+2 ≤ c → c+2 ≤ u →
      (j = c-1 ∨ j = c+1) → (O.s i).width < 102*p i)
    (miss : Missing N K (g.v x) Y j)
    (free : (g.fee x K Y j).card = 0) :
    ∃ i c, MatchSites N K (g.v x) Y i c ∧ x i = true ∧
      (∀ a b, (Missing N K (g.v x) Y (c-1) → a=false) →
        (Missing N K (g.v x) Y (c+1) → b=false) →
        (entry C c).F a false b ≤ 62*(v c:ℤ)) ∧
      ((c=t+1 ∧ j=t+2 ∧
        (∀ (_ : On N (i+1)), x (i+1) = true → (Y.s j).start < ((g.v x).s (i+1)).start)) ∨
       (c+1=u ∧ j+2=u ∧
        (∀ (_ : On N (i-1)), x (i-1) = true → ((g.v x).s (i-1)).start < (Y.s j).start))) := by
  obtain ⟨a,gap⟩ := (g.valid x).toOrdered.gap (M:=Y.s j)
    (fun i hi e => miss.2 i ⟨hi,miss.1,e⟩)
  have site : InCut N K (g.v x) Y a j := ⟨miss.1,gap⟩
  have hl := ((ss.range (j-1)) ⟨by omega,by omega⟩).1
  have hr := ((ss.range (j+1)) ⟨by omega,by omega⟩).1
  obtain ⟨low,high⟩ := ct.free_bounds il site hl hr free
  obtain ⟨b,d,yes,left,right,small⟩ := ct.free_turn il Stable.mix ix site (core _ (by omega) (by omega)) hl hr free
  obtain ⟨_,wl,pl⟩ := ss.move (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at wl pl
  obtain ⟨_,wr,pr⟩ := ss.move j (by omega) (by omega)
  have loss := (l.equal_patch miss.1 hl hr pl pr.symm b false d).1
  have orig : l.w (Cube.patch j false false false) j = (Y.s j).width := by
    rw [Cube.base_patch,Cube.w,l.start]
  rw [orig] at loss
  have above (i : ℕ) (mch : MatchSites N K (g.v x) Y i (j-1))
      (k : ℕ) (act : k ∈ active N x) (le : k ≤ a) : k ≤ i := by
    by_contra! lt
    have later := (g.valid x).lt _ _ mch.1 (mem_active.mp act).1 lt
    rw [mch.2.2] at later
    exact later.not_ge (low _ act le)
  have below (i : ℕ) (mch : MatchSites N K (g.v x) Y i (j+1))
      (k : ℕ) (act : k ∈ active N x) (gt : a < k) : i ≤ k := by
    by_contra! lt
    have later := (g.valid x).lt _ _ (mem_active.mp act).1 mch.1 lt
    rw [mch.2.2] at later
    exact later.not_ge (high _ act gt)
  have far (i c : ℕ) (mch : MatchSites N K (g.v x) Y i c) (bit : x i = true)
      (near : j = c-1 ∨ j = c+1) (lo : t+2 ≤ c) (hi : c+2 ≤ u) : False := by
    have forced := narrow _ _ mch lo hi near
    have bound := Nat.mul_le_mul_right (p i) lb
    by_cases loud : ∃ d, t < d ∧ d+1 < u ∧ ¬ Descending.silent C d true
    swap
    · push Not at loud
      have live' := hc.isOn.mpr miss.1
      have pos := miss.1.1
      have prev := Incoming.silent_reversed (hc.isOn.mpr hl)
        (by rw [Nat.sub_add_cancel pos];exact live')
      rw [Nat.sub_add_cancel pos] at prev
      have left0 := hc.force_valid.toGood.quiet live' (prev.mpr (loud _ (by omega) (by omega)))
        d false b false
      have right0 := hc.force_valid.toGood.quiet live' (loud j (by omega) (by omega))
        false false d false
      simp only [Descending.site,Bool.false_eq_true,↓reduceIte] at left0 right0
      have eq := left0.trans right0
      rw [hc.reading _ live',hc.reading _ live'] at eq
      have flat : (Y.s j).width < 51*v j := by
        rw [←orig,←Int.ofNat_inj.mp eq]
        exact small
      obtain ⟨span,period⟩ := mch.span_period (g.valid _).toOrdered l.pin_start ct.word
      have eqc : c = j-1 ∨ c = j+1 := by omega
      have sh : g.w x i < 51*p i := by
        unfold Cube.w
        rw [span,period]
        rcases eqc with rfl|rfl <;> omega
      have mem := Cube.mem_shortActive.mpr ⟨⟨mch.1,bit⟩,sh⟩
      have safe : g.w (Function.update x (i-1) false) i = g.w x i ∨
          g.w (Function.update x (i+1) false) i = g.w x i := by
        rcases eqc with rfl|rfl
        · apply Or.inr
          apply ct.left_protected il site mch.1 _ (above i mch)
          by_contra! gt
          have := gap.right i mch.1 gt
          rw [mch.2.2] at this
          exact this.not_ge ((il.le_start hl miss.1).mp (by omega))
        apply Or.inl
        apply ct.right_protected il site mch.1 _ (below i mch)
        by_contra! le
        have := gap.left i mch.1 le
        rw [mch.2.2] at this
        exact this.not_ge ((il.le_start miss.1 hr).mp (by omega))
      have tiny : g.w x i < 51*p i := by
        unfold Cube.w
        rw [span,period]
        rcases eqc with rfl|rfl <;> omega
      have := (g.endpoint_estimate mem safe).2.1
      omega
    have oldSmall : l.w (Cube.patch j b false d) j < 51*v j := by omega
    have pin := ct.central_pin h hc il per ss ix miss late early oldSmall loud mch bit near lo hi
    have sum : n*p i+2 ≤ (O.s i).width + g.w (Cube.patch i false true false) i + 20*p i :=
      ((g.pin_step mch.1).side.cost g.rules.selected).1
    have := Nat.mul_le_mul_right (p i) lb
    have := narrow _ _ mch lo hi near
    omega
  have bl (hb : b = true) : j = t+2 := by
    obtain ⟨i,mch,bit⟩ := left.mp hb
    by_contra! ne
    exact far _ _ mch bit (.inr (by omega)) (by omega) (by omega)
  have br (hd : d = true) : j+2 = u := by
    obtain ⟨i,mch,bit⟩ := right.mp hd
    by_contra! ne
    exact far _ _ mch bit (.inl (by omega)) (by omega) (by omega)

  rcases yes with on|on
  · have loc := bl on
    have off : d = false := Bool.eq_false_iff.mpr (fun h => by have := br h;omega)
    obtain ⟨i,h,bit⟩ := left.mp on
    simp only [on,off,Bool.false_eq_true,↓reduceIte] at loss small
    refine ⟨i,j-1,h,bit,?_,.inl ⟨by omega,loc,?_⟩⟩
    · intro z w _ az
      rw [az (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)])]
      cases z
      · rw [hc.reading _ (hc.isOn.mpr hl),Cube.base_patch,Cube.w,l.start]
        omega
      rw [←per.eq (j-1) (by omega) (by omega),Nat.sub_add_cancel (by omega : 1 ≤ j),
        hc.reading _ (hc.isOn.mpr miss.1)]
      omega
    intro hi act
    apply gap.right _ hi
    by_contra! le
    have := above _ h _ (mem_active.mpr ⟨hi,act⟩) le
    omega
  · have loc := br on
    have off : b = false := Bool.eq_false_iff.mpr (fun h => by have := bl h;omega)
    obtain ⟨i,h,bit⟩ := right.mp on
    simp only [on,off,Bool.false_eq_true,↓reduceIte] at loss small
    refine ⟨i,j+1,h,bit,?_,.inr ⟨by omega,loc,?_⟩⟩
    · intro z w az _
      rw [az (by simpa using miss)]
      cases w
      · rw [hc.reading _ (hc.isOn.mpr hr),Cube.base_patch,Cube.w,l.start]
        omega
      rw [per.eq j (by omega) (by omega),hc.reading _ (hc.isOn.mpr miss.1)]
      omega
    intro hi act
    apply gap.left _ hi
    by_contra! gt
    have := below _ h _ (mem_active.mpr ⟨hi,act⟩) gt
    omega

end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 195 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss


theorem edge_bounds232 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t < b) (gt : b < u) (safe : t+2 ≤ b ∧ b+2 ≤ u) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c) :
    (t+r+1 ≤ c → U.length < (O.s i).start + 42*p i) ∧
    (c+r+1 ≤ u → (O.s i).stop < U.length+M.length+42*p i) := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block eq hl tl
  have back := ss.mirror_block eq base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := (ss.mirror_inside eq base (j:=K+1-u) le_rfl (by omega)).2.1
  rw [FreeGroup.invRev_length] at before

  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := hl.isOn.mpr ((ss.range j ⟨lo,hi⟩).1)
  have miss := ct.no_all_high ix hl il absent lt gt safe (by omega) valid
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  constructor
  · intro late
    by_contra! room
    have peaks := h.cover_high ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2.1.le last room
    exact miss (fun _ lj uj => per.fill_high (fun w l h => (peaks w l h).1) late lj uj)
      (fun _ lj uj => per.fill_loud valid (fun w l h => (peaks w l h).2) late lj uj)
  intro early
  have high : V.length < O.w.length-(O.s i).stop+42*p i := by
    by_contra! room
    have peaks := h.cover_high_right ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
      mr' ss.last.1.reverse before.le last room
    have on (j) (lj : t ≤ j) (uj : j ≤ u) := (ss.range j ⟨lj,uj⟩).1
    have pMirror (j) (lj : t ≤ j) (uj : j ≤ u) :
        (entry C' (K+1-j)).p = (entry C j).p := by
      rw [hl'.period _ (hl'.isOn.mpr (on j lj uj).reverse),hl.period _ (valid j lj uj),
        base.period _ (on j lj uj)]
    apply miss
    · intro j lj uj
      have mark := on j lj.le uj.le
      have peak : Incoming.StrongPeak C' n (K+1-j) :=
        back.fill_high (fun w l h => (peaks w l h).1) (by omega) (by omega) (by omega)
      refine ⟨hl.reflect_mean hl' base mark peak.1,?_,?_⟩
      · intro low
        apply peak.2.1
        intro y x
        specialize low x y
        rw [pMirror j lj.le uj.le,hl'.reading _ (hl'.isOn.mpr mark.reverse)]
        rw [hl.reading _ (hl.isOn.mpr mark),l.reflect_width l' base mark] at low
        exact low
      intro x y small low
      apply peak.2.2 y x
      · rw [pMirror j lj.le uj.le,hl'.reading _ (hl'.isOn.mpr mark.reverse)]
        rw [hl.reading _ (hl.isOn.mpr mark),l.reflect_width l' base mark] at small
        exact small
      intro e f
      have q := low f e
      have mirror := hl.reflect_mirror hl' (fun _ h => l.reflected_at l' base h)
      rw [mirror.pay_words (hl.isOn.mpr mark),mirror.pay_words (hl.isOn.mpr mark)] at q
      rw [Incoming.pay_flip C' (K+1-j) true,Incoming.pay_flip C' (K+1-j) true]
      exact q
    · intro j lj uj
      apply (hl.reflect_loud hl' base (on j (by omega) (by omega)) (on _ (by omega) (by omega))).mp
      exact back.fill_loud (fun z l h => hl'.isOn.mpr ⟨by omega,by omega⟩)
        (fun w l h => (peaks w l h).2) (by omega) (by omega) (by omega)
  have bound := (g.pin_start.bar _ last.1).bound
  rw [word,List.length_append,List.length_append] at bound high
  omega

theorem sharper232 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t < b) (gt : b < u) (safe : t+2 ≤ b ∧ b+2 ≤ u) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (late : t+r+1 ≤ c) (early : c+r+1 ≤ u) :
    U.length < (O.s i).start + 42*p i ∧
    (O.s i).stop < U.length+M.length+42*p i ∧
    Meets U M (O.s i) ∧ (O.s i).width < 115*p i := by
  obtain ⟨low,high⟩ := h.edge_bounds232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss absent lt gt safe last
  specialize low late
  have up := high early
  have bar := g.pin_start.bar _ last.1
  rw [word] at bar
  have width := ix.width_lower last.1
  refine ⟨low,up,?_,?_⟩
  · unfold Meets Square.Span.stop
    unfold Square.Span.stop at up
    omega
  exact lt_of_not_ge fun wide => up.not_ge ((prep.seam.anchor bar wide).resolve_left low.not_ge)

end Records

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 195 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u 1)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss


theorem edge_meets233 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (mix : Mix T ∨ 211 ≤ n) (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t+2 ≤ b) (gt : b+2 ≤ u) (len : t+7 ≤ u)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (bit : Incoming.solve A n i = true) (small : ∀ a b, (Missing N K (g.v (Incoming.solve A n)) Y (c-1) → a=false) →
        (Missing N K (g.v (Incoming.solve A n)) Y (c+1) → b=false) →
        (entry C c).F a false b ≤ 62*(v c:ℤ))
    (miss : Missing N K (g.v (Incoming.solve A n)) Y j)
    (sides : (c=t+1 ∧ j=t+2 ∧
        (∀ (_ : On N (i+1)), Incoming.solve A n (i+1) = true → (Y.s j).start < ((g.v (Incoming.solve A n)).s (i+1)).start)) ∨
       (c+1=u ∧ j+2=u ∧
        (∀ (_ : On N (i-1)), Incoming.solve A n (i-1) = true → ((g.v (Incoming.solve A n)).s (i-1)).start < (Y.s j).start))) :
    Meets U M (O.s i) := by
  have hbw := h.edge_bounds232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss absent (by omega) (by omega) ⟨lt,gt⟩ last
  have pos := last.1.1
  have wid := ix.width_lower last.1
  have bound := (g.pin_start.bar _ last.1).bound
  rw [word,List.length_append,List.length_append] at bound
  have mid : t < c ∧ c < u := by rcases sides with ⟨e,_,_⟩|⟨e,_,_⟩ <;> omega
  have valid (z) (lo : t ≤ z) (hi : z ≤ u) := (ss.range z ⟨lo,hi⟩).1
  have hl' := valid (c-1) (by omega) (by omega)
  have hr' := valid (c+1) (by omega) (by omega)
  have pl := (ss.move (c-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at pl
  have pr := (ss.move c (by omega) (by omega)).2.2.symm
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  by_contra no
  have finish (a : On N (i-1) → Incoming.solve A n (i-1) = true →
      ((g.v (Incoming.solve A n)).s (i-1)).start ≤ (Y.s (c-1)).start)
      (d : On N (i+1) → Incoming.solve A n (i+1) = true →
      (Y.s (c+1)).start ≤ ((g.v (Incoming.solve A n)).s (i+1)).start)
      (e : j=c-1 ∨ j=c+1) : False := by
    obtain ⟨x,y,ax,ay,loss⟩ := ct.directed_cell il h hl last bit hl' hr' pl pr a d
      (by rcases e with rfl|rfl;exact .inl miss;exact .inr miss)
    specialize small x y ax ay
    rw [←last.period (g.valid _).toOrdered l.pin_start ct.word,←loss] at small
    have np := Nat.mul_le_mul_right (p i) lb
    apply no
    constructor
    · by_contra! bad
      have pin := g.pin_beforeMix mix (by omega) ix left (show U <+: O.w from ⟨M++V,by rw [word,List.append_assoc]⟩)
        (prep.left.trans pre) last.1 bad
      omega
    by_contra! bad
    have pin := h.pin_afterMix mix (by omega) ix tg (by omega) right (show V <:+ O.w from ⟨U++M,word.symm⟩)
      (prep.right.trans suf) last.1 (by rw [word,List.length_append,List.length_append];omega)
    omega

  unfold Meets Square.Span.stop at no
  rcases sides with ⟨a,d,far⟩|⟨a,d,far⟩
  · have up := hbw.2 (by omega)
    unfold Square.Span.stop at up
    apply finish _ (fun on yes => by rw [show c+1=j by omega];exact (far on yes).le) (.inr (by omega))
    intro on act
    have wide := h.long_before ix (by omega) left
      (show U <+: O.w from ⟨M++V,by rw [word,List.append_assoc]⟩)
      (prep.left.trans pre) on last.1 (by omega) (by omega) (x:=Incoming.solve A n) act
    obtain ⟨z,q⟩ := ct.hit_rich il on wide
    have le := (ct.order _ _ _ _ q last).mp (by omega)
    rw [q.2.2]
    rcases (show z ≤ c-1 by omega).eq_or_lt with e|e
    · rw [e]
    exact (il.strict q.2.1 hl' e).1.le
  · have lo := hbw.1 (by omega)
    unfold Square.Span.stop at bound
    apply finish (fun on yes => by rw [show c-1=j by omega];exact (far on yes).le) _ (.inl (by omega))
    intro on act
    have wide := Records.long_after (g:=g) ix (by omega) right
      (show V <:+ O.w from ⟨U++M,word.symm⟩)
      (prep.right.trans suf) on last.1 (by omega) (by
        rw [word,List.length_append,List.length_append]
        unfold Square.Span.stop
        omega) (x:=Incoming.solve A n) act
    obtain ⟨z,q⟩ := ct.hit_rich il on wide
    have le := (ct.order _ _ _ _ last q).mp (by omega)
    rw [q.2.2]
    rcases (show c+1 ≤ z by omega).eq_or_lt with e|e
    · rw [e]
    exact (il.strict hr' q.2.1 e).1.le

end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 195 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss

theorem single_phase232 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (mix : Mix T ∨ 211 ≤ n) (ha : NewFree T W) : r = 1 := by
  have hr := ss.pos
  by_contra! many
  have old := (l.valid zero).can
  rw [l.start] at old
  have size := ss.nine il ha old eq (by omega)
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := (ss.range j ⟨lo,hi⟩).1
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3*r+1) (u-(3*r+1)) := by
    intro i j q lo hi
    exact (h.central ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss
      q lo (by omega)).2.2.1
  obtain ⟨c,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid (t+3*r+1) (by omega) (by omega)) (valid (u-(3*r+1)) (by omega) (by omega)) near (by omega)
  have short : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+r+1) (u-(r+1)) := by
    intro i j q lo' hi'
    exact (h.sharper232 ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss miss (by omega) (by omega) ⟨by omega,by omega⟩ q lo' (by omega)).2.2.1
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cut := ct.no_twelve il ix word prep.seam
    (valid (t+r+1) (by omega) (by omega)) (valid (u-(r+1)) (by omega) (by omega)) short (fun z lt gt => core z (by omega) (by omega)) h (h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word) fitL fitR
  omega

end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 195 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u 1)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss


set_option maxHeartbeats 800000 in
theorem one_full233 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (mix : Mix T ∨ 211 ≤ n) (len : t+7 ≤ u) :
    ∀ b, t+2 ≤ b → b+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i b := by
  intro b lt gt
  by_contra! lost
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := (ss.range j ⟨lo,hi⟩).1
  have absent : Missing N K (g.v (Incoming.solve A n)) Y b := ⟨valid b (by omega) (by omega),lost⟩
  have mid {i c : ℕ} := h.sharper232 (i:=i) (c:=c) ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss absent (by omega) (by omega) ⟨lt,gt⟩
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cost := h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word
  let R' := MatchSites N K (g.v (Incoming.solve A n)) Y
  let fee := g.fee (Incoming.solve A n) K Y
  have get (j : ℕ) (late : t+2 ≤ j) (early : j+2 ≤ u)
      (miss : Missing N K (g.v (Incoming.solve A n)) Y j) (free : (fee j).card = 0)
      (narrow : ∀ i c, R' i c → t+2 ≤ c → c+2 ≤ u → (j = c-1 ∨ j = c+1) →
        (O.s i).width < 102*p i) :
      ∃ i c, R' i c ∧ Meets U M (O.s i) ∧ ((c=t+1 ∧ j=t+2) ∨ (c+1=u ∧ j+2=u)) := by
    obtain ⟨i,c,mch,bit,small,sides⟩ := ct.edge_of_free232 h ix il hl (ss.block eq hl tl) (by omega) ss core len late early
      narrow miss free
    refine ⟨i,c,mch,h.edge_meets233 ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss mix
      absent lt gt len mch bit small miss sides,?_⟩
    exact sides.imp (fun a => ⟨a.1,a.2.1⟩) (fun a => ⟨a.1,a.2.1⟩)
  apply ct.no_four_pay il ix word prep.seam cost fitL fitR len valid
    (fun _ _ m lc rc => (mid m (by omega) (by omega)).2.2.1)
  intro j late early miss free
  apply get _ late early miss free
  intro i c hit lo up _
  by_contra! wide
  -- Such a wide central mark straddles both ends of the seam. No second
  -- source can meet it. A central site two shifts away must have one.
  obtain ⟨lw,rw',_,_⟩ := mid hit lo up
  have center := g.pin_start.bar _ hit.1
  have room : (O.s i).start + 11*p i < U.length ∧
      U.length + M.length + 11*p i < (O.s i).stop := by
    obtain ⟨_,_,recog⟩ := prep.seam.recognize
    rw [word] at center
    have hp := center.pos
    by_contra bad
    have := (recog center (by unfold Square.Span.stop at *;omega)).2.2
    omega
  have alone (q : ℕ) (on : On N q) (meets : Meets U M (O.s q)) : i = q := by
    unfold Meets at meets
    rcases lt_trichotomy i q with lt|eq|gt
    · have := (center.contact (g.pin_start.bar _ on) (ix.strict hit.1 on lt).1).1
      unfold Square.Span.contact at this
      omega
    · exact eq
    have := ((g.pin_start.bar _ on).contact center (ix.strict on hit.1 gt).1).2
    unfold Square.Span.contact at this
    omega
  have unique (q k' : ℕ) (m : R' q k') (meets : Meets U M (O.s q)) : c = k' := by
    have := alone _ m.1 meets
    subst q
    exact MatchSites.right_unique hit m l.pin_start
  obtain ⟨d,dl,dh,far⟩ : ∃ d, t+2 ≤ d ∧ d+2 ≤ u ∧ (d+2 ≤ c ∨ c+2 ≤ d) := by
    by_cases e : c ≤ t+3
    · exact ⟨u-2,by omega,by omega,by omega⟩
    exact ⟨t+2,by omega,by omega,by omega⟩
  have missing : Missing N K (g.v (Incoming.solve A n)) Y d := by
    refine ⟨valid _ (by omega) (by omega),?_⟩
    intro q m
    have := unique _ _ m (mid m dl dh).2.2.1
    omega
  have none : (fee d).card = 0 := by
    classical
    by_contra ne
    obtain ⟨q,atQ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    have mem := (Finset.mem_filter.mp atQ).1
    obtain ⟨⟨on,bit⟩,small⟩ := Cube.mem_shortActive.mp (ct.unseen_short il mem)
    have meets : Meets U M (O.s q) :=
      cost.protected_high on bit (Cube.fee_protected atQ) (ct.unseen_not50 il mem)
    have := alone q on meets
    subst q
    exact (Cube.mem_unseen.mp mem).2 _ hit
  obtain ⟨q,e,m,meet,side⟩ := get d dl dh missing none (by
    intro q e m el eh near
    have := unique _ _ m (mid m el eh).2.2.1
    omega)
  have := unique q e m meet
  omega

end Records
end Burnside253.Paths.Track

