-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OneBlock
import Burnside253.ExtraQuiet
import Burnside253.ExtraForce

/-! For a missing site, prescribe the incoming bit which leaves the old
source unchanged. A larger reading would need both boundaries turned.
The nearest boundary is therefore either behind the incoming mark, where
that mark protects the reading, or strictly between the two sites, where
it prevents any interaction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain next silent entry site)
open Square (Bar Span)
variable {m n k i j t N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {Y O : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x a b : State} {B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

theorem Cube.off_wide (f : Cube T D hn M q Y)
    (ht : On M t) (l : b (t-1) = false) (r : b (t+1) = false) :
    47*q t ≤ ((f.v b).s t).width := by
  have low := (f.valid b).low t ht
  simpa [debt,l,r] using low

namespace Cube
open GapShield
variable (v : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    {r s : ℕ} {I J : Span}
include v ix

private theorem one_low
    (bar : Bar (nextRoots T hn) (v.v x).w r I)
    (gap : Gap N (v.v x) j I) (count : adjacent N (active N x) j ≤ 1) :
    I.width ≤ 71*r := by
  by_contra! high
  apply v.absent ix.recognizes x (r:=r) gap
  apply Marked.of_long bar
  exact (Nat.mul_le_mul_right r (by omega : 50 + 20 * adjacent N (active N x) j + 1 ≤ 71)).trans high.le

theorem one_left
    (h : Bar (nextRoots T hn) (v.v x).w r I) (u : Bar (nextRoots T hn) (v.v x).w s J)
    (hi : Gap N (v.v x) j I) (hj : Gap N (v.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (v.v x).w s J 30) :
    I.width ≤ 71*r := by
  by_cases act : On N (j+1) ∧ j+1 ∈ active N x
  · have edge := v.pair act.1 x
    have bit := (mem_active.mp act.2).2
    rw [← bit,Function.update_eq_self] at edge
    obtain ⟨old,early⟩ := protected_marked v.rules.selected edge.side u h lt
      (hj.right _ act.1 (Nat.lt_succ_self j)) big
    have gap := old_gap_left (v.valid _).toOrdered edge act.1 hi (Nat.lt_succ_self j) rfl early
    have bound := v.one_low ix old gap (by simp [adjacent,sideCount,active_minus];split <;> omega)
    exact bound
  exact v.one_low ix h hi (by unfold adjacent sideCount;split_ifs <;> omega)

theorem one_right
    (h : Bar (nextRoots T hn) (v.v x).w r I) (u : Bar (nextRoots T hn) (v.v x).w s J)
    (hi : Gap N (v.v x) j I) (hj : Gap N (v.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (v.v x).w r I 30) :
    J.width ≤ 71*s := by
  by_cases act : On N j ∧ j ∈ active N x
  · have edge := v.pair act.1 x
    have bit := (mem_active.mp act.2).2
    rw [← bit,Function.update_eq_self] at edge
    have left := (reflect_lt h u).mpr lt
    have right := (reflect_lt ((v.valid x).bar j act.1) h).mpr (hi.left _ act.1 le_rfl)
    obtain ⟨prev,later⟩ := protected_marked v.rules.selected (edge.side.mirror v.rules.selected)
      (h.mirror v.rules.selected) (u.mirror v.rules.selected) left right (big.mirror (by decide) (h.mirror v.rules.selected))
    let W := (v.v (Function.update x j false)).w
    let L := J.reflect (v.v x).w.length
    let K := L.reflect W.length
    have old : Bar (nextRoots T hn) W s K := by
      have rev := prev.mirror v.rules.selected
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect W.length = L := by
      have bound := prev.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have gap := old_gap_right (v.valid _).toOrdered (v.valid _).toOrdered edge act.1 hj
      le_rfl old u (congrArg Span.start rev) (by rw [rev]; exact later)
    have bound := v.one_low ix old gap (by simp [adjacent,sideCount,active_minus];split <;> omega)
    exact bound
  exact v.one_low ix u hj (by unfold adjacent sideCount;split_ifs <;> omega)
end Cube

namespace Contact
variable (c : Contact g f x)
include c

theorem room_at (bits : MatchBits N M (g.v x) Y a b) (ht : On M t)
    (off : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t) (on : b t = true) :
    f.w b t + 31*q t ≤ n*q t + 2 := by
  obtain ⟨u,site⟩ := bits.2.2 t ht on
  obtain ⟨word,matchs⟩ := c.after_iff bits
  obtain ⟨eq,per⟩ := ((matchs u t).mp site).span_period
    (g.valid _).toOrdered (f.valid _).toOrdered word
  have fresh : u ∉ active N (renameBits x a) := by
    simp [renameBits,Descending.swap,bits.1 u t site,off u site,on]
  have bound := (g.valid _).reserve.turn_room (g.valid _).toOrdered site.1 fresh
  rw [eq,per] at bound
  unfold Cube.w
  omega

theorem no_hidden (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B) (bits : MatchBits N M (g.v x) Y a b)
    (ht : On M t) (hj : On M (t+1))
    (long : f.mark b t 30) (long' : f.mark b (t+1) 30)
    (large : b t = true → f.w b t + 31*q t ≤ n*q t + 2)
    (large' : b (t+1) = true → f.w b (t+1) + 31*q (t+1) ≤ n*q (t+1) + 2)
    (off : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t)
    (off' : ∀ i, MatchSites N M (g.v x) Y i (t+1) → x i = b (t+1))
    (hi : On N i)
    (l : ((f.v b).s t).start < ((g.v (renameBits x a)).s i).start)
    (r : ((g.v (renameBits x a)).s i).start < ((f.v b).s (t+1)).start) :
    silent B t true ∧ silent B (t+1) false := by
  apply hf.quiet_hidden mix ht hj large large'
  obtain ⟨w,eq⟩ := c.after_iff bits
  have left := (f.valid b).bar _ ht
  have right := (f.valid b).bar _ hj
  unfold Cube.mark at long long'
  rw [←w] at left right long long' ⊢
  apply g.wide_hidden (g.index_mark ix) left right long long' _ _ ⟨_,hi,l,r⟩
  · intro u hu e
    have h := (eq u t).mpr ⟨hu,ht,e⟩
    rw [renameBits,bits.1 _ _ h,off _ h]
    cases b t <;> rfl
  · intro u hu e
    have h := (eq u (t+1)).mpr ⟨hu,hj,e⟩
    rw [renameBits,bits.1 _ _ h,off' _ h]
    cases b (t+1) <;> rfl

private theorem read_bound (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : Missing N M (g.v x) Y j) (bits : MatchBits N M (g.v x) Y a b)
    (ht : On M t) (long : f.mark b t 30) (near : (t+1 = j ∧ ¬silent B j false) ∨ (j+1 = t ∧ ¬silent B j true))
    (large : b t = true → f.w b t + 31*q t ≤ n*q t + 2)
    (off : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t) :
    f.w b j ≤ 71*q j := by
  by_contra! big
  obtain ⟨u,gap,cap⟩ := c.unmatched_gap ix hj.1 hj.2 bits
  have both : ¬ adjacent N (active N (renameBits x a)) u ≤ 1 := by
    intro small
    have bar := (f.valid b).bar _ hj.1
    rw [←(c.after_iff bits).1] at bar
    exact big.not_ge (g.one_low ix bar gap small)
  have activeL : On N u ∧ u ∈ active N (renameBits x a) := by
    unfold adjacent sideCount at both
    split_ifs at both <;> first | assumption | omega
  have activeR : On N (u+1) ∧ u+1 ∈ active N (renameBits x a) := by
    unfold adjacent sideCount at both
    split_ifs at both <;> first | assumption | omega
  have bj := (f.valid b).bar j hj.1
  have bt := (f.valid b).bar t ht
  rw [←(c.after_iff bits).1] at bj bt
  have bj0 : b j = false := by
    by_contra! no
    obtain ⟨i,h⟩ := bits.2.2 j hj.1 (Bool.eq_true_of_not_eq_false no)
    exact hj.2 _ h
  have lt : f.mark b j 30 := Marked.of_long ((f.valid b).bar j hj.1) (by unfold Cube.w at big;omega)
  have longG := long
  unfold Cube.mark at longG
  rw [←(c.after_iff bits).1] at longG
  have no_eq (v) (hv : On N v ∧ v ∈ active N (renameBits x a)) :
      ((g.v (renameBits x a)).s v).start ≠ ((f.v b).s t).start := by
    intro e
    have h := ((c.after_iff bits).2 v t).mpr ⟨hv.1,ht,e⟩
    have on := (mem_active.mp hv.2).2
    rw [renameBits,bits.1 _ _ h,off _ h] at on
    cases e' : b t <;> rw [e'] at on <;> contradiction
  have before := gap.left u activeL.1 le_rfl
  have after := gap.right (u+1) activeR.1 (by omega)
  rcases near with ⟨rfl,inc⟩ | ⟨rfl,inc⟩
  · have tj := (f.valid b).lt _ _ ht hj.1 (by omega)
    rcases lt_or_gt_of_ne (no_eq u activeL) with left|right
    · have gapt : Gap N (g.v (renameBits x a)) u ((f.v b).s t) := by
        refine ⟨gap.le,?_,fun i hi gt => tj.trans (gap.right i hi gt)⟩
        intro i hi le
        rcases le.eq_or_lt with rfl|a
        · exact left
        exact ((g.valid _).lt _ _ hi activeL.1 a).trans left
      exact big.not_ge (g.one_right ix bt bj gapt gap tj longG)
    exact inc (c.no_hidden mix ix hf bits ht hj.1 long lt large (by simp [bj0]) off
      (fun i h => (hj.2 i h).elim) activeL.1 right before).2
  · have jt := (f.valid b).lt _ _ hj.1 ht (by omega)
    rcases lt_or_gt_of_ne (no_eq (u+1) activeR) with left|right
    · exact inc (c.no_hidden mix ix hf bits hj.1 ht lt long (by simp [bj0]) large
        (fun i h => (hj.2 i h).elim) off activeR.1 after left).1
    have gapt : Gap N (g.v (renameBits x a)) u ((f.v b).s (j+1)) := by
      refine ⟨gap.le,fun i hi le => (gap.left i hi le).trans jt,?_⟩
      intro i hi gt
      rcases (show u+1 ≤ i by omega).eq_or_lt with e|a
      · rw [←e]
        exact right
      exact right.trans ((g.valid _).lt _ _ activeR.1 hi a)
    exact big.not_ge (g.one_left ix bj bt gap gapt jt longG)

theorem short_row (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : Missing N M (g.v x) Y j) {d : Bool} (inc : ¬silent B j (!d)) :
    (∃ l, (site B j d).F l false false ≤ 69*(entry B j).p) ∨
      ∀ l, (site B j d).F l false false ≤ 71*(entry B j).p := by
  let t := next j (!d)
  have ht : On M t := hf.isOn.mp (of_not_not fun h => inc (.inl h))
  have choice : ∃ l : Bool, (∀ i, MatchSites N M (g.v x) Y i t → x i = l) ∧
      (Missing N M (g.v x) Y t → l = false) := by
    by_cases hit : ∃ i, MatchSites N M (g.v x) Y i t
    · obtain ⟨i,h⟩ := hit
      refine ⟨x i,?_,fun no => (no.2 i h).elim⟩
      intro u hu
      rw [hu.left_unique h (g.valid x).toOrdered]
    · exact ⟨false,fun i h => (hit ⟨i,h⟩).elim,fun _ => rfl⟩
  obtain ⟨l,fix,off⟩ := choice
  let r := false
  let b := rowBits j d l r
  have support (i) (hi : On M i) (on : b i = true) :
      ∃ u, MatchSites N M (g.v x) Y u i := by
    by_contra! miss
    have h : Missing N M (g.v x) Y i := ⟨hi,miss⟩
    unfold b rowBits at on
    split at on
    · next eq => rw [off (by change Missing N M (g.v x) Y (next j (!d));exact eq ▸ h)] at on; contradiction
    split at on
    · exact Bool.noConfusion on
    contradiction
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start support
  have pos := hj.1.1
  have prev := ht.1
  have near : (t+1 = j ∧ ¬silent B j false) ∨ (j+1 = t ∧ ¬silent B j true) := by
    cases d
    · exact .inr ⟨rfl,inc⟩
    · exact .inl ⟨Nat.sub_add_cancel pos,inc⟩
  have atT : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t := by
    simpa [b,rowBits,t] using fix
  have large := c.room_at ab ht atT
  have outer (v) (adj : v+1=t ∨ t+1=v) : b v = false := by
    unfold b rowBits
    have different : v ≠ next j (!d) := by change v ≠ t; omega
    have different' : v ≠ next j d := by
      have dist : next j d + 2 = t ∨ t + 2 = next j d := by
        unfold t
        cases d <;> simp [next] <;> omega
      omega
    rw [ite_eq_right different,ite_eq_right different']
  have wide := f.off_wide (b:=b) ht
    (outer (t-1) (.inl (Nat.sub_add_cancel prev))) (outer (t+1) (.inr rfl))
  have long : f.mark b t 30 := Marked.of_long ((f.valid b).bar _ ht) (by omega)

  have cap := c.read_bound mix ix hf hj ab ht long near large atT
  by_cases big : 69*q j < f.w b j
  swap
  · left
    refine ⟨l,?_⟩
    rw [hf.read_row hj.1,hf.period j (hf.isOn.mpr hj.1)]
    exact_mod_cast le_of_not_gt big
  right
  have mark : f.mark b j 67 := Marked.of_long ((f.valid b).bar j hj.1)
    (by unfold Cube.w at big;omega)
  have short : f.mark b j 30 := Marked.weaken (d:=37) mark
  obtain ⟨u,gap,_⟩ := c.unmatched_gap ix hj.1 hj.2 ab
  have bt := (f.valid b).bar _ ht
  unfold Cube.mark at mark
  rw [←(c.after_iff ab).1] at bt mark
  have bj0 : b j = false := by
    by_contra! no
    obtain ⟨i,h⟩ := ab.2.2 j hj.1 (Bool.eq_true_of_not_eq_false no)
    exact hj.2 _ h
  have no_eq (v) (hv : On N v ∧ v ∈ active N (renameBits x a)) :
      ((g.v (renameBits x a)).s v).start ≠ ((f.v b).s t).start := by
    intro e
    have h := ((c.after_iff ab).2 v t).mpr ⟨hv.1,ht,e⟩
    have on := (mem_active.mp hv.2).2
    rw [renameBits,ab.1 _ _ h,atT _ h] at on
    cases e' : b t <;> rw [e'] at on <;> contradiction
  have left : t < j → Cut49.BlocksLeft (nextRoots T hn) (f.v b).w (q j) ((f.v b).s j) := by
    intro lt
    rw [←(c.after_iff ab).1]
    apply Cut49.left_block g ix mix _ gap mark
    intro i hit before
    have act : On N i ∧ i ∈ active N (renameBits x a) := ⟨(mem_active.mp hit).1,hit⟩
    rcases lt_or_gt_of_ne (no_eq i act) with low|high
    · exact ⟨_,_,bt,low,(f.valid b).lt _ _ ht hj.1 lt,wide⟩
    obtain ⟨eq,use⟩ := near.resolve_right (by intro h;omega)
    have hj' : On M (t+1) := by rw [eq];exact hj.1
    have mark' : f.mark b (t+1) 30 := by rwa [eq]
    have off' : ∀ i, MatchSites N M (g.v x) Y i (t+1) → x i = b (t+1) := by
      rw [eq];exact fun i h => (hj.2 i h).elim
    have tail : ((g.v (renameBits x a)).s i).start < ((f.v b).s (t+1)).start := by
      rw [eq];exact gap.left _ act.1 before
    rw [←eq] at use
    exact (use (c.no_hidden mix ix hf ab ht hj' long mark' large (by simp [eq,bj0]) atT
      off' act.1 high tail).2).elim
  have right : j < t → Cut49.BlocksRight (nextRoots T hn) (f.v b).w (q j) ((f.v b).s j) := by
    intro lt
    rw [←(c.after_iff ab).1]
    apply Cut49.right_block g ix mix _ gap mark
    intro i hit after
    have act : On N i ∧ i ∈ active N (renameBits x a) := ⟨(mem_active.mp hit).1,hit⟩
    rcases lt_or_gt_of_ne (no_eq i act) with low|high
    · obtain ⟨eq,use⟩ := near.resolve_left (by intro h;omega)
      rw [←eq] at ht long large atT low
      exact (use (c.no_hidden mix ix hf ab hj.1 ht short long (by simp [bj0]) large
        (fun i h => (hj.2 i h).elim) atT act.1 (gap.right _ act.1 after) low).1).elim
    exact ⟨_,_,bt,(f.valid b).lt _ _ hj.1 ht lt,high,wide⟩
  intro e
  rw [hf.read_row hj.1,hf.period j (hf.isOn.mpr hj.1)]
  have bound := f.blocked_bound mix hj.1 left right (by omega) e
  have update : Function.update b t e = rowBits j d e false := by
    funext u
    by_cases h : u=t
    · rw [h,Function.update_self]
      simp [rowBits,t]
    rw [Function.update_of_ne h]
    simp [b,rowBits,show u ≠ next j (!d) from h,r]
  rw [update] at bound
  exact_mod_cast bound.trans cap
#print axioms short_row
end Contact
end Burnside253.Paths.Track
