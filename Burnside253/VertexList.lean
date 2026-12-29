-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexPeriod
import Burnside253.Register49
import Burnside253.VertexCycle
import Burnside253.TrackInitial
import Burnside253.VertexBound

/-! A single interior band forces the *whole* indexed list between its
copies to repeat. The translated blockers preserve maximality in both
directions. Completeness of the list then excludes skipped indices. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c Geometry Windows
open Square (Span Label span)
open LocalGeometry
open Descending (State)
variable {m n k q z i j r N K : ℕ} {L a U : Wd m} {O : Config m}
    {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}

namespace Index
variable (ix : Index F N p O)
include ix

theorem le_start (hi : On N i) (hj : On N j) :
    i ≤ j ↔ (O.s i).start ≤ (O.s j).start := by
  constructor
  · intro h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (ix.strict hi hj lt).1.le
  · exact fun h => Nat.le_of_not_gt (fun lt => h.not_gt (ix.strict hj hi lt).1)

theorem le_stop (hi : On N i) (hj : On N j) (le : i ≤ j) :
    (O.s i).stop ≤ (O.s j).stop := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (ix.strict hi hj lt).2.le

omit ix in
private theorem copy_letter {s : ℕ}
    (e : O.w = L++(List.replicate q a).flatten++U)
    (l : L.length ≤ s) (b : s+a.length < L.length+q*a.length) :
    O.w[s]? = O.w[s+a.length]? := by
  have h := block_letter (z:=s-L.length) e (by omega)
  rw [show L.length+(s-L.length)=s by omega,
      show L.length+(s-L.length+a.length)=s+a.length by omega] at h
  exact h

omit ix in
theorem block_shift (e : O.w = L++(List.replicate q a).flatten++U) (pos : 0 < q) :
    LetterBlock O.w O.w L.length (L.length+a.length) (q*a.length-a.length) := by
  have len : L.length+q*a.length ≤ O.w.length := by
    rw [e,List.length_append,List.length_append,length_flatten_replicate]; omega
  have room := Nat.le_mul_of_pos_left a.length pos
  refine ⟨by omega,by omega,?_⟩
  intro i j l r same
  rw [show j=i+a.length by omega]
  exact copy_letter e l (by omega)

theorem slide {b c d g h : ℕ} (core : ix.Core) (bl : LetterBlock O.w O.w b c d)
    (hi : On N i) (left : b < (O.s i).start) (right : (O.s i).stop < b+d)
    (guard : 51*p i ≤ (O.s i).width ∨
      On N g ∧ On N h ∧ c < (O.s g).start ∧ (O.s h).stop < c+d ∧
      (O.s g).start+b < (O.s i).start+c ∧ (O.s i).start+c < (O.s h).start+b) :
    ∃ j, On N j ∧ (O.s i).start+c = (O.s j).start+b ∧
      (O.s i).width = (O.s j).width ∧ p j = p i := by
  let J : Span := ⟨(O.s i).start+c-b,(O.s i).width⟩
  have pos : (O.s i).start+c = J.start+b := by simp only [J];omega
  have found := ix.bounded_transfer ix core bl hi left right pos rfl (by
    rcases guard with big|⟨og,oh,l,r,x,y⟩
    · exact .inl big
    exact .inr ⟨⟨_,_,ix.rich og,l,by omega⟩,⟨_,_,ix.rich oh,by omega,r⟩⟩)
  obtain ⟨j,on,eq,w⟩ := found
  exact ⟨j,on,by rw [eq]; exact pos,by rw [eq],w⟩

end Index

/-- An order-preserving translation between two intervals of indices is
an index shift. The reverse implication prevents gaps in the image. -/
theorem shift_indices {f : ℕ → ℕ} {i b c d v : ℕ}
    (ib : i ≤ b) (cd : c ≤ d)
    (ord : ∀ x y, i ≤ x → x ≤ d → i ≤ y → y ≤ d → (x ≤ y ↔ f x ≤ f y))
    (first : f b = f i+v)
    (fwd : ∀ j, i ≤ j → j ≤ c → ∃ t, b ≤ t ∧ t ≤ d ∧ f t = f j+v)
    (back : ∀ t, b ≤ t → t ≤ d → ∃ j, i ≤ j ∧ j ≤ c ∧ f t = f j+v)
    {j : ℕ} (lo : i ≤ j) (hi : j ≤ c) :
    b ≤ j+(b-i) ∧ j+(b-i) ≤ d ∧ f (j+(b-i)) = f j+v := by
  induction j,lo using Nat.le_induction with
  | base =>
    have := fwd i le_rfl hi
    obtain ⟨t,bl,dl,_⟩ := this
    rw [Nat.add_sub_of_le ib]
    exact ⟨le_rfl,bl.trans dl,first⟩
  | succ j lo ih =>
    obtain ⟨pl,pr,prev⟩ := ih (by omega)
    obtain ⟨t,tl,tr,next⟩ := fwd (j+1) (by omega) hi
    have increase := ord (j+1) j (by omega) (by omega) lo (by omega)
    have order := ord t (j+(b-i)) (by omega) tr (by omega) pr
    have tpos : j+(b-i) < t := by omega
    have teq : t = j+1+(b-i) := by
      by_contra! bad
      obtain ⟨x,xl,xr,mid⟩ := back (j+(b-i)+1) (by omega) (by omega)
      have h₁ := ord (j+(b-i)+1) (j+(b-i)) (by omega) (by omega) (by omega) pr
      have h₂ := ord t (j+(b-i)+1) (by omega) tr (by omega) (by omega)
      have h₃ := ord x j xl (by omega) lo (by omega)
      have h₄ := ord (j+1) x (by omega) (by omega) xl (by omega)
      omega
    rw [← teq]
    exact ⟨tl,tr,next⟩

/-- Identify the index of an arbitrary copy using the shift between
consecutive periods. -/
private theorem count_steps {u : ℕ} {f : ℕ → ℕ} {i c d v r : ℕ} (ic : i ≤ c) (cd : c ≤ d)
    (ord : ∀ x y, i ≤ x → x ≤ d → i ≤ y → y ≤ d → (x ≤ y ↔ f x ≤ f y))
    (last : f c = f i+u*v)
    (step : ∀ j, i ≤ j → j ≤ c → j+r ≤ d ∧ f (j+r) = f j+v) :
    i+u*r = c := by
  have walk (t : ℕ) (ht : t ≤ u) : i+t*r ≤ c ∧ f (i+t*r) = f i + t*v := by
    induction t with
    | zero => simpa using ic
    | succ t ih =>
      obtain ⟨bound,eq⟩ := ih (by omega)
      obtain ⟨bound',eq'⟩ := step _ (Nat.le_add_right _ _) bound
      have le := Nat.mul_le_mul_right v ht
      rw [Nat.succ_mul] at le
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc (f i),eq',eq]
      exact ⟨(ord _ c (by omega) bound' ic cd).mpr (by omega),rfl⟩
  obtain ⟨le,eq⟩ := walk u le_rfl
  exact le_antisymm le ((ord c _ ic cd (by omega) (by omega)).mpr (le_of_eq (last.trans eq.symm)))

/-- List data before the Boolean state has been chosen. In addition to
the phase translations we retain equality of the full marked widths
and strict margins for both blocking letters. -/
structure LongList (N : ℕ) (O : Config m) (p : ℕ → ℕ) (i r : ℕ) (L a : Wd m)
    (q K u : ℕ) : Prop where
  first : 0 < i
  gap : 0 < r
  last : i+(u+1)*r ≤ N
  left : L.length < (O.s i).start
  near : (O.s i).start ≤ L.length+a.length
  right : (O.s (i+(u+1)*r)).stop < L.length+q*a.length
  long : K*p i ≤ (O.s i).width
  block : ∀ j, i ≤ j → j ≤ i+u*r → ∃ d, (O.s j).start = L.length+d ∧
    (O.s (j+r)).start = L.length+(d+a.length) ∧ d+a.length+p j ≤ q*a.length
  periods : ∀ j, i ≤ j → j ≤ i+u*r → p j = p (j+r)
  widths : ∀ j, i ≤ j → j ≤ i+u*r → (O.s j).width = (O.s (j+r)).width

/-- Ten shifts, for the witness construction. -/
abbrev ListRepeat (N : ℕ) (O : Config m) (p : ℕ → ℕ) (i r : ℕ) (L a : Wd m)
    (q K : ℕ) := LongList N O p i r L a q K 9

theorem ListRepeat.with_bits {x : State} (h : ListRepeat N O p i r L a q K)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (bits : ∀ j, i ≤ j → j ≤ i+9*r → x j = x (j+r)) : Repeat N O p x i r L a :=
  ⟨h.first,h.gap,h.last,⟨q,U,e,h.block⟩,h.periods,bits⟩

namespace Index
variable (ix : Index F N p O)
include ix

/-- A band supplies anchors at translates 0, 1, u and u+1. Order of
both endpoints keeps every intermediate mark and its translate strictly
inside the block. No bound on the outside contexts or the other marks
is needed. -/
theorem long_list {u : ℕ} (core : ix.Core) (hk : 51 ≤ K) (e : O.w = L++(List.replicate q a).flatten++U)
    (hq : u+4 ≤ q) (band : Pair.Band F O.w L.length a.length K q) :
    ∃ i r, LongList N O p i r L a q K u := by
  obtain ⟨s,t,w,phase,sl,sr,pos,big,short,hit⟩ := band
  have anchor (x : ℕ) (hx : x ≤ u+1) :
      ∃ j, On N j ∧ (O.s j).start = s+x*a.length ∧
        (O.s j).stop = s+x*a.length+t ∧ p j = w := by
    obtain ⟨u,hu,st,en,per,_⟩ := hit x (by omega)
    obtain ⟨j,on,st',en',per'⟩ := ix.locate51 hu (by
      rw [st,en,per]
      have := (Nat.mul_le_mul_right w hk).trans big
      omega)
    exact ⟨j,on,st'.trans st,en'.trans en,per'.trans per⟩
  obtain ⟨i,oi,si,ei,pi⟩ := anchor 0 (by omega)
  obtain ⟨b,ob,sb,eb,pb⟩ := anchor 1 (by omega)
  obtain ⟨c,oc,sc,ec,pc⟩ := anchor u (by omega)
  obtain ⟨d,od,sd,ed,pd⟩ := anchor (u+1) le_rfl
  simp only [Nat.zero_mul,one_mul,Nat.add_zero] at si ei sb eb
  rw [Nat.succ_mul] at sd ed
  have width : (O.s i).width = t := by unfold Span.stop at ei;omega
  have right : (O.s d).stop < L.length+q*a.length := by
    have h := Nat.mul_le_mul_right a.length hq
    rw [Nat.add_mul] at h
    have k := ix.width_lower oi
    rw [pi,width] at k
    omega
  have ib : i < b := Nat.lt_of_not_ge fun bad => by
    have := (ix.le_start ob oi).mp bad
    omega
  have ic := (ix.le_start oi oc).mpr (by omega)
  have cd := (ix.le_start oc od).mpr (by omega)
  let f := fun x => (O.s x).start
  have between (j : ℕ) (lo : i ≤ j) (hi : j ≤ d) : On N j :=
    ⟨lt_of_lt_of_le oi.1 lo,le_trans hi od.2⟩
  have ord : ∀ x y, i ≤ x → x ≤ d → i ≤ y → y ≤ d → (x ≤ y ↔ f x ≤ f y) :=
    fun _ _ xl xr yl yr => ix.le_start (between _ xl xr) (between _ yl yr)
  have bl := block_shift e (by omega)
  have cover := Nat.le_mul_of_pos_left a.length (by omega : 0 < q)
  have spanLong := (Nat.mul_le_mul_right w hk).trans big
  have move (j : ℕ) (lo : i ≤ j) (hi : j ≤ c) :
      ∃ y, On N y ∧ (O.s y).start = (O.s j).start+a.length ∧
        (O.s y).width = (O.s j).width ∧ p y = p j := by
    have oj := between j lo (hi.trans cd)
    have l := (ix.le_start oi oj).mp lo
    have r := ix.le_stop oj oc hi
    obtain ⟨y,oy,sy,wy,py⟩ := ix.slide (g:=b) (h:=d) core bl oj (by omega) (by omega) (by
      by_cases a₁ : i = j
      · subst j;left;omega
      by_cases a₂ : j = c
      · subst j;left;unfold Span.stop at ec;omega
      have lt := (ix.strict oi oj (by omega)).1
      have gt := (ix.strict oj oc (by omega)).1
      exact .inr ⟨ob,od,by omega,by omega,by omega,by omega⟩)
    exact ⟨y,oy,by omega,wy.symm,py⟩
  have fwd : ∀ j, i ≤ j → j ≤ c → ∃ y, b ≤ y ∧ y ≤ d ∧ f y = f j+a.length := by
    intro j lo hi
    have oj := between j lo (hi.trans cd)
    have l := (ix.le_start oi oj).mp lo
    have r := (ix.le_start oj oc).mp hi
    obtain ⟨y,oy,sy,_,_⟩ := move j lo hi
    exact ⟨y,(ix.le_start ob oy).mpr (by omega),(ix.le_start oy od).mpr (by omega),sy⟩
  have back : ∀ y, b ≤ y → y ≤ d → ∃ j, i ≤ j ∧ j ≤ c ∧ f y = f j+a.length := by
    intro y lo hi
    have oy := between y (ib.le.trans lo) hi
    have l := (ix.le_start ob oy).mp lo
    have r := (ix.le_start oy od).mp hi
    have stop := ix.le_stop oy od hi
    obtain ⟨j,oj,eq,_,_⟩ := ix.slide (g:=i) (h:=c) core bl.symm oy (by omega) (by omega) (by
      by_cases a₁ : b = y
      · subst y;left;unfold Span.stop at eb;omega
      by_cases a₂ : y = d
      · subst y;left;unfold Span.stop at ed;omega
      have lt := (ix.strict ob oy (by omega)).1
      have gt := (ix.strict oy od (by omega)).1
      exact .inr ⟨oi,oc,by omega,by omega,by omega,by omega⟩)
    have sj : (O.s j).start+a.length = (O.s y).start := by omega
    exact ⟨j,(ix.le_start oi oj).mpr (by omega),(ix.le_start oj oc).mpr (by omega),sj.symm⟩
  let r := b-i
  have step (j : ℕ) (lo : i ≤ j) (hi : j ≤ c) :
      j+r ≤ d ∧ f (j+r) = f j+a.length :=
    (shift_indices ib.le cd ord (v:=a.length) (by unfold f;omega) fwd back lo hi).2
  have penultimate : i+u*r = c := count_steps ic cd ord (v:=a.length) (by unfold f;omega) step
  have last : i+(u+1)*r ≤ d := by
    rw [Nat.succ_mul]
    have := (step c ic le_rfl).1
    omega
  have lastStop := ix.le_stop (between _ (Nat.le_add_right _ _) last) od last
  have data (j : ℕ) (lo : i ≤ j) (hi : j ≤ i+u*r) :
      (O.s (j+r)).width = (O.s j).width ∧ p (j+r) = p j := by
    rw [penultimate] at hi
    obtain ⟨y,oy,sy,wy,py⟩ := move j lo hi
    obtain ⟨hr,eq⟩ := step j lo hi
    have on := between (j+r) (by omega) hr
    have same : (O.s y).start = (O.s (j+r)).start := sy.trans eq.symm
    have : y = j+r := le_antisymm ((ix.le_start oy on).mpr same.le)
      ((ix.le_start on oy).mpr same.ge)
    subst y
    exact ⟨wy,py⟩
  refine ⟨i,r,oi.1,by unfold r;omega,last.trans od.2,by omega,by omega,by omega,
    by rw [pi,width];exact big,?_,fun j l h => (data j l h).2.symm,
    fun j l h => (data j l h).1.symm⟩
  intro j lo hi
  rw [penultimate] at hi
  have oj := between j lo (hi.trans cd)
  have l := (ix.le_start oi oj).mp lo
  have stop := ix.le_stop oj oc hi
  have length := ix.width_lower oj
  have sj : (O.s (j+r)).start = (O.s j).start+a.length := (step j lo hi).2
  unfold Span.stop at stop ec
  exact ⟨(O.s j).start-L.length,by omega,by omega,by omega⟩

/-- A framed block suffices without a bound on the outer word.
The root set may come from any tower extending the old ranks. -/
theorem long_frame (core : ix.Core) {u : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
    (e : O.w = L++(List.replicate q a).flatten++U)
    (eq : F.set = Rt T (k+1)) (hq : u+4 ≤ q) (hk : 52 ≤ K)
    (pa : Primitive a) (frame : Pair.Frame T k K a) :
    ∃ i r, LongList N O p i r L a q K u := by
  apply ix.long_list core (by omega) e hq
  rw [e]
  exact frame.band eq (by omega) hk pa

end Index

namespace LongList
variable {u : ℕ} (h : LongList N O p i r L a q K u)
include h

theorem valid (lo : i ≤ j) (hi : j ≤ i+(u+1)*r) : On N j :=
  ⟨lt_of_lt_of_le h.first lo,hi.trans h.last⟩

theorem inside (ix : Index F N p O) (lo : i ≤ j) (hi : j ≤ i+(u+1)*r) :
    L.length < (O.s j).start ∧ (O.s j).stop < L.length+q*a.length := by
  have oj := h.valid lo hi
  have live := h.valid (j:=i) le_rfl (by omega)
  have last := h.valid (j:=i+(u+1)*r) (by omega) le_rfl
  exact ⟨h.left.trans_le ((ix.le_start live oj).mp lo),
    (ix.le_stop oj last hi).trans_lt h.right⟩

theorem shift (lo : i ≤ j) (hi : j ≤ i+u*r) :
    (O.s (j+r)).start = (O.s j).start+a.length ∧
    (O.s (j+r)).stop = (O.s j).stop+a.length := by
  obtain ⟨d,s,t,_⟩ := h.block j lo hi
  have w := h.widths j lo hi
  unfold Span.stop
  omega

/-- Translate a whole window from the blocking letter just before j
through the blocking letter just after b. This includes the gaps
between marks, irrespective of how large these gaps are. -/
theorem window (ix : Index F N p O) (e : O.w = L++(List.replicate q a).flatten++U)
    {b : ℕ} (lo : i ≤ j) (mid : j ≤ b) (hi : b ≤ i+u*r) :
    (O.w.drop ((O.s j).start-1)).take ((O.s b).stop+1-((O.s j).start-1)) =
    (O.w.drop ((O.s (j+r)).start-1)).take ((O.s (b+r)).stop+1-((O.s (j+r)).start-1)) := by
  have top : (u+1)*r = u*r+r := Nat.succ_mul u r
  have l := (h.inside ix lo (by omega)).1
  have r' := (h.inside ix (j:=b+r) (by omega) (by omega)).2
  have sj := (h.shift lo (mid.trans hi)).1
  have sb := (h.shift (lo.trans mid) hi).2
  let d := (O.s j).start-1-L.length
  let w := (O.s b).stop+1-((O.s j).start-1)
  have eq := block_window (z:=d) (d:=w) e (by
    have le := (ix.le_start (h.valid lo (by omega)) (h.valid (lo.trans mid) (by omega))).mp mid
    unfold Span.stop at sb r'
    unfold d w Span.stop
    omega)
  rw [show L.length+d = (O.s j).start-1 by unfold d;omega,
    show L.length+(d+a.length) = (O.s (j+r)).start-1 by unfold d;omega] at eq
  rw [show (O.s (b+r)).stop+1-((O.s (j+r)).start-1) = w by unfold w;omega]
  exact eq
end LongList

#print axioms Index.long_frame
end Burnside253.Paths.Track
