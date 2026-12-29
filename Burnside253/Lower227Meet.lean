-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lower227Relate
import Burnside253.HubComputed
import Burnside253.PhasePrice227
import Burnside253.Price72
import Burnside253.Drop49


/-! # A common representative for long paths with a common source

Take a refined cube at the source and solve it with arbitrary priorities.
Viewed from any vertex, all bits changed by this solution have width at
least 52. They are therefore present in the complete ordinary indexing
of that vertex, whenever this indexing admits an ordinary cube. The
common solution belongs to strip 44, so it too admits an ordinary cube.
This circumvents the missing 71-period reserve at strip 83 for n=227. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain State live entry site swap)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x z : State} {A : Chain}
    {g : Cube227 T D hn N p O}

section
variable {j : ℕ}
theorem Cube227.mark_slide (g : Cube227 T D hn N p O) (hi : On N i) (x : State)
    (near : i+1 = j ∨ j+1 = i) (v : Bool) {a : ℕ} (big : 47 ≤ a)
    (h : g.mark (Function.update x j v) i (a+20)) : g.mark x i a := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j v) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold mark at h ⊢
    rw [eq] at h
    exact Marked.weaken h
  have e := g.pair hj x
  have old := (g.valid (Function.update x j false)).toOrdered
  have now := (g.valid (Function.update x j true)).toOrdered
  have move :
      (g.mark (Function.update x j false) i (a+20) → g.mark (Function.update x j true) i a) ∧
      (g.mark (Function.update x j true) i (a+20) → g.mark (Function.update x j false) i a) := by
    rcases near with right|left
    · exact Marked.slide_front e.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hi hj (by omega)) (now.lt _ _ hi hj (by omega))
        (e.left _ hi (by omega)) big (by unfold cost;split <;> omega)
    · exact Marked.slide_back e.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hj hi (by omega)) (now.lt _ _ hj hi (by omega))
        (e.right _ hi (by omega)) big (by unfold cost;split <;> omega)
  have base : g.mark (Function.update x j (x j)) i a := by
    cases v <;> cases x j <;> first | exact move.1 h | exact move.2 h | exact Marked.weaken h
  rwa [Function.update_eq_self] at base

theorem Records227.untagged (h : Records227 g A) (hi : On N i) {x : State} (missing : ¬g.mark x i 47)
    (l r : Bool) : (entry A i).tag l (x i) r = false := by
  let y := Function.update x (i+1) r
  let z := Function.update y (i-1) l
  have hi' := hi.1
  have tag := h.tag_at hi z
  have left : z (i-1) = l := by simp [z]
  have right : z (i+1) = r := by simp [z,y,show i+1 ≠ i-1 by omega]
  have center : z i = x i := by simp [z,y,show i ≠ i-1 by omega]
  rw [left,right,center] at tag
  rw [Bool.eq_false_iff,Ne,tag]
  intro first
  have mid : g.mark y i 67 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) first
  exact missing (g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid)

end

section
variable {j H : ℕ}
namespace Cube227
variable (g : Cube227 T D hn N p O)

theorem blocked_bound (mix : PairMix T) (hi : On N i)
    (left : j < i → Cut49.BlocksLeft (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i))
    (right : i < j → Cut49.BlocksRight (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i))
    (ne : i ≠ j) (b : Bool) : g.w (Function.update x j b) i ≤ g.w x i := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j b) = g.v x := g.agree fun t ht =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    unfold w;rw [eq]
  let y := Function.update x j b
  have step : Step T D hn N p j (g.v x) (g.v y) ∨
      Step T D hn N p j (g.v y) (g.v x) ∨ y = x := by
    have e := g.pair hj x
    unfold y
    cases bit : x j <;> cases b
    · exact .inr (.inr (by rw [←bit, Function.update_eq_self]))
    · rw [←bit,Function.update_eq_self] at e; exact .inl e
    · rw [←bit,Function.update_eq_self] at e; exact .inr (.inl e)
    · exact .inr (.inr (by rw [←bit, Function.update_eq_self]))
  change g.w y _ ≤ _
  rcases step with e|e|eq
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact (right lt).maximal mix g.rules.selected (.inl e.side) ((g.valid x).bar _ hi)
        ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hi hj lt) ((g.valid y).lt _ _ hi hj lt)
        (.inl (e.left _ hi lt))
    exact (left gt).maximal mix g.rules.selected (.inl e.side) ((g.valid x).bar _ hi)
      ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hj hi gt) ((g.valid y).lt _ _ hj hi gt)
      (.inl (e.right _ hi gt))
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact (right lt).maximal mix g.rules.selected (.inr e.side) ((g.valid x).bar _ hi)
        ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hi hj lt) ((g.valid y).lt _ _ hi hj lt)
        (.inr (e.left _ hi lt))
    exact (left gt).maximal mix g.rules.selected (.inr e.side) ((g.valid x).bar _ hi)
      ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hj hi gt) ((g.valid y).lt _ _ hj hi gt)
      (.inr (e.right _ hi gt))
  rw [eq]


theorem change_one (hi : On N i) (ne : i ≠ j) (x : State) (b : Bool) :
    g.w (Function.update x j b) i ≤ g.w x i + 21*p i := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j b) = g.v x := g.agree fun t ht =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    unfold w; rw [eq];omega
  have e := g.pair hj x
  have bound : g.w (Function.update x j false) i ≤ g.w (Function.update x j true) i + 21*p i ∧
      g.w (Function.update x j true) i ≤ g.w (Function.update x j false) i + 21*p i := by
    unfold w
    rcases lt_or_gt_of_ne ne with before|after
    · have f := e.left i hi before
      have a := f.gain
      have l := f.loss
      unfold cost at a l
      split at a <;> split at l <;> omega
    · have f := e.right i hi after
      have a := Front.gain f
      have l := Front.loss f
      simp only [cost,Square.Span.width_reflect] at a l
      split at a <;> split at l <;> omega
  cases bit : x j <;> cases b <;> rw [← bit,Function.update_eq_self] at bound <;>
    try rw [← bit,Function.update_eq_self]
  all_goals omega

theorem blocked_row (mix : PairMix T) (hi : On N i)
    (small : g.w x i < 51*p i)
    (block : Cut49.BlocksLeft (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) ∨
             Cut49.BlocksRight (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i))
    (y : State) (same : y i = x i) : g.w y i < 72*p i := by
  have pos := hi.1
  rcases block with left|right
  · let z := Function.update x (i-1) (y (i-1))
    have bound : g.w z i ≤ g.w x i :=
      g.blocked_bound mix hi (fun _ => left) (fun bad => by omega) (by omega) _
    have rest := g.change_one hi (by omega : i ≠ i+1) z (y (i+1))
    have eq : g.w (Function.update z (i+1) (y (i+1))) i = g.w y i := by
      rw [g.reduce hi _,g.reduce hi y]
      simp only [z,Function.update_self,Function.update_of_ne (show i-1 ≠ i+1 by omega),
        Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i ≠ i-1 by omega),same]
    omega
  · let z := Function.update x (i+1) (y (i+1))
    have bound : g.w z i ≤ g.w x i :=
      g.blocked_bound mix hi (fun bad => by omega) (fun _ => right) (by omega) _
    have rest := g.change_one hi (by omega : i ≠ i-1) z (y (i-1))
    have eq : g.w (Function.update z (i-1) (y (i-1))) i = g.w y i := by
      rw [g.reduce hi _,g.reduce hi y]
      simp only [z,Function.update_self,Function.update_of_ne (show i+1 ≠ i-1 by omega),
        Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i ≠ i-1 by omega),same]
    omega

theorem dropped_row (mix : PairMix T) (hi : On N i)
    (f : Cube T D hn H q Y) (iy : Index (nextRoots T hn) H q Y) (word : (g.v x).w = Y.w)
    (avoid : ∀ j, On H j → (Y.s j).start ≠ ((g.v x).s i).start)
    (mark : Marked (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) 47)
    (y : State) (same : y i = x i) : g.w y i < 72*p i := by
  have ord := (f.valid zero).toOrdered
  rw [f.start] at ord
  obtain ⟨j,gap⟩ := ord.gap avoid
  rw [word] at mark
  obtain ⟨small,heavy⟩ := Cut49.omitted iy gap mark
  rw [← word] at heavy
  exact g.blocked_row mix hi small heavy y same

end Cube227
end

theorem Cube227.lift (g : Cube227 T D hn N p O) (f : Cube T D hn M q Y)
    (iy : Index (nextRoots T hn) M q Y) (word : (g.v x).w = Y.w)
    (support : ∀ i, On N i → x i ≠ z i → ∃ j, MatchSites M N Y (g.v x) j i) :
    ∃ b, (f.v b).w = (g.v z).w := by
  let a := renameBits x z
  have marked (i) (hi : On N i) (active : a i = true) :
      ∃ j, MatchSites M N Y (g.v x) j i := by
    have diff : x i ≠ z i := by
      intro he
      simp only [a,renameBits,he] at active
      cases e : z i <;> simp [swap,e] at active
    exact support i hi diff
  obtain ⟨b,ba⟩ := MatchBits.of_right (g.valid x).toOrdered marked
  have ab : MatchBits N M (g.v x) Y a b :=
    ⟨fun _ _ e => (ba.1 _ _ e.symm).symm,
      fun _ hi e => (ba.2.2 _ hi e).imp fun _ h => h.symm,
      fun _ hj e => (ba.2.1 _ hj e).imp fun _ h => h.symm⟩
  have e := (g.relate_zero f.corner word ab).1
  have ez : renameBits x a = z := by funext i; exact Descending.swap_swap _ _
  rw [ez] at e
  exact ⟨b,e.symm⟩

theorem Records227.lift_solve (mix : PairMix T) (h : Records227 g A) (f : Cube T D hn M q Y)
    (iy : Index (nextRoots T hn) M q Y) (word : (g.v x).w = Y.w)
    (valid : Incoming.Valid A n) (lb : 195 ≤ n) :
    ∃ b, (f.v b).w = (g.v (Incoming.solve A n)).w := by
  apply g.lift f iy word
  intro i hi diff
  have on := h.isOn.mpr hi
  by_contra! missing
  by_cases no : g.mark x i 47
  · have short (l r : Bool) : (entry A i).F l (x i) r ≤ 72*(entry A i).p := by
      rw [h.reading _ on,h.period _ on]
      have lt := g.dropped_row mix hi f iy word
        (fun j hj eq => missing j ⟨hj,hi,eq⟩) no (Cube.patch i l (x i) r)
        (by simp [Cube.patch])
      exact_mod_cast lt.le
    exact diff (valid.forced72 on (by omega) short).1.symm
  have lt : g.w x i < 48*p i := lt_of_not_ge (fun h => no (Marked.of_long ((g.valid x).bar _ hi) h))
  have short : Sweep.len A x i < 48*(entry A i).p := by
    rw [h.length_at on,h.period _ on]
    exact_mod_cast lt
  exact diff (valid.forced92 on (by omega) (l:=x (i-1)) (s:=x i) (b:=x (i+1)) short.le
    (fun a r => h.paid_low valid on (by omega) (h.untagged hi no a r))).1.symm

end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub.Computed
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open Track
open Descending (State Chain)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}
    {O : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A : Chain}
    {g : Cube227 T (withRoots T) hn N p O}

/-- The priority output at a vertex agrees with the priority output at
the arbitrary-tie solution of the surrounding refined cube. -/
theorem via_lift [st : Stable T] (lb : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (h : Records227 g A) (valid : Incoming.Valid A n)
    (c : Computed T U Z) (e : (g.v x).w = U)
    (d : Computed T V W) (v : (g.v (Incoming.solve A n)).w = V) : Z = W := by
  obtain ⟨f,iy,hf,tf⟩ := c
  obtain ⟨b,eb⟩ := h.lift_solve st.mix f iy e valid (by omega)
  obtain ⟨a,ia,ha,ta⟩ := d
  exact hf.independent208 st.mix ha lb iy ia (eb.trans v) listCode_injective ho hs hk tf ta

#print axioms via_lift
end Burnside253.Paths.Hub.Computed
