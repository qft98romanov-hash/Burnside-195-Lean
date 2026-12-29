-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PinBarrier
import Burnside253.ExtraSpread
import Burnside253.NextBudgetShort
import Burnside253.NextWindowMarks

/-! A short active image with a free neighbour bit costs at least
n-94 periods in the original word. Such a source crosses the seam. -/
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
namespace Cube
variable {D : RankData m}

/-- A protected active image omitted by an admissible list forces contact. -/
def ShortCost (g : Cube T D one N p O) (U M : Wd m) : Prop :=
  ∀ i (x : State), On N i → x i = true → g.Protected x i → ¬g.Mandatory x i → Meets U M (O.s i)

private theorem copy_flat {g : Cube T D one N p O} (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j) (size : 47 ≤ t)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i t) : g.mark x i t := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by omega) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by omega)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Square.Span.width_reflect];have := old.1;omega) eq.le)

/-- A missing mark persists after resetting a flat neighbour.
After resetting the other, the isolated image cannot contain a
clean run of the requested number of copies. -/
theorem isolated_short {g : Cube T D one N p O} {x : State}
    (size : 47 ≤ t) (hi : On N i) (bit : x i = true)
    (eq : g.w (Function.update x (i-1) false) i = g.w x i ∨
      g.w (Function.update x (i+1) false) i = g.w x i)
    (miss : ¬g.mark x i t) :
    g.w (patch i false true false) i < (t+21)*p i := by
  by_contra! big
  apply miss
  have pos := hi.1
  rcases eq with e|e
  · apply copy_flat hi x _ (by omega) size e
    apply g.mark_slide (j:=i+1) hi _ (.inl rfl) false size
    apply Marked.of_long ((g.valid _).bar _ hi)
    change (t+21)*p i ≤ g.w _ i
    rw [g.reduce hi,Function.update_of_ne (show i-1≠i+1 by omega),Function.update_self,
      Function.update_of_ne (show i≠i+1 by omega),Function.update_of_ne (show i≠i-1 by omega),
      bit,Function.update_self]
    rw [Nat.add_mul] at big
    rw [Nat.add_mul];exact big
  apply copy_flat hi x _ (by omega) size e
  apply g.mark_slide (j:=i-1) hi _ (.inr (by omega)) false size
  apply Marked.of_long ((g.valid _).bar _ hi)
  change (t+21)*p i ≤ g.w _ i
  rw [g.reduce hi,Function.update_self,Function.update_of_ne (show i≠i-1 by omega),
    Function.update_of_ne (show i≠i+1 by omega),bit,
    Function.update_of_ne (show i+1≠i-1 by omega),Function.update_self]
  exact big


theorem ShortCost.protected_high {g : Cube T D one N p O} (cost : ShortCost g U M)
    {x : State} (hi : On N i) (bit : x i = true)
    (eq : g.Protected x i) (miss : ¬g.Mandatory x i) :
    Meets U M (O.s i) := cost i x hi bit eq miss

theorem pin_mandatory [Stable T] (g : Cube T (withRoots T) one N p O)
    (ix : Index (nextRoots T one) N p O)
    (mix : Mix T ∨ 211 ≤ n) (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (pre : U <+: O.w) (pre' : U <+: X) (hi : On N i) (bad : (O.s i).stop < U.length)
    {x : State} (bit : x i = true) (side : g.Protected x i) : g.Mandatory x i := by
  by_cases full : g.mark x i 50
  · exact mandatory_of_full full
  have small := isolated_short (by decide) hi bit side full
  have strict := g.pin_strict mix lb ix left pre pre' hi bad small.le
  exact strict.mandatory Stable.mix hi (by omega) bit side (g.pin_beforeMix mix lb ix left pre pre' hi bad)

theorem pin_mandatory_right [Stable T] (g : Cube T (withRoots T) one N p O)
    (ix : Index (nextRoots T one) N p O)
    (mix : Mix T ∨ 211 ≤ n) (lb : 195 ≤ n) (right : Z ∈ Decided.fixedWords T)
    (suf : V <:+ O.w) (suf' : V <:+ Z) (hi : On N i) (bad : O.w.length < V.length+(O.s i).start)
    {x : State} (bit : x i = true) (side : g.Protected x i) : g.Mandatory x i := by
  obtain ⟨q,H,B,f,base,iz,_,_⟩ := g.reversed_chart ix (by omega)
  let y := fun j => x (N+1-j)
  have bits (j : ℕ) (hj : On N j) : y (N+1-j) = x j := by
    unfold y
    rw [show N+1-(N+1-j)=j by have := hj.2;omega]
  have rev := g.reflect_from f base bits
  have width : f.w y (N+1-i) = g.w x i := rev.width hi
  have protected' : f.Protected y (N+1-i) := by
    rcases side with e|e
    · right
      rw [width,←e]
      apply Reflected.width (p:=p) (q:=q) _ hi
      apply g.reflect_from f base
      intro j hj
      simp only [Function.update_apply,bits _ hj]
      have := hi.1
      have := hi.2
      have := hj.2
      split_ifs <;> first | rfl | omega
    left
    rw [width,←e]
    apply Reflected.width (p:=p) (q:=q) _ hi
    apply g.reflect_from f base
    intro j hj
    simp only [Function.update_apply,bits _ hj]
    have := hi.2
    have := hj.2
    split_ifs <;> first | rfl | omega
  have early : (H.s (N+1-i)).stop < (invRev V).length := by
    have bound := (g.pin_start.bar _ hi).bound
    rw [base.stop hi bound,FreeGroup.invRev_length]
    unfold Square.Span.stop at bound
    omega
  obtain ⟨mk,ess⟩ := f.pin_mandatory iz mix lb (fixed_rev146 (by omega) right)
    (by rw [base.word];exact prefix_invRev_of_suffix suf) (prefix_invRev_of_suffix suf') hi.reverse
    early ((bits _ hi).trans bit) protected'
  unfold mark at mk
  rw [rev.word,rev.span _ hi,rev.period _ hi] at mk ess
  have old := (g.valid x).bar _ hi
  have back := ess.mirror (old.mirror g.rules.selected)
  rw [FreeGroup.invRev_length,FreeGroup.invRev_invRev,Square.Span.refl_twice old.bound] at back
  exact ⟨Marked.unmirror old (by decide) mk,back⟩

end Cube

theorem Contact.unseen_not50 {D : RankData m} {g : Cube T D one N p O} {l : Cube T D one K v Y}
    {x : State} (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (mem : i ∈ g.unseen x K Y) : ¬g.Mandatory x i := by
  rintro ⟨full,essential⟩
  obtain ⟨act,absent⟩ := Cube.mem_unseen.mp mem
  unfold Cube.mark at full
  rw [ct.word] at full essential
  obtain ⟨j,hj,e,_⟩ := il.essential (rich_iff_mark.mpr full) essential
  exact absent j ⟨act.1,hj,congrArg Square.Span.start e.symm⟩

theorem Records.pin_contact [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (mix : Mix T ∨ 211 ≤ n) (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (word : O.w = U++M++V) : Cube.ShortCost g U M := by
  intro i x hi bit side miss
  constructor
  · by_contra! bad
    exact miss (g.pin_mandatory ix mix lb left (show U <+: O.w from ⟨M++V,by rw [word,List.append_assoc]⟩)
      pre hi bad bit side)
  by_contra! bad
  exact miss (g.pin_mandatory_right ix mix lb right (show V <:+ O.w from ⟨U++M,word.symm⟩)
    suf hi (by rw [word,List.length_append,List.length_append];omega) bit side)
#print axioms Records.pin_contact
end Burnside253.Paths.Track
