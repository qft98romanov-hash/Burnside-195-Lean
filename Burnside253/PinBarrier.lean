-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PinStrict
import Burnside253.ExtraSpread

/-! On the preceding side the fixed prefix has forced an actual
change. A heavy guard on the new bar would survive the inverse turn,
preventing the change in the old bar. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Bar Span)
open Cube (patch)
open Marked (reflect_lt)
variable {m n k N M i j a : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m} {x : State}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {H : Span}

namespace Cube

private theorem quiet31 (hi : On N i) (hj : On N j) (lt : j < i)
    (guard : Bar (nextRoots T hn) (g.v x).w a H) (wide : 31*a ≤ H.width)
    (low : ((g.v x).s j).start < H.start) (high : H.start < ((g.v x).s i).start) :
    g.w (Function.update x j true) i = g.w (Function.update x j false) i := by
  have step := g.pair hj x
  have sel := g.rules.selected
  have bar := ((g.valid x).bar _ hi)
  have next := ((g.valid x).bar _ hj)
  have left := (reflect_lt guard bar).mpr high
  have right := (reflect_lt next guard).mpr low
  cases bit : x j
  · rw [←bit,Function.update_eq_self] at step ⊢
    have smaller := (g.valid (Function.update x j true)).bar _ hi
    exact (Hidden.keep (step.side.mirror sel) sel (bar.mirror sel) (smaller.mirror sel)
      (Front.same (step.right _ hi lt)) (guard.mirror sel) left right (.inl wide)).symm
  rw [←bit,Function.update_eq_self] at step ⊢
  have other := (g.valid (Function.update x j false)).bar _ hi
  have copy := (GapShield.protected_front sel (step.side.mirror sel)
    (guard.mirror sel) (bar.mirror sel) left right wide).1
  have eq := (copy.inject (other.mirror sel) (Front.same (step.right _ hi lt)).symm).1
  have out := congrArg Span.width eq
  exact out

theorem StrictLeft.low (strict : g.StrictLeft i) (hi : On N i) (lb : 188 ≤ n)
    (bit : x i = true) (small : g.w x i < 51*p i)
    (guard : Bar (nextRoots T hn) (g.v x).w a H)
    (wide : 47*a ≤ H.width) (lt : H.start < ((g.v x).s i).start) :
    H.contact ((g.v x).s i) < 2*p i := by
  obtain ⟨hj,le,ne⟩ := strict
  have prec : i-1 < i := by have := hi.1; omega
  have left := (g.valid x).bar _ hj
  have center := (g.valid x).bar _ hi
  have earlier := (g.valid x).lt _ _ hj hi prec
  have cross := guard.smaller_contact center lt
  by_contra! deep
  have before : ((g.v x).s (i-1)).start < H.start := by
    rcases lt_trichotomy ((g.v x).s (i-1)).start H.start with h|h|h
    · exact h
    · have := (left.inject guard h).2;omega
    have := guard.order left h
    have := left.smaller_contact center earlier
    unfold Span.contact at *
    omega
  let y := Function.update x i false
  have step := g.pair hi x
  rw [←bit,Function.update_eq_self] at step
  have big : ((g.v x).s i).width + 31*p i ≤ n*p i+2 := by
    have := Nat.mul_le_mul_right (p i) lb
    unfold w at small
    omega
  obtain ⟨C,K,ret⟩ := center.turn g.rules.selected step.side.can big
  obtain ⟨rfl,rfl⟩ := Transport.undo_side step.side ret g.rules.selected
  obtain ⟨J,newbar,front,rear,_⟩ := Corner.passLeft (d:=21*a) ret g.rules.selected
    guard lt (.inl ⟨rfl,.inl (by omega)⟩)
  have loss := ret.loss_left g.rules.selected guard newbar front.same (by omega)
  have prior : ((g.v y).s (i-1)).start < J.start := by
    rw [←front.same, (step.left _ hj prec).same]
    exact before
  have eq := quiet31 hi hj prec newbar (by omega) prior rear
  apply ne
  rw [g.reduce hi,g.reduce hi (Function.update _ _ false)] at eq
  simp only [Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
    Function.update_of_ne (show i+1 ≠ i-1 by omega),Function.update_of_ne (show i+1 ≠ i by omega)] at eq
  have := g.additive hi false
  cases right : x (i+1) <;> rw [right] at eq <;> omega

/-- A label every registration contains. -/
def Mandatory {D : RankData m} (g : Cube T D hn N p O) (x : State) (i : ℕ) : Prop :=
  g.mark x i 47 ∧ Essential (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i)

def Protected {D : RankData m} (g : Cube T D hn N p O) (x : State) (i : ℕ) : Prop :=
  g.w (Function.update x (i-1) false) i = g.w x i ∨
    g.w (Function.update x (i+1) false) i = g.w x i

theorem mandatory_of_full {D : RankData m} {g : Cube T D hn N p O} (full : g.mark x i 50) :
    g.Mandatory x i := ⟨Marked.weaken (d:=3) full,.inl full⟩

theorem StrictLeft.light (strict : g.StrictLeft i) (hi : On N i)
    (bit : x i = true) (small : g.w x i < 51*p i)
    (big : 70*p i < g.w (patch i false true false) i) :
    g.w (Function.update x (i+1) false) i ≠ g.w x i := by
  intro eq
  rw [←eq,g.reduce hi (Function.update x _ _),Function.update_self,
    Function.update_of_ne (by omega : i ≠ i+1),Function.update_of_ne (by omega : i-1 ≠ i+1),bit] at small
  obtain ⟨hj,sm,_⟩ := strict
  have lt : i-1<i := by have := hi.1;omega
  cases l : x (i-1) <;> rw [l] at small
  · omega
  let z := patch i false true false
  have step := g.next (x:=z) hj (by simp [z,patch,lt.ne])
  have before := (g.valid z).bar _ hj
  have center := (g.valid z).bar _ hi
  have c := before.smaller_contact center ((g.valid z).lt _ _ hj hi lt)
  have big' : 70*p i < ((g.v z).s i).width := big
  have loss := step.side.loss_right g.rules.selected center ((g.valid _).bar _ hi)
    (Front.same (step.right _ hi lt)) (by omega)
  unfold z at loss c
  rw [updL hi] at loss
  unfold w at small big
  omega

private theorem copy_flat47 {D : RankData m} {g : Cube T D hn N p O} (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 47) : g.mark x i 47 := by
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
    have rev := Marked.mirror mark (by decide) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by decide)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Square.Span.width_reflect];have := old.1;omega) eq.le)

theorem StrictLeft.mandatory (strict : g.StrictLeft i) (mix : PairMix T) (hi : On N i)
    (lb : 188 ≤ n) (bit : x i = true)
    (side : g.Protected x i) (big : 70*p i < g.w (patch i false true false) i) :
    g.Mandatory x i := by
  by_cases small : g.w x i < 51*p i
  swap
  · exact mandatory_of_full (Marked.of_long ((g.valid x).bar _ hi) (le_of_not_gt small))
  have eq := side.resolve_right (strict.light hi bit small big)
  have pos := hi.1
  have mk : g.mark x i 47 := by
    apply copy_flat47 hi x _ (by omega) eq
    apply g.mark_slide (j:=i+1) hi _ (.inl rfl) false (by decide)
    apply Marked.of_long ((g.valid _).bar _ hi)
    change 68*p i ≤ g.w _ i
    rw [g.reduce hi,Function.update_of_ne (show i-1≠i+1 by omega),Function.update_self,
      Function.update_of_ne (show i≠i+1 by omega),Function.update_of_ne (show i≠i-1 by omega),
      bit,Function.update_self]
    omega
  refine ⟨mk,.inr ?_⟩
  intro a H bar rich
  refine ⟨strict.low hi lb bit small bar rich.width,?_⟩
  intro lt
  by_contra! deep
  have block : Cut49.BlocksRight (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) :=
    ⟨_,_,bar,lt,(rich_iff_mark.mp rich).weaken (d:=17),deep⟩
  have bound := g.blocked_bound (j:=i+1) mix hi (fun bad => by omega) (fun _ => block) (by omega) false
  rw [g.reduce hi,g.reduce hi x] at eq bound
  simp only [Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
    Function.update_of_ne (show i+1 ≠ i-1 by omega),Function.update_of_ne (show i ≠ i+1 by omega),
    Function.update_of_ne (show i-1 ≠ i+1 by omega),bit] at eq bound
  rw [g.reduce hi,bit] at small
  have add := g.additive hi true
  cases l : x (i-1) <;> cases r : x (i+1) <;> rw [l,r] at eq <;> rw [l,r] at bound small <;> omega

#print axioms StrictLeft.mandatory
end Cube
end Burnside253.Paths.Track
