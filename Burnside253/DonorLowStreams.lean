-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorLowInside
import Burnside253.ClearArmAuto

/-! Passage from the strict-mark bound at 233 to the stream bound
of 32 periods, without any hypothesis on the phase of the missed word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N j c w s a d B z : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U M V W X Z : Wd m}

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) (lb : 195 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (stream : Stream53 T one W)
    (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (mr : ¬ ReachesRight (g.v (Incoming.solve A n)).w V G)
include h ix tg lb left right pre suf word seam stream eq ml mr

theorem cut_limits_233 [Burnside253.Paths.Hub.Stable T] :
    CutLimits T one O (g.v (Incoming.solve A n)) (active N (Incoming.solve A n))
      U M F.length W.length := by
  have l : U <+: O.w := ⟨M++V,by rw [word,List.append_assoc]⟩
  have r : V <:+ O.w := ⟨_,word.symm⟩
  constructor
  · intro j a d B i cut hi after near
    obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
    have early := h.kept_left ix tg left pre l stream eq ml cut (by decide) tr cp
    have late := cp.right i hi after
    exact cut.six_left tr cp word seam (by omega) (by omega)
  · intro j a d B i cut hi before near
    obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
    have late := h.kept_right ix tg (by omega) right suf r stream eq mr cut (by decide) tr cp
    have early := cp.left i hi before
    exact cut.six_right tr cp word seam (by omega) (by omega)
  · intro j a d B i cut hi after near
    obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
    have early := h.kept_left ix tg left pre l stream eq ml cut (by decide) tr cp
    have late := cp.right i hi after
    omega
  · intro j a d B i cut hi before near
    obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
    have late := h.kept_right ix tg (by omega) right suf r stream eq mr cut (by decide) tr cp
    have early := cp.left i hi before
    rw [word,List.length_append,List.length_append] at late
    omega

/-- If there is no active site between the first and eighth translations,
the two arm estimates alone give the contradiction. No active source
needs to be known to meet the seam. -/
theorem no_eight_233 [Burnside253.Paths.Hub.Stable T]
    (split : SplitCenter (nextRoots T one) M)
    (cut : AtCut T one (g.v (Incoming.solve A n)) (active N (Incoming.solve A n))
      F.length W.length j a d B 7) : False := by
  have l : U <+: O.w := ⟨M++V,by rw [word,List.append_assoc]⟩
  have r : V <:+ O.w := ⟨_,word.symm⟩
  obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
  have early := h.kept_left ix tg left pre l stream eq ml cut (by decide) tr cp
  have late := h.kept_right ix tg (by omega) right suf r stream eq mr cut (by decide) tr cp
  exact cut.eight tr cp word seam split (by omega) (by omega)

end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z M : Wd m}

theorem Records.stream32_233 [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) (lb : 195 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (stream : Stream53 T one W)
    (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (mr : ¬ ReachesRight (g.v (Incoming.solve A n)).w V G) (hw : NewFree T W)
    (split : SplitCenter (nextRoots T one) M)
    (none : innerTurns N (g.v (Incoming.solve A n)) (Incoming.solve A n) F.length W.length = ∅) :
    Stream32 T one W := by
  intro b root P pw pb long mark
  have val := g.valid (Incoming.solve A n)
  obtain ⟨a,B,le,run,clean⟩ := EightRuns.of_stream hw val.can eq root pw pb (by omega) mark
  obtain ⟨j,cut⟩ := run.empty_cut val.toOrdered (by have := root.prim.length_pos; omega) clean none
  exact h.no_eight_233 ix tg lb left right pre suf word seam stream eq ml mr split cut

end Burnside253.Paths.Track


namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open Track
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z M : Wd m}

namespace Track.Records
variable (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) (lb : 195 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (stream : Stream53 T one W)
    (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (mr : ¬ ReachesRight (g.v (Incoming.solve A n)).w V G)
variable (absent : NoStrict T one (g.v (Incoming.solve A n)).w F W)
include h ix tg lb left right pre suf word seam stream eq ml mr absent

theorem inner_empty_233 [Splice6 T] [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n) (hw : Primitive W)
    (window : CheapInput T one X Z O.w := by exact .inl (by omega)) :
    innerTurns N (g.v (Incoming.solve A n)) (Incoming.solve A n) F.length W.length = ∅ := by
  have small := stream.inner eq
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix pre.isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix suf.isInfix
  rw [←nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have limit := h.cut_limits_233 ix tg lb left right pre suf word seam stream eq ml mr
  have count := h.short_count203 ix tg lb left right pre suf word seam window
  have allMissing : innerTurns N (g.v (Incoming.solve A n)) (Incoming.solve A n) F.length W.length ⊆ g.unmarkedActive (Incoming.solve A n) := by
    intro i hit
    obtain ⟨⟨on,lo,up⟩,bit⟩ := mem_innerTurns.mp hit
    refine Cube.mem_unmarkedActive.mpr ⟨⟨on,bit⟩,?_⟩
    intro marked
    obtain ⟨q,mq,_,same⟩ := marked.hit
    rw [same] at lo up
    change (Square.span q).stop < _ at up
    have e : (Square.span q).stop = q.stop := Nat.add_sub_of_le (Marks.mem_iff.mp mq).run.order
    rw [e] at up
    exact absent q mq lo up
  
  refine g.inner_empty hw eq ?_ small ?_ ix (by omega) (h.pin_contact ix tg mix (by omega) left right pre suf word) fitL fitR word seam limit
  · exact le_trans (Finset.card_le_card allMissing) count
  intro i hit mark
  exact (Cube.mem_unmarkedActive.mp (allMissing hit)).2 (rich_iff_mark.mpr mark)
  
theorem stream32_auto_233 [Splice6 T] [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n) (hw : NewFree T W)
    (split : SplitCenter (nextRoots T one) M)
    (window : CheapInput T one X Z O.w := by exact .inl (by omega)) : Stream32 T one W :=
  h.stream32_233 ix tg lb left right pre suf word seam stream eq ml mr hw split
    (h.inner_empty_233 ix tg lb left right pre suf word seam stream eq ml mr absent mix hw.1 window)

end Track.Records
end Burnside253.Paths


namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

section
variable {one : 1 ≤ n} {D L E R U M V F G X Z W : Wd m}

theorem Prepared.stream32_233 [Splice6 T] [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    (prep : Prepared T one L E R U M V D)
    (lb : 195 ≤ n) (left : X ∈ fixedWords T) (right : Z ∈ fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (eq : D = F++ten W++G) (hw : NewFree T W)
    (window : CheapInput T one X Z (U++M++V) := by exact .inl (by omega))
    (structured : SplitCenter (nextRoots T one) M) :
    Stream32 T one W := by
  have absent := prep.no_strict233 mix lb left right pre suf ml mr eq hw (.inr structured)
  have stream : Stream53 T one W := absent.stream prep.fixed hw eq
  have ml' : ¬ ReachesLeft D U F := fun ⟨P,h,q,e⟩ => ml ⟨P,h,q.trans prep.left,e⟩
  have mr' : ¬ ReachesRight D V G := fun ⟨P,h,q,e⟩ => mr ⟨P,h,q.trans prep.right,e⟩
  have comp := prep.output
  generalize word : U++M++V = B at comp
  generalize out : D = J at comp
  obtain @⟨N,p,O,_,A,g,ix,h,tg⟩ := comp
  rw [out] at eq ml' mr' absent
  intro a root
  exact h.stream32_auto_233 ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    word.symm prep.seam stream eq ml' mr' absent mix hw structured (by rwa [word.symm]) root

end

end Burnside253.Paths.Hub

