-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawReturnPrefix
import Burnside253.SideSingle

/-! Compare a returned site on two cubes. The preserved right
blocker is needed on only one side. A retained simultaneous cut of
eleven periods identifies the other side at the same coordinates. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k N N' i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D D' : RankData m}
    {hn : 1 ≤ n} {p p' : ℕ → ℕ} {O O' : Config m} {x y : State}
    {L U R a S X G Y Z I P Q A B C V H b M : Wd m}
    (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')
local notation "cv" => T.toTower.cls k

theorem return_link (hi : On N i) (hi' : On N' i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (bit : x i = y i)
    (clean : ∀ j, On N j → j < i → x j = false)
    (clean' : ∀ j, On N' j → j < i → y j = false)
    (first : P <+: (g.v x).w) (second : P <+: (f.v y).w)
    (keep : ((g.v x).s i).stop < P.length) :
    (g.v x).s i = (f.v y).s i ∧ g.coord x i = f.coord y i := by
  have link := g.link f hi hi' phase bit (z:=1) (by rw [one_mul,pr])
  rw [g.corr_initial hi clean,f.corr_initial hi' clean',mul_one,inv_one,mul_one] at link
  have per : p i = p' i := by rw [←g.phase_length hi,←f.phase_length hi',phase]
  obtain ⟨d,lo,stop,lo',stop',_⟩ := link.prefix (g.valid x).can (f.valid y).can
    ((g.valid x).bar _ hi) (by rw [per];exact (f.valid y).bar _ hi')
  have size := second.length_le
  obtain ⟨A,eq⟩ := first
  obtain ⟨B,eq'⟩ := second
  have same : SamePrefix (g.v x).w (f.v y).w P.length := by
    intro j hj
    rw [←eq,←eq',List.getElem?_append_left hj,List.getElem?_append_left hj]
  have bar : Bar (nextRoots T hn) (f.v y).w (p i) ((g.v x).s i) := by
    exact transport_bar ((g.valid x).bar _ hi) same keep size
  have bar' := (f.valid y).bar _ hi'
  rw [←per] at bar'
  have span := Bridge.common bar bar' lo (by omega) lo' (by omega)
  have preEq : (g.v x).pre i = (f.v y).pre i := by
    have bound : ((g.v x).s i).start ≤ P.length := by unfold Span.stop at keep;omega
    rw [Config.pre,Config.pre,←span,←eq,←eq',List.take_append_of_le_length bound,
      List.take_append_of_le_length bound]
  have val := congrArg cv preEq
  rw [g.pre_walk hi,f.pre_walk hi',g.corr_initial hi clean,f.corr_initial hi' clean',
    ←phase,←pr] at val
  exact ⟨span,Priority.walk_injective T (g.phase_root hi) (mul_left_cancel val)⟩

/-- Identification of the right singleton with the turn at the
actual maximal reading, without assuming that the phase was chosen
in advance by the list. -/
theorem return_next (hi : On N (i+1))
    (h : Ready T D L U R a S) (corr : Corresponds T D L R S X G Y)
    (init : O.w=L++U++R) (hit : (O.s (i+1)).start=L.length) :
    (g.v (patch i false false true)).w = X++G++Y := by
  obtain ⟨_,_,_,_,_,per,ch,_⟩ := h.left_change g.rules.selected corr
  have other : Bar (nextRoots T hn) O.w a.length ⟨L.length,U.length⟩ := by
    rw [init]
    exact ⟨⟨h.large,Closed.of_maxOcc (nextRoots_ctx T D hn g.rules.selected) h.maximal⟩,_,ch.oldCurrent,per,ch.old⟩
  have q := ((g.pin_start.bar _ hi).inject other hit).2
  obtain ⟨pre,phase⟩ := Config.at_ready h init hit q
  have patchEq : patch i false false true = patch (i+1) false true false := by
    funext j
    by_cases e : j = i+1
    · simp [patch,e,show i+1≠i-1 by omega]
    simp [patch,e]
  rw [patchEq]
  have can : X++G++Y ∈ T.Can k := by rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  apply Bridge.can_eq (g.valid _).can can
  rw [g.single_jump hi,pre,phase,init,←corr.result,Diamond.leftClass T L U R S,
    h.eq,T.toTower.cls_pow]
  rfl

/-- A site at i has the same multiplier after turning only i+1. -/
theorem return_jump (hi : On N i) (r : Bool) :
    cv (g.v (patch i false true r)).w =
      jump (cv (O.pre i)) (cv (O.phase p i)^n) true * cv (g.v (patch i false false r)).w := by
  let x := patch i false false r
  have past : ∀ j ∈ active N x, i < j := by
    intro j hj
    have := (mem_active.mp hj).2
    by_contra! le
    simp [x,patch,show j ≠ i+1 by omega] at this
  obtain ⟨pr,ph⟩ := g.past_phase hi past
  have ch := (g.next (x:=x) hi (by simp [x,patch])).jump_eq
  have eq : Function.update x i true = patch i false true r := by
    funext j
    by_cases e : j=i <;> simp [e,x,patch]
  rw [eq,←pr,←ph] at ch
  exact ch

end Burnside253.Paths.Track.Cube
