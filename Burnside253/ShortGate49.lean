-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GlueBarrier
import Burnside253.FastBase
import Burnside253.Carried

/-! An untouched six-fold gate after the ten-fold separator
is sufficient to recover a column of the local table. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open FreeGroup (invRev)
open Descending (State SetB)
open Square (Span Bar)
variable {m n k N N' i j d r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {A B P Q U U' b c : Wd m} {I J K H : Span}

namespace Track
open Cube (patch)
variable {O O' Y : Config m}
local notation "cv" => T.toTower.cls k

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

open Hub
variable [Splice6 T]
theorem barrier_six_single (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++(List.replicate 6 c).flatten++U) (e' : O'.w = P++ten b++Q++(List.replicate 6 c).flatten++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length) (span : O.s i = O'.s i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (s : Bool) :
    (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
    g.leftAt i s false = f.leftAt i s false := by
  let x := patch i false s false
  obtain ⟨V,out,lo⟩ := g.single_barrier hi (Q:=Q++(List.replicate 6 c).flatten++U)
    (by simp only [e,List.append_assoc]) hb before s
  obtain ⟨W,out',lo'⟩ := f.single_barrier hi' (Q:=Q++(List.replicate 6 c).flatten++U')
    (by simp only [e',List.append_assoc]) hb (span ▸ before) s
  have op : (g.v x).w = V++Q++(List.replicate 6 c).flatten++U := by simpa only [List.append_assoc] using out
  have oq : (f.v x).w = W++Q++(List.replicate 6 c).flatten++U' := by simpa only [List.append_assoc] using out'
  have a := g.single_jump hi s
  have b' := f.single_jump hi' s
  change cv (g.v x).w = _ at a
  change cv (f.v x).w = _ at b'
  rw [op,e,phase,pr] at a
  rw [oq,e'] at b'
  rw [Tower.cls_append,T.toTower.cls_append k (P++ten b++Q++(List.replicate 6 c).flatten),← mul_assoc] at a b'
  have z := (mul_right_cancel a).trans (mul_right_cancel b').symm
  rw [Tower.cls_append,T.toTower.cls_append k (W++Q)] at z
  have can := (g.valid x).can
  have can' := (f.valid x).can
  rw [op] at can
  rw [oq] at can'
  have gate : Pair.Gate (T.Can k) ((List.replicate 6 c).flatten) := by
    intro L R P Q h j
    obtain ⟨Z,old,sub⟩ := hc.long
    have ten_sub : ten c <:+: Z :=
      (TowerFull.pow_prefix_le (a:=c) (show 10 ≤ 10*n by omega)).isInfix.trans sub
    exact Splice6.get (T:=T) (L:=L) (R:=R) (P:=P) (Q:=Q)
      hc.prim hc.red hc.fresh old ten_sub h j
  obtain rfl := List.append_cancel_right (gate.left_eq (T:=T.toTower)
    le_rfl can can' (mul_right_cancel z))
  have equal : (g.v x).w.take V.length = (f.v x).w.take V.length := by
    rw [op,oq];simp only [List.append_assoc,List.take_left]
  have link := g.link f (x:=x) (y:=x) hi hi' phase rfl (z:=1)
    (by rw [one_mul,pr])
  have clean : ∀ t, On N t → t < i → x t = false :=
    fun t _ lt => by simp [x,patch,lt.ne]
  rw [g.corr_initial hi clean,f.corr_initial hi' (fun t _ lt => by simp [x,patch,lt.ne]),
    mul_one,inv_one,mul_one] at link
  have per : p i = p' i := by rw [← g.phase_length hi,← f.phase_length hi',phase]
  have other := (f.valid x).bar _ hi'
  rw [← per] at other
  obtain ⟨d,l,r,l',r',_⟩ := link.prefix (g.valid x).can (f.valid x).can ((g.valid x).bar _ hi) other
  have bars := Transport.same_bar ((g.valid x).bar _ hi) other (s:=0) (s':=0)
    (t:=V.length) (t':=V.length) (d:=d)
    (by omega) lo.le (by omega) lo'.le
    (by simpa only [Transport.part,List.drop_zero,Nat.sub_zero] using equal)
    (by omega) (by omega) (by omega) (by omega)
  have eq : (g.v x).s i = (f.v x).s i := by
    simp [Transport.atCut] at bars
    exact Span.eq bars.1 bars.2
  have preEq : (g.v x).pre i = (f.v x).pre i := by
    have le : ((g.v x).s i).start ≤ V.length := by
      change ((g.v x).s i).stop < V.length at lo
      unfold Span.stop at lo;omega
    rw [Config.pre,Config.pre,← eq]
    simpa only [List.take_take,Nat.min_eq_left le] using
      congrArg (List.take ((g.v x).s i).start) equal
  have val := congrArg cv preEq
  unfold x at val
  rw [g.single_pre hi,f.single_pre hi',← phase,← pr] at val
  exact ⟨eq,Priority.walk_injective T (g.phase_root hi) (mul_left_cancel val)⟩


/-- Common column at zero and equal priority even if a right neighbour
passes through one of the separators. -/
private theorem barrier_six_core (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++(List.replicate 6 c).flatten++U) (e' : O'.w = P++ten b++Q++(List.replicate 6 c).flatten++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s r, g.w (patch i l s r) i = f.w (patch i l s r) i →
      (g.mark (patch i l s r) i 87 ↔ f.mark (patch i l s r) i 87)) := by
  have ord := (g.valid zero).toOrdered
  rw [g.start] at ord
  have data (j : ℕ) (hj : 0 < j) (le : j ≤ i) :
      O.phase p j = O'.phase p' j ∧ cv (O.pre j) = cv (O'.pre j) := by
    obtain ⟨span,per⟩ := marks j hj le
    have on : On N j := ⟨hj,le.trans hi.2⟩
    have stop : (O.s j).stop ≤ P.length := by
      rcases le.lt_or_eq with lt|rfl
      · exact (((ord.bar _ on).order (ord.bar _ hi) (ord.lt _ _ on hi lt)).le.trans before)
      · exact before
    unfold Span.stop at stop
    have large := (ord.bar _ on).1
    have atHead : (O.s j).start+p j ≤ P.length := by omega
    have left : (O.s j).start ≤ P.length := by omega
    constructor
    · simp only [Config.phase,e,e',← span,← per,List.take_drop,List.append_assoc,
        List.take_append_of_le_length atHead]
    · simp only [Config.pre,e,e',← span,List.append_assoc,List.take_append_of_le_length left]
  obtain ⟨span,per⟩ := marks i hi.1 le_rfl
  obtain ⟨phase,pr⟩ := data i hi.1 le_rfl
  have single := g.barrier_six_single f hi hi' e e' hb hc before span phase pr
  have head (s : Bool) : g.w (patch i false s false) i = f.w (patch i false s false) i :=
    congrArg Span.width (single s).1
  have same (s : Bool) : g.leftAt i s = f.leftAt i s := by
    funext l
    by_cases pos : 1 < i
    · have left : On N (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi.2⟩
      have left' : On N' (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi'.2⟩
      obtain ⟨ph,pre⟩ := data (i-1) left.1 (Nat.sub_le i _)
      have eq := g.consecutive f (x:=patch i l s false) (y:=patch i l s false) (z:=1)
        left (by rw [Nat.sub_add_cancel hi.1];exact hi) left'
        (by rw [Nat.sub_add_cancel hi'.1];exact hi') ph
      rw [Nat.sub_add_cancel hi.1] at eq
      exact eq phase rfl rfl (by rw [one_mul,pre]) (by rw [one_mul,pr])
    have a := g.leftAt_diff hi s false true
    have b₀ := f.leftAt_diff hi' s false true
    unfold w at a b₀
    rw [g.flatL (by unfold On;omega)] at a
    rw [f.flatL (by unfold On;omega)] at b₀
    have := (single s).2
    cases l <;> cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
  refine ⟨?_,?_,?_⟩
  · intro l s
    have x := g.leftAt_diff hi s l false
    have y := f.leftAt_diff hi' s l false
    rw [same,head] at x
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at x y <;> omega
  · funext L R
    unfold priority center
    rw [per,phase,same false,same true]
  intro l s r wd
  have eq : (g.v (patch i l s r)).phase p i = (f.v (patch i l s r)).phase p' i := by
    rw [g.vertex_phase hi,f.vertex_phase hi',g.coord_actual hi,f.coord_actual hi',phase,same]
  have bg := (g.valid (patch i l s r)).bar _ hi
  have bf := (f.valid (patch i l s r)).bar _ hi'
  unfold Config.phase at eq
  unfold Cube.mark
  rw [per] at bg eq ⊢
  exact ⟨fun h => h.of_phase bf eq wd,fun h => h.of_phase bg eq.symm wd.symm⟩

theorem barrier_six_tag_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++(List.replicate 6 c).flatten++U) (e' : O'.w = P++ten b++Q++(List.replicate 6 c).flatten++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s, g.mark (patch i l s false) i 87 ↔ f.mark (patch i l s false) i 87) := by
  obtain ⟨col,tie,tags⟩ := g.barrier_six_core f hi hi' e e' hb hc before marks code
  exact ⟨col,tie,fun l s => tags l s false (col l s)⟩

end Cube
end Track
end Burnside253.Paths
