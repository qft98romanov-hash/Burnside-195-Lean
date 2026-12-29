-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideLast

/-! Column agreement with a single separator preserved by the
singleton turn, and the unturned row with a single separator. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k


namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem unturned (hi : On N i) (e : O.w = P++ten b++U)
    (hb : Selection.Root T k b) (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b).length ≤ (O.s (i+1)).start)
    (l : Bool) :
    g.w (patch i l false false) i = g.w (patch i l false true) i := by
  by_cases hj : On N (i+1)
  swap
  · unfold w;rw [g.flatR hj]
  have st := g.next (x:=patch i false false false) hj (by
    simp [patch,show i+1 ≠ i-1 by omega])
  rw [updR,base_patch,g.start] at st
  have same := st.keeps_prefix g.rules.selected g.pin_start
    (g.valid _).toOrdered e hb (after hj) hi (by omega) before
  have base : g.w (patch i false false false) i = g.w (patch i false false true) i := by
    unfold w;rw [base_patch,g.start,same]
  have add := g.additive hi false
  cases l <;> omega

theorem kept_single (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b)
    (before : (O.s i).stop ≤ P.length) (span : O.s i = O'.s i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (s : Bool) (kept : ∃ V, (g.v (patch i false s false)).w = V++ten b++U) :
    (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
    g.leftAt i s false = f.leftAt i s false := by
  let x := patch i false s false
  obtain ⟨V,op⟩ := kept
  have a := g.single_jump hi s
  have b' := f.single_jump hi' s
  change cv (g.v x).w = _ at a
  change cv (f.v x).w = _ at b'
  change (g.v x).w = _ at op
  rw [op,e,phase,pr] at a
  rw [e'] at b'
  rw [Tower.cls_append,T.toTower.cls_append k (P++ten b),← mul_assoc] at a
  rw [T.toTower.cls_append k (P++ten b),←mul_assoc] at b'
  have z := mul_right_cancel a
  have can := (g.valid x).can
  rw [op] at can
  have old := (f.valid zero).can
  rw [f.start,e'] at old
  have gate : Pair.Gate (T.Can k) (ten b) :=
    Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl hb.prim hb.red hb.fresh
  have eqCls : cv (f.v x).w = cv (V++ten b++U') := by
    rw [b',T.toTower.cls_append k (V++ten b),z]
  have oq := (T.toTower.cls_eq_iff le_rfl).mp eqCls
  rw [T.ih6 k le_rfl _ (f.valid x).can,T.ih6 k le_rfl _ (gate _ _ _ _ can old)] at oq
  obtain ⟨V₁,h₁,lo⟩ := g.single_barrier hi e hb before s
  obtain ⟨V₂,h₂,lo'⟩ := f.single_barrier hi' e' hb (span ▸ before) s
  rw [List.append_cancel_right (h₁.symm.trans op)] at lo
  rw [List.append_cancel_right (h₂.symm.trans oq)] at lo'
  have equal : (g.v x).w.take (V++ten b).length = (f.v x).w.take (V++ten b).length := by
    rw [op,oq,List.take_left,List.take_left]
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
    (t:=(V++ten b).length) (t':=(V++ten b).length) (d:=d)
    (by omega) lo.le (by omega) lo'.le
    (by simpa only [Transport.part,List.drop_zero,Nat.sub_zero] using equal)
    (by omega) (by omega) (by omega) (by omega)
  have eq : (g.v x).s i = (f.v x).s i := by
    simp [Transport.atCut] at bars
    exact Span.eq bars.1 bars.2
  have preEq : (g.v x).pre i = (f.v x).pre i := by
    have le : ((g.v x).s i).start ≤ (V++ten b).length := by
      change ((g.v x).s i).stop < (V++ten b).length at lo
      unfold Span.stop at lo;omega
    rw [Config.pre,Config.pre,← eq]
    simpa only [List.take_take,Nat.min_eq_left le] using
      congrArg (List.take ((g.v x).s i).start) equal
  have val := congrArg cv preEq
  unfold x at val
  rw [g.single_pre hi,f.single_pre hi',← phase,← pr] at val
  exact ⟨eq,Priority.walk_injective T (g.phase_root hi) (mul_left_cancel val)⟩


/-- The left coordinate fixes the phase independently of the right bit. -/
theorem align_tags (hi : On N i) (hi' : On N' i)
    (phase : O.phase p i = O'.phase p' i) (same : ∀ s, g.leftAt i s = f.leftAt i s)
    (l s r r' : Bool) (wd : g.w (patch i l s r) i = f.w (patch i l s r') i) :
    g.mark (patch i l s r) i 87 ↔ f.mark (patch i l s r') i 87 := by
  have per : p i = p' i := by rw [←g.phase_length hi,←f.phase_length hi',phase]
  have eq : (g.v (patch i l s r)).phase p i = (f.v (patch i l s r')).phase p' i := by
    rw [g.vertex_phase hi,f.vertex_phase hi',g.coord_actual hi,f.coord_actual hi',phase,same]
    have pos := hi.1
    simp [patch,show i-1 ≠ i by omega]
  have bg := (g.valid (patch i l s r)).bar _ hi
  have bf := (f.valid (patch i l s r')).bar _ hi'
  unfold Config.phase at eq
  unfold Cube.mark
  rw [per] at bg eq ⊢
  exact ⟨fun h => h.of_phase bf eq wd,fun h => h.of_phase bg eq.symm wd.symm⟩

theorem mark_right (hi : On N i) (l s r : Bool)
    (wd : g.w (patch i l s false) i = g.w (patch i l s r) i) :
    g.mark (patch i l s false) i 87 ↔ g.mark (patch i l s r) i 87 :=
  g.align_tags g hi hi rfl (fun _ => rfl) l s false r wd

theorem kept_tag_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b)
    (kept : ∃ V, (g.v (patch i false true false)).w = V++ten b++U)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s, g.mark (patch i l s false) i 87 ↔ f.mark (patch i l s false) i 87) := by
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
  have key := g.kept_single f hi hi' e e' hb before span phase pr
  have stay (s : Bool) : ∃ V, (g.v (patch i false s false)).w = V++ten b++U := by
    cases s
    · rw [base_patch,g.start];exact ⟨_,e⟩
    exact kept
  have single := fun s => key s (stay s)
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
  have col (l s : Bool) : g.w (patch i l s false) i = f.w (patch i l s false) i := by
    have x := g.leftAt_diff hi s l false
    have y := f.leftAt_diff hi' s l false
    rw [same,head] at x
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at x y <;> omega
  refine ⟨col,?_,fun l s => g.align_tags f hi hi' phase same l s false false (col l s)⟩
  funext L R
  unfold priority center
  rw [per,phase,same false,same true]

theorem kept_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b)
    (kept : ∃ V, (g.v (patch i false true false)).w = V++ten b++U)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i := by
  obtain ⟨col,tie,_⟩ := g.kept_tag_column f hi hi' e e' hb kept before marks code
  exact ⟨col,tie⟩

end Cube
end Burnside253.Paths.Track
