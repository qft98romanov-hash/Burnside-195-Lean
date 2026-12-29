import Burnside253.SideGrid
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawPairWord

/-! The two rows at a common site. The first registration is exact
even when the operand only shares one letter of the separator.
When the returning occurrence is the next site, both rows are
independent of the right bit, at either value of the left bit. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open FreeGroup (invRev)
open Square (Span Bar)
open Cube (patch)
variable {m n k N N' i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D D' : RankData m}
    {hn : 1 ≤ n} {p p' : ℕ → ℕ} {O O' : Config m}
    {L U R a S X G Y Z P Q b M : Wd m}
local notation "cv" => T.toTower.cls k

structure ReturnPair (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')
    (i u : ℕ) : Prop where
  on : On N i
  on' : On N' i
  pre : ∃ P A B, O.w=P++A ∧ O'.w=P++B ∧ (O.s i).stop < P.length
  earlier : (O'.s i).stop < u
  marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j
  pos : ∀ s, (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i
  coord : ∀ s, g.leftAt i s false = f.leftAt i s false
  flat : On N' (i+1) → (O'.s (i+1)).start = u →
    ∀ l s, f.w (patch i l s false) i = f.w (patch i l s true) i

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

private theorem return_data (hi : On N i)
    (e : O.w = P++U) (e' : O'.w=P++R) (early : (O.s i).stop < P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (j : ℕ) (hj : 0 < j) (le : j ≤ i) (ord : Ordered (nextRoots T hn) N p O) :
    O.phase p j = O'.phase p' j ∧ cv (O.pre j) = cv (O'.pre j) := by
  obtain ⟨span,per⟩ := marks j hj le
  have on : On N j := ⟨hj,le.trans hi.2⟩
  have stop : (O.s j).stop ≤ P.length := by
    rcases le.lt_or_eq with lt|rfl
    · exact (((ord.bar _ on).order (ord.bar _ hi) (ord.lt _ _ on hi lt)).le.trans early.le)
    exact early.le
  unfold Span.stop at stop
  have large := (ord.bar _ on).1
  have atHead : (O.s j).start+p j ≤ P.length := by omega
  have left : (O.s j).start ≤ P.length := by omega
  constructor
  · simp only [Config.phase,e,e',← span,← per,List.take_drop,
      List.take_append_of_le_length atHead]
  · simp only [Config.pre,e,e',← span,List.take_append_of_le_length left]

theorem return_pair (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) N' p' O')
    [Directed ix] [Directed iy] (hi : On N i) (word : O.w = Q++ten b++Z)
    (kept : (g.v (patch i false true false)).w = M++ten b++Z)
    (before : (O.s i).stop ≤ Q.length)
    (after : ((g.v (patch i false true false)).s i).stop ≤ M.length)
    (rt : Selection.Root T k b)
    (h : Ready T D' L U R a S) (corr : Corresponds T D' L R S X G Y)
    (init : O'.w = L++U++R) (gate : Q++ten b <+: X) :
    ReturnPair g f i L.length := by
  have sz : ((ten b).take 1).length = 1 := by
    rw [List.length_take,ten,length_flatten_replicate];have := rt.prim.length_pos;omega
  have sub (P : Wd m) : P++(ten b).take 1 <+: P++ten b :=
    ⟨(ten b).drop 1,by rw [List.append_assoc,List.take_append_drop]⟩
  have start : Q++(ten b).take 1 <+: O.w := (sub Q).trans ⟨_,word.symm⟩
  have endp : M++(ten b).take 1 <+: (g.v (patch i false true false)).w :=
    (sub M).trans ⟨_,kept.symm⟩
  obtain ⟨lt,pref⟩ := h.old_gate f.rules.selected corr rt gate
  have orig : Q++(ten b).take 1 <+: O'.w :=
    pref.trans (by rw [init,List.append_assoc];exact List.prefix_append _ _)
  have early : (O.s i).stop < (Q++(ten b).take 1).length := by rw [List.length_append,sz];omega
  obtain ⟨P,hp⟩ := start
  obtain ⟨P',hp'⟩ := orig
  have all := ix.prefix_sites iy hp.symm hp'.symm hi early
  obtain ⟨hi',span,per⟩ := all i hi le_rfl
  have mks j hj le := (all j ⟨hj,le.trans hi.2⟩ le).2
  obtain ⟨phase,pr⟩ := return_data hi hp.symm hp'.symm early mks i hi.1 le_rfl g.pin_start
  have align (s r : Bool)
      (front : (if s then M else Q)++(ten b).take 1 <+: (f.v (patch i false s r)).w) :
      (g.v (patch i false s false)).s i = (f.v (patch i false s r)).s i ∧
      g.coord (patch i false s false) i = f.coord (patch i false s r) i := by
    apply g.return_link f hi hi' phase pr (by simp [patch]) _ _ _ front
    · cases s
      · rw [base_patch,g.start];simpa only [Bool.false_eq_true,↓reduceIte] using early
      simp only [↓reduceIte,List.length_append,sz];omega
    · intro j _ l;simp [patch,l.ne,show j ≠ i+1 by omega]
    · intro j _ l;simp [patch,l.ne,show j ≠ i+1 by omega]
    · cases s
      · rw [base_patch,g.start];exact ⟨P,hp⟩
      exact endp
  have single (s : Bool) :
      (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
      g.leftAt i s false = f.leftAt i s false := by
    apply align s false
    cases s
    · rw [base_patch,f.start];exact ⟨P',hp'⟩
    exact g.return_word f hi hi' word kept phase pr rt h corr init gate
  refine ⟨hi,hi',⟨_,_,_,hp.symm,hp'.symm,early⟩,by rw [←span];omega,
    mks,fun s => (single s).1,fun s => (single s).2,?_⟩
  intro next hit l s
  have double : (g.v (patch i false s false)).s i = (f.v (patch i false s true)).s i := by
    apply (align s true _).1
    cases s
    · rw [f.return_next next h corr init hit]
      exact ((sub Q).trans gate).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
    exact (sub M).trans (g.return_both f hi hi' word kept phase pr rt h corr init gate next hit)
  have same : f.w (patch i false s false) i = f.w (patch i false s true) i :=
    congrArg Span.width ((single s).1.symm.trans double)
  have add := f.additive hi' s
  cases l <;> omega

theorem return_tag_column {u : ℕ} (pair : ReturnPair g f i u) (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s, g.mark (patch i l s false) i 87 ↔ f.mark (patch i l s false) i 87) := by
  obtain ⟨_,_,_,e,e',early⟩ := pair.pre
  have hi := pair.on
  have hi' := pair.on'
  have data j hj le := return_data hi e e' early pair.marks j hj le g.pin_start
  have per := (pair.marks i hi.1 le_rfl).2
  obtain ⟨phase,pr⟩ := data i hi.1 le_rfl
  have head (s : Bool) : g.w (patch i false s false) i = f.w (patch i false s false) i :=
    congrArg Span.width (pair.pos s)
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
    have := pair.coord s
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

theorem return_column {u : ℕ} (pair : ReturnPair g f i u) (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i := by
  obtain ⟨col,tie,_⟩ := g.return_tag_column f pair code
  exact ⟨col,tie⟩

end Cube
end Burnside253.Paths.Track
