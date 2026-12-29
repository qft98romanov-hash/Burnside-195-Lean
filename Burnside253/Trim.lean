-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Reversal
import Burnside253.Marks

/-! Trimming a word with two short ends and a middle in the 44 strip.
If an occurrence exceeds the 64 strip it meets both ends, so a single
turn suffices. All bounds use twice the lengths, without rounding. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A L V R P U Q a S X G Y : Wd m}

/-- A fragment of a current root in the given strip fits for every root.
On a second line the overlap is shorter than eleven of its own periods. -/
theorem fragment_fit {F : Roots (Fin m × Bool)} (hq : 22 ≤ q)
    (ha : a ∈ F.set) (fg : FracPower a G) (bound : 2*G.length ≤ q*a.length) :
    Fits F.set q G := by
  intro b hb M sub fm
  obtain ⟨r,whole⟩ := (frac_iff (F.primitive _ ha) [] G []).mp fg
  simp only [List.nil_append,List.append_nil,List.length_nil,zero_add] at whole
  have ca : F.family.current (lineOf a (F.primitive _ ha) r) := ⟨a,ha,r,rfl⟩
  obtain ⟨P,Q,e⟩ := sub
  obtain ⟨s,part⟩ := (frac_iff (F.primitive _ hb) P M Q).mp fm
  have cb : F.family.current (lineOf b (F.primitive _ hb) s) := ⟨b,hb,s,rfl⟩
  rw [e] at part
  have len := part.bound
  by_cases eq : lineOf b (F.primitive _ hb) s = lineOf a (F.primitive _ ha) r
  · have per : b.length = a.length := congrArg Line.p eq
    rw [per]; omega
  · have overlap := (Geometry.overlap cb ca eq
      (part.common whole le_rfl (Nat.zero_le _) le_rfl len)).1
    change P.length+M.length-P.length < 11*b.length at overlap
    have := Nat.mul_le_mul_right b.length hq
    omega

/-- A long occurrence in `L ++ V ++ R` must begin in `L` and end in `R`.
The two remaining contexts thus inherit the twenty-unit bounds. -/
private theorem trim_contexts {F : Set (Wd m)}
    (fl : Fits F 20 L) (fv : Fits F (n+44) V) (fr : Fits F 20 R)
    (e : L++V++R = P++U++Q) (ha : a ∈ F) (fu : FracPower a U)
    (long : (n+64)*a.length < 2*U.length) : Fits F 20 P ∧ Fits F 20 Q := by
  have len := congrArg List.length e
  simp only [List.length_append] at len
  have l : L <+: P++U++Q := ⟨V++R,by rw [← e,List.append_assoc]⟩
  have r : R <:+ P++U++Q := ⟨L++V,e⟩
  have p : P <+: P++U++Q := ⟨U++Q,by rw [List.append_assoc]⟩
  have g : Q <:+ P++U++Q := List.suffix_append _ _
  constructor
  · apply fl.infix
    apply List.IsPrefix.isInfix
    apply List.prefix_of_prefix_length_le p l
    by_contra! late
    have sub : U++Q <:+ V++R :=
      List.suffix_of_suffix_length_le
        (show U++Q <:+ P++U++Q from ⟨P,by rw [List.append_assoc]⟩)
        (show V++R <:+ P++U++Q from ⟨L,by rw [← e,List.append_assoc]⟩)
        (by simp only [List.length_append]; omega)
    exact (Nat.not_le.mpr long) ((fv.append fr) _ ha _
      (List.infix_append_left.trans sub.isInfix) fu)
  · apply fr.infix
    apply List.IsSuffix.isInfix
    apply List.suffix_of_suffix_length_le g r
    by_contra! early
    have sub : P++U <+: L++V :=
      List.prefix_of_prefix_length_le (List.prefix_append _ Q)
        (show L++V <+: P++U++Q from ⟨R,e⟩) (by simp only [List.length_append]; omega)
    have left : Fits F (n+64) (L++V) := (fl.append fv).mono (by omega)
    exact (Nat.not_le.mpr long) (left _ ha _ (List.infix_append_right.trans sub.isInfix) fu)

/-- A side of the two-triangle normalization adds at most 20 units to
the remaining context, independently of the new central extension. -/
private theorem trim_flanks (h : Ready T D P U Q a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D P Q S X G Y)
    (left : Fits (roots D n) 20 P) (right : Fits (roots D n) 20 Q) :
    Fits (roots D n) 40 X ∧ Fits (roots D n) 40 Y := by
  obtain ⟨_,P',d₁,d₂,d₃,V,e₁,e₂,e₃,Q',H,K,cut,hx,hy,_⟩ := g
  have ax := selected_axioms h.pos sel
  have short {Z} (hz : ((setData T D).toTower.ctxS (k+1) 10).Side Z) :
      Fits (roots D n) 20 Z := by
    rw [← rt_eq T D]
    intro b hb W sub fr
    have small := ax.runs hz hb fr sub
    change W.length < 10*b.length at small
    omega
  have l : Fits (roots D n) 20 P' := left.infix ⟨[],d₁,by simp [cut.hL]⟩
  have r : Fits (roots D n) 20 Q' := right.infix ⟨e₂,[],by simp [cut.hR]⟩
  have ld := short ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := short ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  exact ⟨(l.append ld).infix ⟨[],H,by rw [List.nil_append,hx]⟩,
    (re.append r).infix ⟨K,[],by rw [List.append_nil,hy]⟩⟩

/-- Extend a violating subword at its actual position. The upper bound
from the three pieces leaves enough room for the complementary segment. -/
private theorem trim_ready (hn : 146 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (lo : 64 ≤ q) (ha : A ∈ T.Can k) (fit : Fits (roots D n) (n+84) A)
    (bad : ¬Fits (roots D n) (n+q) A) :
    ∃ P U Q a S, A = P++U++Q ∧ Ready T D P U Q a S ∧
      (n+q)*a.length < 2*U.length := by
  have pos : 1 ≤ n := by omega
  rw [← nextRoots_eq T D pos sel] at bad
  unfold Fits at bad
  push Not at bad
  obtain ⟨b,hb,M,⟨H,K,eq⟩,fm,long⟩ := bad
  have len : 52*b.length ≤ M.length := by
    have := Nat.mul_le_mul_right b.length (show 106 ≤ n+q by omega)
    omega
  obtain ⟨u,hu,per,_,_,wide⟩ := Marks.cover hb fm eq.symm len
  obtain ⟨P,U,Q,a,e,_,_,width,ha',size,fu,hm,big⟩ :=
    Marks.literal (nextRoots_ctx T D pos sel) hu
  have rt := (at_root sel pos).mp ha'
  have upper := fit a (by rw [← rt_eq T D];exact ha') U ⟨P,Q,e.symm⟩ fu
  rw [Nat.add_mul] at upper
  have room := Nat.mul_le_mul_right a.length hn
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot rt.prim.length_pos fu
  have pref : U <+: (List.replicate n (a.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate]
    omega
  obtain ⟨S,pow⟩ := pref
  refine ⟨P,U,Q,a.rotate j,S,e,
    ⟨e ▸ ha,rt.rotate pos le_rfl j,hm,pow,?_,?_⟩,?_⟩
  · rw [List.length_rotate]; omega
  · rw [List.length_rotate]; omega
  · rw [List.length_rotate,size,per]; omega

/-- If the q strip fails, one actual turn reaches the (120-q) strip.
In particular a violation at 83 gives a representative in strip 37. -/
theorem trim_bad (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 146 ≤ n) (sel : D.Rel = Selection.nextRel T k) (lo : 64 ≤ q) (hi : q ≤ 84)
    {A L V R : Wd m} (ha : A ∈ T.Can k) (e : A = L++V++R)
    (fl : Fits (roots D n) 20 L) (fv : Fits (roots D n) (n+44) V)
    (fr : Fits (roots D n) 20 R) (bad : ¬Fits (roots D n) (n+q) A) :
    ∃ B, Strip T D (120-q) B ∧ (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) B ∧ B ≠ [] := by
  have fit : Fits (roots D n) (n+84) A := by
    rw [e]; exact ((fl.append fv).append fr).mono (by omega)
  obtain ⟨P,U,Q,a,S,eq,h,long⟩ := trim_ready hn sel lo ha fit bad
  have aux := Nat.mul_le_mul_right a.length (Nat.add_le_add_left lo n)
  have root : a ∈ roots D n := by rw [← nextRoots_eq T D h.pos sel]; exact h.root
  obtain ⟨left,right⟩ := trim_contexts fl fv fr (e.symm.trans eq) root
    ⟨n,(show U <+: _ from ⟨S,h.eq⟩).isInfix⟩ (aux.trans_lt long)
  obtain ⟨X,G,Y,g⟩ := h.exists_corresponding sel
  obtain ⟨fx,fy⟩ := trim_flanks h sel g left right
  obtain ⟨_,upper,big,fg⟩ := h.cost sel g
  have fG : Fits (roots D n) (n+40-q) G := by
    rw [← nextRoots_eq T D h.pos sel]
    apply fragment_fit (by omega) (show FreeGroup.invRev a ∈ (nextRoots T h.pos).set
      from h.root.inverse le_rfl) fg
    rw [FreeGroup.invRev_length,Nat.sub_mul,Nat.add_mul]
    rw [Nat.add_mul] at long
    omega
  have turn : FullTurn T D 0 A (X++G++Y) := by
    refine ⟨P,U,Q,a,S,eq,h.root,h.maximal,h.eq,?_,g.result⟩
    rw [Nat.sub_zero]
    rw [Nat.add_mul] at long
    omega
  refine ⟨X++G++Y,⟨?_,((fx.append fG).append fy).mono (by omega)⟩,
    (insert_class sel (forget turn)).symm,?_⟩
  · rw [← g.result]
    exact T.toTower.can_mem _ le_rfl _
  · intro empty
    have pos := h.root.prim.length_pos
    have zero := congrArg List.length empty
    simp only [List.length_append,List.length_nil] at zero
    omega

/-- The same dichotomy uniformly trims to 64 at n ≥ 146. -/
theorem trim64 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 146 ≤ n) (sel : D.Rel = Selection.nextRel T k) {A L V R : Wd m}
    (ha : A ∈ T.Can k) (e : A = L++V++R) (fl : Fits (roots D n) 20 L)
    (fv : Fits (roots D n) (n+44) V) (fr : Fits (roots D n) 20 R) (ne : A ≠ []) :
    ∃ B, Strip T D 64 B ∧ (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) B ∧ B ≠ [] := by
  by_cases fit : Fits (roots D n) (n+64) A
  · exact ⟨A,⟨ha,fit⟩,rfl,ne⟩
  obtain ⟨B,hb,eq,nz⟩ := trim_bad T D hn sel le_rfl (by decide) ha e fl fv fr fit
  exact ⟨B,⟨hb.1,hb.2.mono (by omega)⟩,eq,nz⟩

theorem trim (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 208 ≤ n) (sel : D.Rel = Selection.nextRel T k) {A L V R : Wd m}
    (ha : A ∈ T.Can k) (e : A = L++V++R) (fl : Fits (roots D n) 20 L)
    (fv : Fits (roots D n) (n+44) V) (fr : Fits (roots D n) 20 R) (ne : A ≠ []) :
    ∃ B, Strip T D 83 B ∧ (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) B ∧ B ≠ [] := by
  obtain ⟨B,hb,eq,nz⟩ := trim64 T D (by omega) sel ha e fl fv fr ne
  exact ⟨B,⟨hb.1,hb.2.mono (by omega)⟩,eq,nz⟩

end Burnside253.Paths
