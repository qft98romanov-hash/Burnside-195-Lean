-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Assembly
import Burnside253.Turn
import Burnside253.SubShape
import Burnside253.Trim

/-! The two actions from a local word choice and paths in the beta strip. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind First Action LocalGeometry
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
local notation "Letter" => Fin m × Bool

def Edge (A B : Wd m) : Prop :=
  Strip T D 83 A ∧ Strip T D 83 B ∧ Insertion T 20 A B

def Joined := Relation.EqvGen (Edge T D)

variable {T D} {A B : Wd m}

theorem post_edge (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (h : Edge T D A B) (x : Letter) :
    Insertion T 41 (T.can k (A++[x])) (T.can k (B++[x])) := by
  obtain ⟨ha,_,L,V,Y,a,rfl,root,pv,len,rfl⟩ := h
  have ar : a ∈ roots D n := by
    change (List.replicate n a).flatten ∈ D.Rel
    rw [sel]; exact ⟨a,root,rfl⟩
  have pa := root.prim.length_pos
  have hm := Nat.mul_le_mul_right a.length hn
  rw [Nat.sub_mul] at len
  obtain ⟨v,S,pre,hv,out,ins⟩ := transport T D hn sel x ar ha.1
    ⟨n,pv.isInfix⟩ (by omega)
  exact ⟨L,v,S,a,out,root,pre.trans pv,by rw [Nat.sub_mul];omega,ins⟩

theorem post_strip (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (h : Strip T D 83 A) (x : Letter) : Strip T D 103 (T.can k (A++[x])) :=
  ⟨T.toTower.can_mem _ le_rfl _,post_fit T D hn sel h.1 x h.2⟩

variable (T D) (f : Wd m → D.Can)

/-- Intermediates may be outside the core, but after one extra letter
they have to stay in the domain of f. -/
def Guarded (A : Wd m) : Prop := ∀ x : Letter, Strip T D 83 (T.can k (A++[x]))

def Link (A B : Wd m) : Prop :=
  Move T D 83 A B ∧ Guarded T D A ∧ Guarded T D B

def Travel := Relation.EqvGen (Link T D)

def Safe (Z : Wd m) : Prop := Strip T D 61 (T.can k Z) ∧
    ∃ U, Core T D U ∧ Travel T D (T.can k Z) U

def ConstantOnTurns : Prop := ∀ A B, Strip T D 83 A → Strip T D 83 B →
    FullTurn T D 41 A B → f A = f B

/-- A word choice on the smaller domain H+41.5. Class preservation
and nonvanishing will follow from the trajectory of the selection. -/
structure Laws : Prop where
  selected : D.Rel = Selection.nextRel T k
  const : ConstantOnTurns T D f
  inverse : ∀ A, Strip T D 83 A → (f (FreeGroup.invRev A)).val = FreeGroup.invRev (f A).val
  common : ∀ A B, Core T D A → Core T D B → f A = f B → Travel T D A B
  prefixes : ∀ A, Core T D A → ∀ P, P <+: A → Safe T D P
  append : ∀ A, Core T D A → ∀ x : Letter, Safe T D (A++[x])
  right_rep : ∀ q, ∃ A, Core T D A ∧ f A = q ∧
    ∀ x : Letter, Core T D (T.can k (A++[x])) ∧ Safe T D (x::A)
  trajectory : ∀ A, Strip T D 83 A → Connected T D (n-40) A (f A).val

structure Data : Prop extends Laws T D f where
  output : ∀ q : D.Can, q.val ∈ T.Can k ∧ Fits (roots D n) (n+44) q.val
  small : ∀ A ∈ T.Can k, Fits (roots D n) (n-104) A → (f A).val = A

variable {T D f} (h : Data T D f) (hn : 124 ≤ n)

theorem widen {p q : ℕ} (s : Strip T D p A) (le : p ≤ q) :
    Strip T D q A := ⟨s.1,s.2.mono (by omega)⟩

theorem safe_core (hA : Core T D (T.can k A)) : Safe T D A :=
  ⟨widen (p:=41) hA (by decide),_,hA,Relation.EqvGen.refl _⟩

theorem simple_guard (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hA : Strip T D 63 A) : Guarded T D A := by
  intro x
  exact ⟨T.toTower.can_mem _ le_rfl _,
    (post_fit T D hn sel hA.1 x hA.2).mono (by omega)⟩

include h hn in
theorem congr_insert (ha : Strip T D 83 A) (hb : Strip T D 83 B)
    (e : Insertion T 41 A B) : f A = f B :=
  h.const _ _ ha hb (realize h.selected (by omega) (by omega) ha e)

include h hn in
theorem one_step (e : Edge T D A B) (ga : Guarded T D A) (gb : Guarded T D B)
    (x : Letter) : f A = f B ∧ f (T.can k (A++[x])) = f (T.can k (B++[x])) := by
  refine ⟨congr_insert h hn (widen e.1 (by decide)) (widen e.2.1 (by decide)) ?_,
    congr_insert h hn (ga x) (gb x) (post_edge (by omega) h.selected e x)⟩
  obtain ⟨L,V,Y,a,ea,ra,pv,len,out⟩ := e.2.2
  exact ⟨L,V,Y,a,ea,ra,pv,le_trans (Nat.mul_le_mul_right _ (by omega)) len,out⟩

include h hn in
theorem post_path (join : Travel T D A B) (x : Letter) :
    f A = f B ∧ f (T.can k (A++[x])) = f (T.can k (B++[x])) := by
  induction join with
  | rel a b h' =>
    obtain ⟨⟨ha,hb,mv⟩,ga,gb⟩ := h'
    rcases orient h.selected (by omega) (by omega) ha mv with l|r
    · exact one_step h hn ⟨ha,hb,l⟩ ga gb x
    · have e := one_step h hn ⟨hb,ha,r⟩ gb ga x
      exact ⟨e.1.symm,e.2.symm⟩
  | refl => exact ⟨rfl,rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1,ih.2.trans ih'.2⟩

include h hn in
theorem post (ha : Safe T D A) (hb : Core T D B) (eq : f (T.can k A) = f B)
    (x : Letter) : f (T.can k (A++[x])) = f (T.can k (B++[x])) := by
  obtain ⟨_,U,hu,t⟩ := ha
  obtain ⟨eu,ew⟩ := post_path h hn t x
  rw [T.toTower.can_append_left le_rfl] at ew
  exact ew.trans (post_path h hn (h.common _ _ hu hb (eu.symm.trans eq)) x).2

include h hn in
theorem pre (ha : Safe T D (FreeGroup.invRev A)) (hb : Core T D B)
    (eq : f (T.can k A) = f B) (x : Letter) :
    f (T.can k (x::A)) = f (T.can k (x::B)) := by
  have aa := strip_inv T D (by omega) h.selected ha.1
  rw [← T.ih7 _ le_rfl,FreeGroup.invRev_invRev] at aa
  have bb : Strip T D 41 B := hb
  have rb := strip_inv T D (by omega) h.selected bb
  have inv : f (T.can k (FreeGroup.invRev A)) = f (FreeGroup.invRev B) := by
    apply Subtype.ext
    rw [T.ih7 k le_rfl,h.inverse _ (widen aa (by decide)),h.inverse _ (widen bb (by decide)),eq]
  have p := post h hn ha rb inv (li x)
  have left := simple_guard (by omega) h.selected (widen ha.1 (by decide)) (li x)
  rw [T.toTower.can_append_left le_rfl] at left
  have right := simple_guard (by omega) h.selected (widen rb (by decide)) (li x)
  have e := (h.inverse _ left).trans ((congrArg FreeGroup.invRev
    (congrArg Subtype.val p)).trans (h.inverse _ right).symm)
  rw [← T.ih7 k le_rfl,← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_append,
    FreeGroup.invRev_invRev,FreeGroup.invRev_invRev,
    show FreeGroup.invRev [li x] = [x] from congrArg (fun c => [c]) (li_li x)] at e
  exact Subtype.ext e

theorem Data.onto_core (h : Data T D f) (q : D.Can) : ∃ A, Core T D A ∧ f A = q := by
  obtain ⟨A,ha,eq,_⟩ := h.right_rep q
  exact ⟨A,ha,eq⟩

include h hn in
theorem sound (ha : Strip T D 83 A) :
    (setData T D).toTower.cls (k+1) (f A).val = (setData T D).toTower.cls (k+1) A ∧
      (A ≠ [] ↔ (f A).val ≠ []) :=
  invariant h.selected (by omega) (h.trajectory _ ha)

noncomputable def representative (h : Data T D f) (q : D.Can) := (h.onto_core q).choose

theorem rep_spec (h : Data T D f) (q : D.Can) :
    Core T D (representative h q) ∧ f (representative h q) = q :=
  (h.onto_core q).choose_spec

noncomputable def chart (h : Data T D f) (hn : 124 ≤ n) : Chart m D.Can where
  F A := f (T.can k A)
  L x q := f (T.can k (x :: representative h q))
  R x q := f (T.can k (representative h q ++ [x]))
  ok := Safe T D
  left := by
    intro A ha x
    obtain ⟨hb,e⟩ := rep_spec h (f (T.can k A))
    exact (pre h hn ha hb e.symm x).symm
  right := by
    intro A ha x
    obtain ⟨hb,e⟩ := rep_spec h (f (T.can k A))
    exact (post h hn ha hb e.symm x).symm
  free := by
    intro A B he
    apply congrArg f
    apply (T.toTower.cls_eq_iff le_rfl).mp
    unfold Tower.cls
    rw [he]
  cover := by
    intro q
    obtain ⟨A,ha,rfl,edge⟩ := h.right_rep q
    refine ⟨A,congrArg f (T.ih6 _ le_rfl _ ha.1),h.prefixes _ ha,?_⟩
    intro x
    obtain ⟨after,before⟩ := edge x
    have ia := strip_inv T D (le_trans (by decide) hn) h.selected (q:=41) ha
    refine ⟨before,h.prefixes _ ia _ (List.prefix_refl _),?_,?_⟩
    · rw [show x::A = [x]++A from rfl,FreeGroup.invRev_append]
      exact h.append _ ia (li x)
    · apply safe_core
      rw [T.ih7 k le_rfl]
      exact strip_inv T D (le_trans (by decide) hn) h.selected (q:=41) after

include h hn in
theorem chart_F (A : Wd m) (ha : A ∈ T.Can k) :
    (chart h hn).F A = f A := congrArg f (T.ih6 _ le_rfl _ ha)

include h hn in
theorem route (lower : 208 ≤ n) (eq : ∀ A, D.can A = ((chart h hn).eval A).val) :
    Route T D (chart h hn) 44 := by
  refine ⟨h.selected,eq,fun _ hA => safe_core hA,?_,?_,?_,?_,h.output,?_,?_⟩
  · intro Z
    exact (chart_F h hn _ (T.toTower.can_mem k le_rfl Z)).symm
  · intro G V Y Z b root pv len a b' ins
    rw [chart_F h hn _ a.1,chart_F h hn _ b'.1]
    exact congr_insert h hn (widen (p := 41) a (by decide)) (widen (p := 41) b' (by decide))
      ⟨G,V,Y,b,rfl,root,pv,len,ins⟩
  · intro A hA
    change Safe T D A at hA
    have e := (sound h hn (widen hA.1 (by decide))).1
    have ep : (setData T D).toTower.cls (k+1) A =
        (setData T D).toTower.cls (k+1) (T.can k A) :=
      QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _))
    exact e.trans ep.symm
  · intro q
    obtain ⟨A,ha,rfl⟩ := h.onto_core q
    have hb := strip_inv T D (by omega) h.selected (q := 41) ha
    refine ⟨A,chart_F h hn _ ha.1,h.prefixes _ ha,h.prefixes _ hb,?_⟩
    rw [chart_F h hn _ hb.1]
    exact h.inverse _ (widen (p := 41) ha (by decide))
  · intro A ha fit
    rw [chart_F h hn _ ha]
    exact h.small A ha fit
  · rintro A ha _ ⟨X,hX,U,hin,e⟩ ne
    obtain ⟨old,fit⟩ := h.output ⟨X,hX⟩
    obtain ⟨L,V,R,shape,fl,fv,fr⟩ := subshape T D (by omega) h.selected old hin fit
    obtain ⟨Z,hz,ze,nz⟩ := trim T D lower h.selected ha (e.trans shape) fl fv fr ne
    obtain ⟨B,hb,eB⟩ := h.onto_core (f Z)
    refine ⟨B,h.prefixes _ hb,?_,?_⟩
    · have ea := (sound h hn hz).1
      have eb := (sound h hn (A:=B) (widen (p := 41) hb (by decide))).1
      rw [eB] at eb
      exact ze.trans (ea.symm.trans eb)
    · rw [chart_F h hn _ hb.1,eB]
      exact (sound h hn hz).2.mp nz

theorem canonical (h : Data T D f) (hn : 208 ≤ n) (hs : Selection.UpTo T k)
    (eq : ∀ A, D.can A = ((chart h (le_trans (by decide) hn)).eval A).val) :
    Step.Canonical T D :=
  ((route h (le_trans (by decide) hn) hn eq).certify hn hs).canonical (by omega)

/-- Construct the new word map. The old field D.can is ignored. -/
noncomputable def install (h : Data T D f) (hn : 124 ≤ n) : RankData m :=
  {D with can := fun W => ((chart h hn).eval W).val}

theorem install_data (h : Data T D f) (hn : 124 ≤ n) :
    Data T (install h hn) f :=
  ⟨⟨h.selected,h.const,h.inverse,h.common,h.prefixes,h.append,h.right_rep,h.trajectory⟩,h.output,h.small⟩

/-- Criterion involving only the word choice, local paths, and the old tower. -/
theorem construct (h : Data T D f) (hn : 208 ≤ n) (hs : Selection.UpTo T k) :
    Step.Canonical T (install h (le_trans (by decide) hn)) :=
  canonical (install_data h (le_trans (by decide) hn)) hn hs (fun _ => rfl)

end Burnside253.Paths
