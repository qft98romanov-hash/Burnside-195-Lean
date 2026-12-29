-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubSweep
import Burnside253.InvertTurn

/-! Guarded travel classes are canonical before the choice of a word. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {X Y Z U V : Wd m}

theorem empty (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 229 ≤ n) :
    Core T D [] := by
  constructor
  · have h := T.toTower.can_mem k le_rfl []
    rwa [T.toTower.can_nil (by omega) le_rfl] at h
  · intro a ha u hu _
    have := hu.length_le
    simp at this
    simp [this]

structure Reduction (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) where
  lower : 229 ≤ n
  selected : D.Rel = Selection.nextRel T k
  proj : Wd m → Wd m
  core : ∀ X, Core T D (proj X)
  path : ∀ X, Strip T D 83 X → LongPath T D X (proj X)

theorem exists_core (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 X) : ∃ Y, Core T D Y ∧ LongPath T D X Y := by
  obtain ⟨g⟩ := Track.build_all hn sel hx (fun _ _ _ => false)
  have hz : Strip T D 83 (g.w zero) := by rw [← g.base];exact hx
  obtain ⟨y,cy,p⟩ := g.sheet.sweep83 hz
  exact ⟨_,cy,Eq.mp (congrArg (fun z => LongPath T D z (g.w y)) g.base.symm) p⟩

noncomputable def reduce (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    Reduction T D := by
  classical
  have h (X : Wd m) : ∃ Y, Core T D Y ∧ (Strip T D 83 X → LongPath T D X Y) := by
    by_cases hx : Strip T D 83 X
    · obtain ⟨Y,hy,p⟩ := exists_core hn sel hx
      exact ⟨Y,hy,fun _ => p⟩
    · exact ⟨[],empty T D hn,fun a => (hx a).elim⟩
  exact ⟨hn,sel,fun X => (h X).choose,fun X => (h X).choose_spec.1,
    fun X => (h X).choose_spec.2⟩

theorem travel_path (path : Travel T D X Y) : Connected T D 83 X Y := by
  induction path with
  | rel _ _ e => exact .rel _ _ e.1
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem mirror_long (sel : D.Rel = Selection.nextRel T k) (hn : 229 ≤ n)
    (path : LongPath T D X Y) : LongPath T D (invRev X) (invRev Y) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih ⟨strip_inv T D (by omega) sel e.1,
      strip_inv T D (by omega) sel e.2.1,e.2.2.inv sel hn⟩

abbrev Point (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  {q : Set (Wd m) // ∃ X, Core T D X ∧ q = {Y | Travel T D X Y}}

theorem meeting (hx : Strip T D 83 X) (hu : Core T D U) (hv : Core T D V)
    (p : LongPath T D X U) (q : LongPath T D X V)
    (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k) : Travel T D U V := by
  obtain ⟨g⟩ := Track.build_all hn sel hx (fun _ _ _ => false)
  rw [g.base] at p q
  obtain ⟨u,rfl⟩ := g.sheet.follow p
  obtain ⟨v,rfl⟩ := g.sheet.follow q
  exact g.sheet.chart.connect sel (g.sheet.reads.core hu) (g.sheet.reads.core hv)

namespace Reduction
variable (r : Reduction T D)

def code (X : Wd m) : Point T D :=
  ⟨{Y | Travel T D (r.proj X) Y},_,r.core X,rfl⟩

theorem code_iff : r.code X = r.code Y ↔ Travel T D (r.proj X) (r.proj Y) := by
  constructor
  · intro eq
    have e : r.proj Y ∈ (r.code X).val := by
      rw [eq]
      exact Relation.EqvGen.refl _
    exact e
  · intro e
    apply Subtype.ext
    ext Z
    change Travel T D (r.proj X) Z ↔ Travel T D (r.proj Y) Z
    exact ⟨fun p => .trans _ _ _ (.symm _ _ e) p,fun p => .trans _ _ _ e p⟩

theorem retract (hx : Core T D X) : Travel T D (r.proj X) X :=
  meeting (widen (p:=41) hx (by decide)) (r.core X) hx
    (r.path X (widen (p:=41) hx (by decide))) .refl r.lower r.selected

theorem on_core (hx : Core T D X) (hy : Core T D Y) :
    r.code X = r.code Y ↔ Travel T D X Y := by
  rw [r.code_iff]
  exact ⟨fun p => .trans _ _ _ (.symm _ _ (r.retract hx)) (.trans _ _ _ p (r.retract hy)),
    fun p => .trans _ _ _ (r.retract hx) (.trans _ _ _ p (.symm _ _ (r.retract hy)))⟩

theorem onto (q : Point T D) : ∃ X, Core T D X ∧ r.code X = q := by
  obtain ⟨Q,X,hx,rfl⟩ := q
  refine ⟨X,hx,?_⟩
  apply Subtype.ext
  ext Z
  change Travel T D (r.proj X) Z ↔ Travel T D X Z
  exact ⟨fun p => .trans _ _ _ (.symm _ _ (r.retract hx)) p,
    fun p => .trans _ _ _ (r.retract hx) p⟩

theorem long (hx : Strip T D 83 X) (hy : Strip T D 83 Y)
    (p : ChartWords.LongTurn T D X Y) : r.code X = r.code Y := by
  have q : LongPath T D X Y :=
    .single ⟨widen hx (by decide),widen hy (by decide),p⟩
  exact r.code_iff.mpr (meeting hx (r.core _) (r.core _) (r.path _ hx)
    (Relation.ReflTransGen.trans q (r.path _ hy)) r.lower r.selected)

theorem insert20 (hx : Strip T D 83 X) (hy : Strip T D 83 Y)
    (a : Insertion T 20 X Y) : r.code X = r.code Y := by
  have hn := r.lower
  obtain ⟨L,U,R,b,S,eq,rt,occ,pow,len,out⟩ :=
    realize r.selected (by omega) (by omega) hx a
  have := Nat.mul_le_mul_right b.length (show 191 ≤ n-20 by omega)
  have := rt.prim.length_pos
  exact r.long hx hy ⟨L,U,R,b,S,eq,rt,occ,pow,by omega,out⟩

theorem move (e : Move T D 83 X Y) : r.code X = r.code Y := by
  have hn := r.lower
  rcases orient r.selected (by omega) (by omega) e.1 e.2.2 with a|a
  · exact r.insert20 e.1 e.2.1 a
  · exact (r.insert20 e.2.1 e.1 a).symm

theorem same (p : Connected T D 83 X Y) : r.code X = r.code Y := by
  induction p with
  | rel _ _ e => exact r.move e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem insert41 (hx : Strip T D 83 X) (hy : Strip T D 83 Y)
    (a : Insertion T 41 X Y) : r.code X = r.code Y := by
  have hn := r.lower
  obtain ⟨L,U,R,b,S,eq,rt,occ,pow,len,out⟩ :=
    realize r.selected (by omega) (by omega) hx a
  apply r.move
  have := Nat.mul_le_mul_right b.length (show 22 ≤ n-41 by omega)
  exact ⟨hx,hy,L,U,R,b,S,eq,rt,occ,pow,by rw [show n-(n-22)=22 by omega];omega,out⟩

theorem inv_proj (hx : Strip T D 83 X) : r.code (invRev X) = r.code (invRev (r.proj X)) := by
  have hn := r.lower
  have a := strip_inv T D (by omega) r.selected hx
  have b : Core T D (invRev (r.proj X)) :=
    strip_inv T D (by omega) r.selected (q:=41) (r.core X)
  apply r.code_iff.mpr
  exact .trans _ _ _ (meeting a (r.core _) b (r.path _ a)
    (mirror_long r.selected hn (r.path _ hx)) hn r.selected) (.symm _ _ (r.retract b))

theorem inverse (hx : Strip T D 83 X) (hy : Strip T D 83 Y) (eq : r.code X = r.code Y) :
    r.code (invRev X) = r.code (invRev Y) :=
  (r.inv_proj hx).trans ((r.same ((travel_path (r.code_iff.mp eq)).inv r.selected
    (le_trans (by decide) r.lower))).trans (r.inv_proj hy).symm)

end Reduction
end Burnside253.Paths.Hub
