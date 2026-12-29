-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerChain
import Burnside253.HubPoint

/-! Sweep from offset 83 to 41 at exponent 227. All its long turns
lift to every other family containing the source. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State)
open Sweep (Width Flip)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {hn : 227 ≤ n}

namespace Sheet227
variable {x : State}

theorem closure125 (h : Sheet227 T D A w s hn) {Y : Wd m} (hx : Strip T D 125 (w x))
    (turn : ChartWords.LongTurn T D (w x) Y) : ∃ y, w y = Y := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := turn
  obtain ⟨z,⟨hit,l,r,p⟩,_⟩ := Marks.of_maxOcc (nextRoots_ctx T D (by omega) h.selected)
    eq occ ((at_root h.selected (by omega)).mpr root)
    ⟨n,(show U <+: _ from ⟨S,pow⟩).isInfix⟩ (by omega)
  have wd : z.width = U.length := by unfold Marks.Mark.width;omega
  obtain ⟨i,hi,st,_,le⟩ := h.cover x z hit (by omega)
  obtain ⟨L',U',R',a',S',eq',st',_,le',rt',_,pow',out'⟩ :=
    h.turn_at ((h.reads.width hx).mono (by omega)) hi
  have same := eq.symm.trans eq'
  rw [List.append_assoc,List.append_assoc] at same
  obtain ⟨rfl,tail⟩ := List.append_inj same (by omega)
  obtain ⟨rfl,rfl⟩ := List.append_inj tail (by omega)
  have ra := coincident root rt' ⟨S,pow⟩ ⟨S',pow'⟩ (by omega)
  subst a'
  have rs := List.append_cancel_left (pow.trans pow'.symm)
  subst S'
  exact ⟨_,out'.symm.trans out⟩

theorem source125 (h : Sheet227 T D A w s hn) {y : State}
    (hx : Width A n 125 x) (f : Flip A 190 x y) : ChartWords.LongTurn T D (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := f
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at (hx.mono (by omega)) hi
  rw [u,per] at big
  exact ⟨L,U,R,a,S,eq,root,occ,pow,by omega,out⟩

/-- Lift the entire path without specifying any alignment of indices
between the sheet running the sweep and the sheet following it. -/
theorem follow (h : Sheet227 T D A w s hn) {Y : Wd m}
    (path : LongPath T D (w x) Y) : ∃ y, w y = Y := by
  induction path with
  | refl => exact ⟨x,rfl⟩
  | tail _ e ih =>
    obtain ⟨y,hy⟩ := ih
    rw [← hy] at e
    exact h.closure125 e.1 e.2.2

theorem sweep83 (h : Sheet227 T D A w s hn) (hx : Strip T D 83 (w x)) :
    ∃ y, Core T D (w y) ∧ LongPath T D (w x) (w y) := by
  obtain ⟨y,hy,path⟩ := Sweep.core_keep_width h.good (by omega) (by decide) (h.reads.width hx)
  refine ⟨y,h.fit y 41 le_rfl hy,?_⟩
  clear hy
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail ih ⟨h.fit _ 125 (by decide) e.1,h.fit _ 125 (by decide) e.2.1,
      h.source125 e.1 e.2.2⟩

end Sheet227

theorem LongPath.connected227 {X Y : Wd m} (hn : 227 ≤ n) (p : LongPath T D X Y) :
    Connected T D (n-40) X Y := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih =>
    obtain ⟨u,v,L,U,R,a,S,eq,root,occ,pow,big,out⟩ := e
    refine .trans _ _ _ ih (.rel _ _ ⟨widen u (by omega),widen v (by omega),
      L,U,R,a,S,eq,root,occ,pow,?_,out⟩)
    rw [show n-(n-22)=22 by omega]
    omega

end Burnside253.Paths
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k c q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y : Wd m}

private theorem invert_data {L U R a S : Wd m} (sel : D.Rel = Selection.nextRel T k)
    (hn : 1 ≤ n) (eq : X = L++U++R) (root : Selection.Root T k a)
    (maximal : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (pow : U++S = (List.replicate n a).flatten)
    (out : T.can k (L++invRev S++R) = Y) :
    ∃ b : Wd m, invRev X = invRev R++invRev U++invRev L ∧ Selection.Root T k b ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc (invRev R) (invRev U) (invRev L) ∧
      invRev U++invRev S = (List.replicate n b).flatten ∧ b.length = a.length ∧
      T.can k (invRev R++invRev (invRev S)++invRev L) = invRev Y := by
  have ri := root.inverse le_rfl
  refine ⟨(invRev a).rotate S.length,?_,ri.rotate hn le_rfl _,reverse_occ hn sel maximal,
    ?_,by rw [List.length_rotate,FreeGroup.invRev_length],?_⟩
  · rw [eq,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  · rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← pow,FreeGroup.invRev_append,
      ← FreeGroup.invRev_length (L₁:=S),List.rotate_append_length_eq]
  · rw [← out,← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_append,
      List.append_assoc]

theorem ChartWords.LongTurn.inv227 {X Y : Wd m} (h : ChartWords.LongTurn T D X Y)
    (sel : D.Rel = Selection.nextRel T k) (hn : 227 ≤ n) :
    ChartWords.LongTurn T D (invRev X) (invRev Y) := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := h
  obtain ⟨b,e,rb,rev,p,size,o⟩ := invert_data sel (by omega) eq root occ pow out
  exact ⟨_,_,_,b,_,e,rb,rev,p,by rw [size,FreeGroup.invRev_length];exact big,o⟩

end Burnside253.Paths

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {X Y Z U V : Wd m}

theorem empty227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 227 ≤ n) :
    Core T D [] := by
  constructor
  · have h := T.toTower.can_mem k le_rfl []
    rwa [T.toTower.can_nil (by omega) le_rfl] at h
  · intro a ha u hu _
    have := hu.length_le
    simp at this
    simp [this]

structure Reduction227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) where
  lower : 227 ≤ n
  selected : D.Rel = Selection.nextRel T k
  proj : Wd m → Wd m
  core : ∀ X, Core T D (proj X)
  path : ∀ X, Strip T D 83 X → LongPath T D X (proj X)

theorem exists_core227 (hn : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 X) : ∃ Y, Core T D Y ∧ LongPath T D X Y := by
  obtain ⟨g⟩ := Track.build_all227 hn sel hx (fun _ _ _ => false)
  have hz : Strip T D 83 (g.w zero) := by rw [← g.base];exact hx
  obtain ⟨y,cy,p⟩ := g.sheet.sweep83 hz
  exact ⟨_,cy,Eq.mp (congrArg (fun z => LongPath T D z (g.w y)) g.base.symm) p⟩

noncomputable def reduce227 (hn : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    Reduction227 T D := by
  classical
  have h (X : Wd m) : ∃ Y, Core T D Y ∧ (Strip T D 83 X → LongPath T D X Y) := by
    by_cases hx : Strip T D 83 X
    · obtain ⟨Y,hy,p⟩ := exists_core227 hn sel hx
      exact ⟨Y,hy,fun _ => p⟩
    · exact ⟨[],empty227 T D hn,fun a => (hx a).elim⟩
  exact ⟨hn,sel,fun X => (h X).choose,fun X => (h X).choose_spec.1,
    fun X => (h X).choose_spec.2⟩

theorem mirror_long227 (sel : D.Rel = Selection.nextRel T k) (hn : 227 ≤ n)
    (path : LongPath T D X Y) : LongPath T D (invRev X) (invRev Y) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih ⟨strip_inv T D (by omega) sel e.1,
      strip_inv T D (by omega) sel e.2.1,e.2.2.inv227 sel hn⟩

theorem meeting227 (hx : Strip T D 83 X) (hu : Core T D U) (hv : Core T D V)
    (p : LongPath T D X U) (q : LongPath T D X V)
    (hn : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k) : Travel T D U V := by
  obtain ⟨g⟩ := Track.build_all227 hn sel hx (fun _ _ _ => false)
  rw [g.base] at p q
  obtain ⟨u,rfl⟩ := g.sheet.follow p
  obtain ⟨v,rfl⟩ := g.sheet.follow q
  exact g.sheet.connect sel (g.sheet.reads.core hu) (g.sheet.reads.core hv)

namespace Reduction227
variable (r : Reduction227 T D)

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
  meeting227 (widen (p:=41) hx (by decide)) (r.core X) hx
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
  exact r.code_iff.mpr (meeting227 hx (r.core _) (r.core _) (r.path _ hx)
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
  exact .trans _ _ _ (meeting227 a (r.core _) b (r.path _ a)
    (mirror_long227 r.selected hn (r.path _ hx)) hn r.selected) (.symm _ _ (r.retract b))

theorem inverse (hx : Strip T D 83 X) (hy : Strip T D 83 Y) (eq : r.code X = r.code Y) :
    r.code (invRev X) = r.code (invRev Y) :=
  (r.inv_proj hx).trans ((r.same ((travel_path (r.code_iff.mp eq)).inv r.selected
    (le_trans (by decide) r.lower))).trans (r.inv_proj hy).symm)

end Reduction227
end Burnside253.Paths.Hub
