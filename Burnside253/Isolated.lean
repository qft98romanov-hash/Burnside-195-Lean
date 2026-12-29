-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Representative

/-! Isolated marks. No assumption on the behaviour of fresh marks
is required for a word with at most one input mark. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain State live site)
open Sweep (len)
open Marks (chain Frame)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a L U R S X G Y : Wd m} {F : Roots (Fin m × Bool)}
    {u : Marks.Mark (Fin m × Bool)}

/-- A distinct long mark has to reach into a flank, outside the
maximal corresponding reading. Both flanks here allow 63 periods. -/
theorem central (left : Fits F.set 126 X) (right : Fits F.set 126 Y)
    {y : Line (Fin m × Bool)} (cy : F.family.current y)
    (run : Run (X++G++Y) y X.length (X.length+G.length))
    (size : 11*y.p ≤ G.length)
    (hu : u ∈ Marks.all F.family (X++G++Y)) (long : 74*u.line.p ≤ u.width) :
    u.start = X.length ∧ u.width = G.length ∧ u.line.p = y.p := by
  have h := Marks.mem_iff.mp hu
  have hp := u.line.pos
  have hq := y.pos
  have big := h.long
  have tail := tail_bound_at (d:=63) (P:=X++G) right _ _ _ h.current h.run
  rw [List.length_append] at tail
  have pre : X.length ≤ u.start+63*u.line.p ∨ u.stop ≤ u.start+63*u.line.p := by
    by_cases e : u.start ≤ X.length
    · have rd : Reads X u.line u.start (min X.length u.stop) := by
        refine ⟨by have := h.run.order;omega,by omega,?_⟩
        intro i l r
        have z := h.run.at_pos i l (by omega)
        rw [List.append_assoc,List.getElem?_append_left (show i < X.length by omega)] at z
        exact z
      have := Marks.reading_fit left h.current rd
      omega
    · omega
  unfold Marks.Mark.width at long ⊢
  rcases le_total X.length u.start with st|st
  · by_cases e : u.stop ≤ X.length+G.length
    · obtain ⟨eq,l,r⟩ := no_cover h.current cy h.run run.toReads (by omega)
        (by omega) st e (by intro;omega)
      exact ⟨l.symm,by omega,by rw [eq]⟩
    · by_cases lt : X.length < u.start
      · have := (run.ordered_overlap h.run cy h.current lt (by omega)).2.1
        omega
      · have := no_cover cy h.current run h.run.toReads (by omega)
          (by omega) (by omega) (by omega) (by intro;omega)
        omega
  · by_cases e : X.length+G.length ≤ u.stop
    · obtain ⟨eq,l,r⟩ := no_cover cy h.current run h.run.toReads (by omega)
        (by omega) st e (by intro;omega)
      exact ⟨l,by omega,by rw [eq]⟩
    · by_cases lt : u.start < X.length
      · have := (h.run.ordered_overlap run h.current cy lt (by omega)).1
        omega
      · have := no_cover h.current cy h.run run.toReads (by omega)
          (by omega) (by omega) (by omega) (by intro;omega)
        omega

theorem alone (eq : Marks.all F.family (L++U++R) = [u]) (st : u.start = L.length)
    (sp : u.stop = L.length+U.length) :
    Fits F.set 106 L ∧ Fits F.set 106 R := by
  constructor
  · intro b hb V sub fr
    by_contra! bad
    obtain ⟨P,Q,e⟩ := sub
    have full : L++U++R = P++V++(Q++U++R) := by rw [← e];simp [List.append_assoc]
    obtain ⟨v,hv,_,le,_⟩ := Marks.cover hb fr full (by omega)
    rw [eq,List.mem_singleton] at hv
    subst v
    have p := congrArg List.length e
    simp only [List.length_append] at p
    omega
  · intro b hb V sub fr
    by_contra! bad
    obtain ⟨P,Q,e⟩ := sub
    have full : L++U++R = (L++U++P)++V++Q := by rw [← e];simp [List.append_assoc]
    obtain ⟨v,hv,_,_,le,_⟩ := Marks.cover hb fr full (by omega)
    rw [eq,List.mem_singleton] at hv
    subst v
    simp only [List.length_append] at le
    omega

theorem Ready.flanks (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    {q : ℕ} (left : Fits (nextRoots T h.pos).set q L)
    (right : Fits (nextRoots T h.pos).set q R) :
    Fits (nextRoots T h.pos).set (q+20) X ∧ Fits (nextRoots T h.pos).set (q+20) Y := by
  obtain ⟨_,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,_⟩ := g
  have ax := selected_axioms h.pos sel
  have short {Z} (hz : ((setData T D).toTower.ctxS (k+1) 10).Side Z) :
      Fits (nextRoots T h.pos).set 20 Z := by
    rw [nextRoots_ctx T D h.pos sel]
    intro b hb W sub fr
    have := ax.runs hz hb fr sub
    change W.length < 10*b.length at this
    omega
  have ld := short ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := short ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have l : Fits (nextRoots T h.pos).set q L' :=
    left.infix ⟨[],d₁,by simp [cut.hL]⟩
  have r : Fits (nextRoots T h.pos).set q R' :=
    right.infix ⟨e₂,[],by simp [cut.hR]⟩
  exact ⟨(l.append ld).infix ⟨[],P,by rw [List.nil_append,hp]⟩,
    ((re.append r).infix ⟨Q,[],by rw [List.append_nil,hq]⟩).mono (by omega)⟩

theorem Ready.central (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    (left : Fits (nextRoots T h.pos).set 106 L)
    (right : Fits (nextRoots T h.pos).set 106 R)
    (hu : u ∈ Marks.all (nextRoots T h.pos).family (X++G++Y)) (long : 74*u.line.p ≤ u.width) :
    u.start = X.length ∧ u.width = G.length ∧ u.line.p = a.length := by
  have e := nextRoots_ctx T D h.pos sel
  obtain ⟨_,_,big,fg⟩ := h.cost sel g
  obtain ⟨y,cy,per,run⟩ := run_of_maxOcc e g.1
    ((at_root sel h.pos).mpr (h.root.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at per
  have sides := h.flanks sel g left right
  obtain ⟨s,b,p⟩ := Paths.central sides.1 sides.2 cy run (by omega) hu long
  exact ⟨s,b,p.trans per⟩

namespace Single
def frame (M : ℕ) (v : Marks.Mark (Fin m × Bool)) : Frame :=
  ⟨0,-(M:ℤ),fun _ => 0,fun b => if b then -(M:ℤ) else (v.width:ℤ),fun _ _ => false,false,fun _ _ _ => false⟩

theorem frame_value (M : ℕ) (v : Marks.Mark (Fin m × Bool)) (l b r : Bool) :
    (frame M v).F v l b r = if b then (M:ℤ) else v.width := by
  cases l <;> cases b <;> cases r <;> simp [frame,Marks.Frame.F,Marks.Frame.left,Marks.Frame.right]

def words (A B : Wd m) (x : State) : Wd m := if x 1 then B else A
def starts (i j : ℕ) (x : State) (_ : ℕ) : ℕ := if x 1 then j else i

variable (M : ℕ)
theorem live_iff {i : ℕ} :
    live [(frame M u).cell u] i ↔ i = 1 := by
  simp only [live,List.length_cons,List.length_nil];omega

theorem cell (d l b r : Bool) :
    (site [(frame M u).cell u] 1 d).F l b r = if b then (M:ℤ) else u.width := by
  have he : Descending.entry [(frame M u).cell u] 1 = (frame M u).cell u := by
    rw [Descending.entry,dite_eq_left ((live_iff M).mpr rfl)]
    rfl
  unfold Descending.site
  rw [he]
  cases d
  · exact frame_value _ _ r b l
  · exact frame_value _ _ l b r

theorem period : (site [(frame M u).cell u] 1 true).p = u.line.p := by
  unfold Descending.site
  simp only [Descending.entry,dite_eq_left ((live_iff (u:=u) M).mpr rfl)]
  rfl

theorem sheet (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 (L++U++R))
    (one : Marks.all (nextRoots T (by omega)).family (L++U++R) = [u])
    (st : u.start = L.length) (sp : u.stop = L.length+U.length) (per : u.line.p = a.length)
    (h : Ready T D L U R a S) (g : Corresponds T D L R S X G Y) :
    Sheet T D [(frame G.length u).cell u] (words (L++U++R) (X++G++Y))
      (starts L.length X.length) hn := by
  have wid : u.width = U.length := by unfold Marks.Mark.width;omega
  have sides := alone one st sp
  have hit : u ∈ Marks.all (nextRoots T (by omega)).family (L++U++R) := by rw [one];simp
  refine ⟨sel,hx,?_,?_,?_,?_,(by intro i hi;obtain rfl := (live_iff _).mp hi; intro e;cases e),?_,?_,?_⟩
  · intro i hi
    obtain rfl := (live_iff _).mp hi
    rw [period,len,cell]
    exact_mod_cast (Marks.mem_iff.mp hit).bounds.2.2
  · intro x y e
    unfold words;rw [e 1 ((live_iff _).mpr rfl)]
  · intro x i hi
    obtain rfl := (live_iff _).mp hi
    refine ⟨L,U,R,a,S,X,G,Y,h,g,(period _).trans per,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [words,starts,len,cell,wid]
  · intro i hi d l b r r'
    obtain rfl := (live_iff _).mp hi
    exact Or.inl ((cell _ _ _ _ _).trans (cell _ _ _ _ _).symm)
  · intro i hi d _ l b
    obtain rfl := (live_iff _).mp hi
    exact (cell _ _ _ _ _).trans (cell _ _ _ _ _).symm
  · intro x i _
    exact le_rfl
  · intro x v hv long
    refine ⟨1,(live_iff _).mpr rfl,?_⟩
    rw [period,len,cell]
    unfold words at hv
    unfold starts
    cases b : x 1
    · simp only [b,Bool.false_eq_true,↓reduceIte,one,List.mem_singleton] at hv
      subst v
      simp [st]
    · simp only [b,↓reduceIte] at hv
      obtain ⟨l,w,p⟩ := h.central sel g sides.1 sides.2 hv (by omega)
      simp [l,w,p,per]
end Single

/-- The selected mark itself always supplies the complete input for
the two-triangle construction. -/
theorem ready_of_mark {W : Wd m} (hn : 146 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (hit : u ∈ Marks.selected T (by omega) W) :
    ∃ L U R a S, W = L++U++R ∧ u.start = L.length ∧ u.stop = L.length+U.length ∧
      u.line.p = a.length ∧ Ready T D L U R a S := by
  obtain ⟨L,U,R,a,eq,st,sp,_,ha,per,fr,hm,big⟩ :=
    Marks.literal (nextRoots_ctx T D (by omega) sel) hit
  have rt := (at_root sel (by omega)).mp ha
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot rt.prim.length_pos fr
  have bound := hx.2 a (by rw [← rt_eq T D];exact ha) U ⟨L,R,eq.symm⟩ fr
  rw [Nat.add_mul] at bound
  have aux := Nat.mul_le_mul_right a.length hn
  have p : U <+: (List.replicate n (a.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate]
    omega
  obtain ⟨S,h⟩ := p
  refine ⟨L,U,R,_,S,eq,st.symm,sp.symm,?_,
    ⟨by rw [← eq];exact hx.1,rt.rotate (by omega) le_rfl j,hm,h,?_,?_⟩⟩ <;>
    rw [List.length_rotate] <;> omega

theorem empty_sheet {W : Wd m} (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (nil : Marks.selected T (by omega) W = []) :
    Sheet T D [] (fun _ => W) (fun _ _ => 0) hn := by
  have empty : ∀ j, ¬live [] j := by simp [live]; omega
  refine ⟨sel,hx,fun j a => (empty j a).elim,fun _ _ _ => rfl,fun _ j a => (empty j a).elim,
    fun j a => (empty j a).elim,fun j a => (empty j a).elim,fun j a => (empty j a).elim,fun _ _ _ => le_rfl,?_⟩
  intro x v hit
  unfold Marks.selected at nil
  rw [nil] at hit;contradiction

/-- No geometric hypothesis on the family. This constructs its
two states or the unique state directly from the word. -/
theorem isolated {W : Wd m} (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (small : (Marks.selected T (by omega) W).length ≤ 1) :
    ∃ (f : Marks.Mark (Fin m × Bool) → Frame), ∃ w s,
      Sheet T D (chain (nextRoots T (by omega)) W f) w s hn ∧ W = w zero := by
  unfold Marks.selected at small
  cases eq : Marks.all (nextRoots T (by omega)).family W with
  | nil =>
    refine ⟨Single.frame 0,fun _ => W,fun _ _ => 0,?_,rfl⟩
    rw [chain,eq,List.map_nil]
    exact empty_sheet hn sel hx eq
  | cons v c =>
    rw [eq,List.length_cons] at small
    have ec : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst c
    have hit : v ∈ Marks.selected T (by omega) W := by unfold Marks.selected;rw [eq];simp
    obtain ⟨L,U,R,a,S,rfl,st,sp,p,h⟩ := ready_of_mark (by omega) sel hx hit
    obtain ⟨X,G,Y,g⟩ := h.exists_corresponding sel
    refine ⟨Single.frame G.length,Single.words (L++U++R) (X++G++Y),
      Single.starts L.length X.length,?_,rfl⟩
    rw [chain,eq,List.map_cons,List.map_nil]
    exact Single.sheet hn sel hx eq st sp p h g

theorem isolated_output {W : Wd m} (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (small : (Marks.selected T (by omega) W).length ≤ 1) :
    ∃ B, Orbit T D hn W B ∧ Strip T D 44 B ∧ Connected T D (n-40) W B := by
  obtain ⟨_,_,_,g,e⟩ := isolated hn sel hx small
  refine ⟨_,⟨_,_,_,g,e,rfl⟩,⟨g.can _,g.models.output (by omega)⟩,?_⟩
  conv => lhs; rw [e]
  exact g.trajectory

end Burnside253.Paths
