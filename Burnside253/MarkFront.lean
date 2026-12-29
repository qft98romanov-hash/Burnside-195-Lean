-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.MarkTables
import Burnside253.SweepEnd

/-! Front replacement and the representative at the right end (aal:end).
The geometric transfer of marks uses absolute positions. No closure
under inversion is needed for an arbitrary prefix replacement. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
open Descending (live site)
open Sweep (bound len)

variable {α : Type} {m n k i q : ℕ} {D : Roots (Fin m × Bool)}
  {A B P U V Z : Wd m} {u v : Mark (Fin m × Bool)} {f : Mark (Fin m × Bool) → Frame}

def Thin (D : Roots (Fin m × Bool)) (n : ℕ) (A : Wd m) : Prop :=
  ∀ u, (all D.family A).getLast? = some u → 2*u.width ≤ (n+20)*u.line.p

/-- Characterize the last mark by its start. -/
theorem last_iff {S : Family α} {w : List α} {u : Mark α} :
    (all S w).getLast? = some u ↔
      u ∈ all S w ∧ ∀ v ∈ all S w, v.start ≤ u.start := by
  have le (ne : all S w ≠ []) : ∀ v ∈ all S w, v.start ≤ ((all S w).getLast ne).start := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    rw [List.getLast_eq_getElem]
    rcases Nat.eq_or_lt_of_le (show j ≤ (all S w).length-1 by omega) with same|lt
    · subst j; exact le_rfl
    · exact (indexed hj _ lt).1.le
  constructor
  · intro e
    have ne : all S w ≠ [] := by intro nil; simp [nil] at e
    rw [← List.getLast_of_getLast?_eq_some e]
    exact ⟨List.getLast_mem ne,le ne⟩
  · rintro ⟨hu,top⟩
    have ne := List.ne_nil_of_mem hu
    have last := List.getLast_mem ne
    have eq := (mem_iff.mp last).start_inj (mem_iff.mp hu)
      (Nat.le_antisymm (top _ last) (le ne _ hu))
    rw [List.getLast?_eq_some_getLast ne,eq]

theorem reading_fit {x : Line (Fin m × Bool)} {s t : ℕ} (fit : Fits D.set q A)
    (cur : D.family.current x) (rd : Reads A x s t) :
    2*(t-s) ≤ q*x.p := by
  obtain ⟨a,ha,r,rfl⟩ := cur
  let W := (A.drop s).take (t-s)
  have size : W.length = t-s := by
    have := rd.bound
    unfold W; rw [List.length_take,List.length_drop];omega
  have sub : W <:+: A :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have frac : FracPower a W := by
    apply fracPower_of_letters (D.primitive _ ha).length_pos (ρ := r+s)
    intro j hj
    rw [size] at hj
    unfold W
    rw [List.getElem?_take_of_lt hj,List.getElem?_drop,rd.at_pos _ (by omega) (by omega),
      lineOf_pw,Nat.add_assoc]
  rw [← size]
  exact fit _ ha _ sub frac

theorem mark_fit (fit : Fits D.set q A) (hit : u ∈ all D.family A) :
    2*u.width ≤ q*u.line.p :=
  reading_fit fit (mem_iff.mp hit).current (mem_iff.mp hit).run.toReads

/-- At the common suffix, preserve each mark starting strictly after
the cut, including both blockers, its period and its length. -/
theorem copy_after (U : Wd m) (hu : u ∈ all D.family (V++P)) (gt : V.length < u.start) :
    ∃ v ∈ all D.family (U++P), U.length < v.start ∧
      v.start+V.length = u.start+U.length ∧ v.width = u.width ∧ v.line.p = u.line.p := by
  have gu := mem_iff.mp hu
  obtain ⟨y,cur,per,phase⟩ := D.translate gu.current V.length U.length
  let s := U.length + (u.start-V.length)
  let e := U.length + (u.stop-V.length)
  have l : s+V.length = u.start+U.length := by unfold s;omega
  have r : e+V.length = u.stop+U.length := by unfold e; have := gu.run.order; omega
  have same (j : ℕ) (lo : U.length ≤ j) :
      (U++P)[j]? = some (y.letter j) ↔
      (V++P)[V.length+(j-U.length)]? = some (u.line.letter (V.length+(j-U.length))) := by
    rw [List.getElem?_append_right lo,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,← phase,Nat.add_sub_of_le lo]
  have size := gu.long
  have total := gu.run.bound
  rw [List.length_append] at total
  have run : Run (U++P) y s e := by
    refine ⟨⟨by omega,by rw [List.length_append];omega,?_⟩,?_,?_⟩
    · intro j hj he
      exact (same _ (by omega)).mpr (gu.run.at_pos _ (by omega) (by omega))
    · intro j hj bad
      exact gu.run.left _ (by omega : V.length+(j-U.length)+1 = u.start)
        ((same j (by omega)).mp bad)
    · intro bad
      have h := (same e (by omega)).mp bad
      rw [show V.length+(e-U.length) = u.stop by omega] at h
      exact gu.run.right h
  have align : ∀ i, y.letter (s+i) = u.line.letter (u.start+i) := by
    intro i
    rw [show s+i = U.length + (u.start-V.length+i) by omega,phase]
    congr 1
    omega
  have hv : Good D.family (U++P) ⟨y,s,e⟩ := ⟨cur,run,
    (Line.rich_transfer (a:=e) (b:=u.stop) per align (by omega)).mpr gu.rich⟩
  exact ⟨_,mem_iff.mpr hv,by simp only;omega,l,by unfold Mark.width;simp only;omega,per⟩

/-- The start of every noninitial mark lies strictly inside the common
suffix. Only the length bound on the new prefix is needed. -/
theorem past_front (shortV : Fits D.set 20 V)
    (hu : u ∈ all D.family (V++P)) (hv : v ∈ all D.family (V++P))
    (lt : u.start < v.start) : V.length < v.start := by
  have gu := mem_iff.mp hu
  have gap := (gu.spacing (mem_iff.mp hv) lt).1
  have size := gu.long
  have pos := u.line.pos
  by_contra! bad
  have rd : Reads V u.line u.start (u.start+11*u.line.p) := by
    refine ⟨by omega,by omega,?_⟩
    intro j lo hi
    rw [← List.getElem?_append_left (l₂ := P) (by omega)]
    exact gu.run.at_pos _ lo (by omega)
  have := reading_fit shortV gu.current rd
  omega

/-- If the final mark lies beyond the cut it is still final in the
other word. Any later mark there would transfer back past it. -/
theorem copy_last (U : Wd m) (hv : (all D.family (V++P)).getLast? = some v)
    (gt : V.length < v.start) :
    ∃ u, (all D.family (U++P)).getLast? = some u ∧
      u.width = v.width ∧ u.line.p = v.line.p := by
  obtain ⟨mem,high⟩ := last_iff.mp hv
  obtain ⟨u,hu,l,eq,w,p⟩ := copy_after U mem gt
  refine ⟨u,last_iff.mpr ⟨hu,?_⟩,w,p⟩
  intro z hz
  by_contra! lt
  obtain ⟨z',hz',_,ez,_⟩ := copy_after V hz (by omega)
  have := high _ hz'
  omega

theorem head_last (hi : live (chain D A f) i) (last : i = (chain D A f).length) :
    (all D.family A).getLast? = some (head hi) := by
  apply last_iff.mpr
  refine ⟨head_mem hi,?_⟩
  intro v hv
  obtain ⟨j,hj,rfl⟩ := head_surj f hv
  rcases Nat.eq_or_lt_of_le (hj.2.trans last.ge) with e|lt
  · subst j;exact le_rfl
  · exact (head_order hj hi lt).1.le

theorem head_bound_iff (hi : live (chain D A f) i) :
    bound (chain D A f) n q (fun _ => false) i ↔
      2*(head hi).width ≤ (n+q)*(head hi).line.p := by
  unfold bound len
  rw [head_base hi,(head_site hi).1]
  norm_cast

theorem after_first (shortV : Fits D.set 20 V) (hi : live (chain D (V++P) f) i)
    (later : 1 < i) : V.length < (head hi).start := by
  have one : live (chain D (V++P) f) 1 := ⟨by omega,le_trans later.le hi.2⟩
  exact past_front shortV (head_mem one) (head_mem hi) (head_order one hi later).1

/-- Initial sweep data for replacing the prefix. The old prefix may
even be arbitrary, as the surviving marks keep both blockers. -/
theorem front_bounds (f : Mark (Fin m × Bool) → Frame) (shortV : Fits D.set 20 V)
    (fitB : Fits D.set (n+41) (U++P)) (thin : Thin D n (U++P)) :
    let C := chain D (V++P) f
    (∀ i, live C i → bound C n (if i = 1 then 61 else 41) (fun _ => false) i) ∧
    (∀ i, live C i → i = C.length → 2 ≤ C.length → bound C n 20 (fun _ => false) i) := by
  dsimp only
  constructor
  · intro i hi
    split
    · have full : Fits D.set (n+61) (V++P) :=
        (shortV.append (fitB.infix List.infix_append_right)).mono (by omega)
      exact (head_bound_iff (n := n) (q := 61) hi).mpr (mark_fit full (head_mem hi))
    · have next := after_first shortV hi (by have := hi.1;omega)
      obtain ⟨u,hu,_,_,wid,per⟩ := copy_after U (head_mem hi) next
      apply (head_bound_iff (n := n) (q := 41) hi).mpr
      rw [← wid,← per]
      exact mark_fit fitB hu
  · intro i hi last two
    have gt := after_first shortV hi (by omega)
    obtain ⟨u,hu,wid,per⟩ := copy_last U (head_last hi last) gt
    apply (head_bound_iff (n := n) (q := 20) hi).mpr
    rw [← wid,← per]
    exact thin u hu

theorem front_input (f : Mark (Fin m × Bool) → Frame) (base : B = U++P) (edit : Z = V++P)
    (shortV : Fits D.set 20 V) (fitB : Fits D.set (n+41) B) (thin : Thin D n B) :
    Sweep.LeftInput (chain D Z f) n (fun _ => false) := by
  subst B Z
  exact front_bounds f shortV fitB thin

/-- A long run starts no later than an image of length in [21,H+10].
In particular the image need not qualify as a mark of the new word. -/
def EndImage (D : Roots (Fin m × Bool)) (n : ℕ) (A : Wd m) : Prop :=
  ∀ x s e, D.family.current x → Run A x s e → s+95*x.p < e →
    ∃ y a b, D.family.current y ∧ Run A y a b ∧ s ≤ a ∧
      a+21*y.p ≤ b ∧ 2*(b-a) ≤ (n+20)*y.p

theorem EndImage.of_marks (mark : Line (Fin m × Bool) → ℕ → ℕ → Prop)
    (cover : ∀ x s e, D.family.current x → Run A x s e → s+95*x.p < e → mark x s e)
    (last : (∀ x s e, ¬ mark x s e) ∨
      ∃ y a b, D.family.current y ∧ Run A y a b ∧
        (∀ x s e, mark x s e → s ≤ a) ∧
        a+21*y.p ≤ b ∧ 2*(b-a) ≤ (n+20)*y.p) : EndImage D n A := by
  intro x s e hx run len
  have hit := cover x s e hx run len
  rcases last with nil | ⟨y,a,b,hy,ry,top,low,up⟩
  · exact (nil _ _ _ hit).elim
  · exact ⟨_,_,_,hy,ry,top _ _ _ hit,low,up⟩

/-- When the last image still qualifies as a 52-mark, the last actual
mark is small. It may be new, in which case the 95-period bound suffices. -/
theorem Thin.of_marks (hn : 170 ≤ n) (mark : Line (Fin m × Bool) → ℕ → ℕ → Prop)
    (cover : ∀ x s e, D.family.current x → Run A x s e → s+95*x.p < e → mark x s e)
    (last : (∀ x s e, ¬ mark x s e) ∨
      ∃ y a b, D.family.current y ∧ Run A y a b ∧
        (∀ x s e, mark x s e → s ≤ a) ∧
        a+52*y.p ≤ b ∧ 2*(b-a) ≤ (n+20)*y.p) : Thin D n A := by
  intro u hu
  obtain ⟨mem,top⟩ := last_iff.mp hu
  have gu := mem_iff.mp mem
  by_cases long : u.start+95*u.line.p < u.stop
  · have hit := cover _ _ _ gu.current gu.run long
    rcases last with nil | ⟨y,a,b,hy,ry,last',low,up⟩
    · exact (nil _ _ _ hit).elim
    · have gv : Good D.family A ⟨y,a,b⟩ := ⟨hy,ry,y.rich_of_long low⟩
      have eq := gu.start_inj gv (Nat.le_antisymm (last' _ _ _ hit) (top _ (mem_iff.mpr gv)))
      rw [eq]; exact up
  · have := Nat.mul_le_mul_right u.line.p (show 190 ≤ n+20 by omega)
    unfold Mark.width
    omega

theorem Thin.endImage (thin : Thin D n A) : EndImage D n A := by
  intro x s e hx run long
  have mem : Mark.mk x s e ∈ all D.family A := mem_iff.mpr ⟨hx,run,x.rich_of_long (by simp only;omega)⟩
  have ne := List.ne_nil_of_mem mem
  have last := List.getLast?_eq_some_getLast ne
  obtain ⟨hv,le⟩ := last_iff.mp last
  have gv := mem_iff.mp hv
  exact ⟨_,_,_,gv.current,gv.run,le _ mem,by have := gv.long;omega,thin _ last⟩

/-- Reuse the suffix argument at a shifted numerical cutoff. The
selected roots and the word stay fixed throughout. -/
theorem EndImage.post_fit (image : EndImage D n (P++U)) (hn : 170 ≤ n)
    (fit : Fits D.set (n+41) (P++U))
    (old : Fits D.set 20 U) (new : Fits D.set 20 V) :
    Fits D.set (n+41) (P++V) := by
  have last : Last D.family (n-42) (P++U) := by
    unfold Last
    rw [show n-42+62=n+20 by omega]
    exact image
  exact (replace_tail (by omega) last (fit.infix List.infix_append_left) old new).mono (by omega)

theorem Thin.post_fit (thin : Thin D n (P++U)) (hn : 170 ≤ n)
    (fit : Fits D.set (n+41) (P++U))
    (old : Fits D.set 20 U) (new : Fits D.set 20 V) :
    Fits D.set (n+41) (P++V) :=
  thin.endImage.post_fit hn fit old new

section Canonical
variable {T : TowerFull m n 10 0 (k : ℕ∞)} {E : RankData m}

theorem EndImage.post_core (hn : 170 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hB : Action.Core T E B) (image : EndImage (nextRoots T (by omega)) n B)
    (x : Fin m × Bool) : Action.Core T E (T.can k (B++[x])) := by
  obtain ⟨P,U,V,a,b,hu,hv⟩ := tails T E (by omega) sel hB.1 x
  refine ⟨T.toTower.can_mem _ le_rfl _,?_⟩
  have h := hB.2
  rw [a] at image h
  rw [b]
  rw [← nextRoots_eq T E (by omega) sel] at hu hv h ⊢
  exact image.post_fit hn h hu hv

theorem Thin.post_core (hn : 170 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hB : Action.Core T E B) (thin : Thin (nextRoots T (by omega)) n B)
    (x : Fin m × Bool) : Action.Core T E (T.can k (B++[x])) :=
  EndImage.post_core hn sel hB thin.endImage x

theorem Thin.pre_input (hn : 110 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hB : Action.Core T E B) (thin : Thin (nextRoots T (by omega)) n B)
    (y : Fin m × Bool) (f : Mark (Fin m × Bool) → Frame) :
    Sweep.LeftInput (chain (nextRoots T (by omega)) (T.can k (y::B)) f) n (fun _ => false) := by
  let z : Fin m × Bool := (y.1,!y.2)
  have hz : FreeGroup.invRev [z] = [y] := by
    change [(y.1,!(!y.2))] = [y]
    simp
  obtain ⟨P,U,V,a,b,_,hv⟩ := tails T E hn sel (T.invRev_mem_can le_rfl hB.1) z
  have l := congrArg FreeGroup.invRev a
  have r := congrArg FreeGroup.invRev b
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append] at l
  rw [← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_append,
    FreeGroup.invRev_invRev,hz] at r
  have fit := hB.2
  rw [← nextRoots_eq T E (by omega) sel] at hv fit
  exact front_input f l r (next_inv_fit T (by omega) hv) fit thin

end Canonical
end Burnside253.Marks
