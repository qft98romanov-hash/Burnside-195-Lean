-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Atlas
import Burnside253.SweepEnd
import Burnside253.MarkFront

/-! Choosing a representative with a bounded final mark and controlling
both one-letter products. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {hn : 229 ≤ n} {X Z P U V : Wd m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {x y : State}

namespace Sheet
theorem travel62 (h : Sheet T D A w s hn)
    (path : Relation.EqvGen (Sweep.Edge A 22 (Guard A n 62)) x y) :
    Travel T D (w x) (w y) := by
  induction path with
  | rel a b e =>
    exact .rel _ _ (link_of_last (by omega) h.selected
      ⟨h.fit a 83 (by decide) e.1.1,h.fit b 83 (by decide) e.2.1.1,
        h.chart.turn _ _ (e.1.1.mono (by omega)) e.2.2⟩
      (h.last a e.1) (h.last b e.2.1))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem safe_left (h : Sheet T D A w s hn) (e : T.can k Z = w x)
    (inpt : Sweep.LeftInput A n x) : Safe T D Z := by
  obtain ⟨y,b,path⟩ := Sweep.extend_left h.good (by omega) inpt
  unfold Safe
  rw [e]
  refine ⟨h.fit x 61 (by decide) ?_,_,h.fit y 41 (by decide) b,h.travel62 path⟩
  intro j hj
  exact (inpt.1 j hj).mono (by split <;> decide)

theorem thin (h : Sheet T D A w s hn)
    (last : ∀ i, live A i → i = A.length →
      52 * (site A i true).p ≤ len A x i ∧ bound A n 20 x i) :
    Marks.Thin (nextRoots T (by omega)) n (w x) := by
  intro u hit
  obtain ⟨hu,endmost⟩ := Marks.last_iff.mp hit
  by_cases lg : 95*u.line.p < u.width
  · obtain ⟨i,hi,st,_,_⟩ := h.cover x u hu lg
    have hl : live A A.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
    obtain ⟨big,sm⟩ := last _ hl rfl
    obtain ⟨L,U,R,a,eq,l,p,su,root,occ,fr,_⟩ := h.locate x hl
    rw [p,su] at big
    obtain ⟨v,⟨hv,left,right,period⟩,_⟩ :=
      Marks.of_maxOcc (nextRoots_ctx T D (by omega) h.selected) eq occ
        ((at_root h.selected (by omega)).mpr root) fr (by exact_mod_cast big)
    have le := endmost v hv
    have ord := h.order x i hi
    have same := (Marks.mem_iff.mp hu).start_inj (Marks.mem_iff.mp hv) (by omega)
    subst v
    unfold bound at sm
    rw [p,su] at sm
    have width : u.width = U.length := by unfold Marks.Mark.width;omega
    rw [width,period]
    exact_mod_cast sm
  · have := Nat.mul_le_mul_right u.line.p (show 190 ≤ n+20 by omega)
    omega
end Sheet

namespace Atlas
theorem thin_rep (h : Atlas T D f hn) (q : D.Can) :
    ∃ X, Core T D X ∧ f X = q ∧ Marks.Thin (nextRoots T (by omega)) n X := by
  obtain ⟨B,hb,eq⟩ := h.core q
  obtain ⟨F,w,s,g,e,b⟩ := h.build B (widen (p:=41) hb (by decide))
  have co : Core T D (w zero) := e ▸ hb
  by_cases thin : Marks.Thin (nextRoots T (by omega)) n B
  · exact ⟨B,hb,eq,thin⟩
  have wide (i : ℕ) (hi : live (Marks.chain (nextRoots T (by omega)) B F) i)
      (endpt : i = (Marks.chain (nextRoots T (by omega)) B F).length) :
      52 * (site (Marks.chain (nextRoots T (by omega)) B F) i true).p ≤
        len (Marks.chain (nextRoots T (by omega)) B F) zero i := by
    simp only [len,zero,Marks.head_base hi,(Marks.head_site hi).1]
    by_contra! bad
    apply thin
    intro u hu
    obtain ⟨mem,top⟩ := Marks.last_iff.mp hu
    obtain ⟨j,hj,rfl⟩ := Marks.head_surj F mem
    have hji := hj.2
    have ji : j = i := by
      by_contra ne
      exact (Marks.head_order hj hi (by omega)).1.not_ge (top _ (Marks.head_mem hi))
    subst j
    have b : (Marks.head hi).width < 52*(Marks.head hi).line.p := by exact_mod_cast bad
    have := Nat.mul_le_mul_right (Marks.head hi).line.p (show 104 ≤ n+20 by omega)
    omega
  obtain ⟨y,hy,last,_⟩ := Sweep.right_rep_marked g.good (by omega) (g.reads.core co)
    wide
  have cy : Core T D (w y) := g.fit y 41 le_rfl hy
  refine ⟨_,cy,Eq.trans ?_ eq,g.thin last⟩
  apply Subtype.ext
  exact (b y (widen (p:=41) cy (by decide))).trans ((b zero (widen (p:=41) co (by decide))).symm.trans
    (congrArg (fun z => (f z).val) e.symm))

theorem pre_strip (h : Atlas T D f hn) (hx : Core T D X) (x : Fin m × Bool) :
    Strip T D 61 (T.can k (x::X)) := by
  let y : Fin m × Bool := (x.1,!x.2)
  have hy : FreeGroup.invRev [y] = [x] := by
    change [(x.1,!(!x.2))] = [x];simp
  have co : Core T D (FreeGroup.invRev X) := strip_inv T D (by omega) h.selected (q:=41) hx
  have b := strip_inv T D (by omega) h.selected (h.append co y).1
  rw [← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_invRev,hy] at b
  exact b

theorem right_rep (h : Atlas T D f hn) (q : D.Can) :
    ∃ B, Core T D B ∧ f B = q ∧
      ∀ x : Fin m × Bool, Core T D (T.can k (B++[x])) ∧ Safe T D (x::B) := by
  obtain ⟨B,hb,eq,thin⟩ := h.thin_rep q
  refine ⟨B,hb,eq,fun x => ⟨thin.post_core (by omega) h.selected hb x,?_⟩⟩
  obtain ⟨F,w,s,g,e,_⟩ := h.build _ (widen (h.pre_strip hb x) (by decide))
  exact g.safe_left e (thin.pre_input (by omega) h.selected hb x F)

theorem laws (h : Atlas T D f hn) : Laws T D f :=
  ⟨h.selected,h.const,h.inverse,fun _ _ => h.common,fun _ hx _ => h.prefixes hx,
   fun _ => h.append,h.right_rep,fun _ => h.trajectory⟩

theorem data (h : Atlas T D f hn) : Data T D f := h.tables.data (by omega) h.laws

end Atlas
end Burnside253.Paths
