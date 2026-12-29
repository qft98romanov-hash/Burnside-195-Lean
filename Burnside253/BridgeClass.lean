-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgePost
import Burnside253.BridgeAction
import Burnside253.MarkFront

/-! Equality in the new quotient, tested on the partial chart
of words with a central bound and two bounded corrections. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {hn : 195 ≤ n} {X Z P U V : Wd m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {x y : State}

namespace Sheet205
theorem thin (h : Sheet205 T D A w s hn)
    (ord : ∀ i j, live A i → live A j → i < j → s x i < s x j)
    (last : Sweep.Boundary A n x) :
    Marks.Thin (nextRoots T (by omega)) n (w x) := by
  intro u hit
  obtain ⟨hu,endmost⟩ := Marks.last_iff.mp hit
  by_cases lg : 95*u.line.p < u.width
  swap
  · have := Nat.mul_le_mul_right u.line.p (show 190 ≤ n+20 by omega)
    omega
  obtain ⟨i,hi,st,per,len'⟩ := h.cover x u hu lg
  by_contra! bad
  have large : ¬ bound A n 20 x i := by
    unfold bound
    rw [len',per]
    exact_mod_cast bad.not_ge
  obtain ⟨j,hj,ij,big⟩ := last i hi large
  obtain ⟨L,U,R,a,eq,l,p,su,root,occ,fr,_⟩ := h.locate x hj
  rw [p,su] at big
  obtain ⟨v,⟨hv,left,right,period⟩,_⟩ :=
    Marks.of_maxOcc (nextRoots_ctx T D (by omega) h.selected) eq occ
      ((at_root h.selected (by omega)).mpr root) fr (by exact_mod_cast big)
  have := endmost v hv
  have := ord i j hi hj ij
  omega
end Sheet205
end Burnside253.Paths


namespace Burnside253.Paths.Bridge.Projection
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action First BurnsideOdd.S72
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y Z U V : Wd m} (r : Projection T D)
local notation "Letter" => Fin m × Bool

def OK (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X : Wd m) :=
  PanelWord T D (T.can k X)

include r in
theorem pre_core (hx : Core T D X) (z : Letter) : OK T D (z::X) := by
  have hn := r.lb
  have hi := strip_inv T D (by omega) r.sel (q:=41) hx
  have h := r.reverse (r.post_core hi (li z))
  rw [← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
    show invRev [li z] = [z] from congrArg (fun c => [c]) (li_li z)] at h
  exact h

include r in
theorem readable (hx : Core T D X) : Readable (OK T D) X := by
  intro Z pre
  have hn := r.lb
  have hc : X ∈ (setData T D).Can k := by rw [setData_Can_of_le T D le_rfl]; exact hx.1
  obtain ⟨P,U,V,tri,eq,e⟩ := (setData T D).ih12 k le_rfl X Z hc pre
  rw [setData_can_of_le T D le_rfl] at e
  have fit : Fits (roots D n) (n+41) P :=
    hx.2.infix ((show P <+: Z from ⟨U,eq.symm⟩).trans pre).isInfix
  apply panel_of_tail (T.toTower.can_mem k le_rfl _) e fit
  rw [← rt_eq T D]
  have h3 := selected_ih3 T D (by omega) r.sel
  have hv := ((setData T D).toTower.sideFree_zero k h3 _ _ _ tri).2.2
  intro a ha W sub fr
  have := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp hv) W sub fr
  omega

theorem suitable (q : Point T D) : ∃ X, Core T D X ∧ r.code X = q ∧
    ∀ z : Letter, Core T D (T.can k (X++[z])) := by
  have hn := r.lb
  obtain ⟨A,rfl⟩ := r.onto q
  have h := panel_of_core A.property
  obtain ⟨P,e⟩ := Panel.create hn r.sel h
  obtain ⟨y,hy,b⟩ := Sweep.boundary P.sheet.good (by omega) zero
  have u := P.sheet.fit _ 41 le_rfl hy
  have thin := P.sheet.thin (x:=y)
    (fun i j hi hj => (P.g.valid y).lt i j (P.h.isOn.mp hi) (P.h.isOn.mp hj)) b
  exact ⟨_,u,r.same (panel_of_core u) h ⟨P,y,zero,rfl,e⟩,
    fun z => thin.post_core (by omega) r.sel u z⟩

noncomputable def chart : PartialChart m (Point T D) where
  F A := r.code (T.can k A)
  L z q := r.code (T.can k (z::r.rep q))
  R z q := r.code (T.can k (r.rep q++[z]))
  ok := OK T D
  left := by
    intro A h z t
    obtain ⟨b,e⟩ := r.spec (r.code (T.can k A))
    have eq : T.can k (z::T.can k A) = T.can k (z::A) :=
      T.toTower.can_append_right le_rfl [z] A
    have ans := r.pre z (panel_of_core b) h e (r.pre_core b z) (by rw [eq]; exact t)
    rwa [eq] at ans
  right := by
    intro A h z t
    obtain ⟨b,e⟩ := r.spec (r.code (T.can k A))
    have eq := T.toTower.can_append_left le_rfl A [z]
    have ans := r.post z (panel_of_core b) h e (r.post_core b z) (by rw [eq]; exact t)
    rwa [eq] at ans
  letter_ok := fun z => r.pre_core (nil_core r.lb T D) z
  free := by
    intro A B e
    apply congrArg r.code
    apply (T.toTower.cls_eq_iff le_rfl).mp
    unfold Tower.cls;rw [e]
  cover := by
    intro q
    obtain ⟨A,a,eq,all⟩ := r.suitable q
    refine ⟨A,(congrArg r.code (T.ih6 _ le_rfl _ a.1)).trans eq,r.readable a,?_⟩
    intro x
    refine ⟨r.pre_core a x,?_,r.post_core a x,?_⟩
    · have e : T.can k (li x::x::A) = T.can k A := by
        apply (T.toTower.cls_eq_iff le_rfl).mp
        change T.toTower.cls k (invRev [x] ++ ([x] ++ A)) = _
        rw [T.toTower.cls_append,T.toTower.cls_append,T.toTower.cls_invRev,inv_mul_cancel_left]
      unfold OK;rw [e,T.ih6 _ le_rfl _ a.1]; exact panel_of_core a
    · intro y
      have h := r.pre_core (all y) x
      unfold OK at h
      rw [show x::T.can k (A++[y]) = [x]++T.can k (A++[y]) from rfl,
        T.toTower.can_append_right le_rfl] at h
      exact h


theorem chart_F (h : X ∈ T.Can k) : r.chart.F X = r.code X :=
  congrArg r.code (T.ih6 _ le_rfl _ h)

theorem checks (hs : Selection.UpTo T k) :
    r.chart.Checks (setData T D).toTower (k+1) := by
  have hn := r.lb
  refine partial_all_checks T (by omega) D r.sel hs (fun _ h => panel_of_core h) ?_ ?_
  · intro Z
    exact (r.chart_F (T.toTower.can_mem k le_rfl Z)).symm
  · intro G V Y Z b root pv len a b' ins
    rw [r.chart_F a.1,r.chart_F b'.1]
    exact r.anchored a b' ⟨G,V,Y,b,rfl,root,pv,len,ins⟩

theorem sound : r.chart.Sound (setData T D).toTower r.rep (k+1) := by
  intro A h
  change PanelWord T D (T.can k A) at h
  change (setData T D).toTower.cls (k+1) (r.rep (r.code (T.can k A))) = _
  obtain ⟨b,e⟩ := r.spec (r.code (T.can k A))
  have t := tag_sound ((r.tag_code ⟨_,b⟩).trans e)
  have v := (r.attached h).sound.1
  have w : (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) (T.can k A) :=
    QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _))
  exact t.1.trans (v.symm.trans w.symm)

theorem read_core (h : Core T D X) : r.chart.eval X = r.code X :=
  (r.chart.read X (r.readable h)).trans (r.chart_F h.1)

theorem eval (hs : Selection.UpTo T k) (hx : PanelWord T D X) :
    r.chart.eval X = r.code X := by
  have e := r.chart.agree (setData T D).toTower (r.checks hs) (r.attached hx).sound.1
  exact e.trans ((r.read_core (r.lift X).property).trans (r.tag_code _).symm)

theorem equal (hs : Selection.UpTo T k) (hx : PanelWord T D X) (hy : PanelWord T D Y)
    (eq : (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) Y) :
    r.code X = r.code Y :=
  (r.eval hs hx).symm.trans ((r.chart.agree _ (r.checks hs) eq).trans (r.eval hs hy))

include r in
theorem linked (hs : Selection.UpTo T k) (hx : Core T D X) (hy : Core T D Y)
    (eq : (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) Y) :
    Linked T D ⟨X,hx⟩ ⟨Y,hy⟩ :=
  tag_eq ((r.tag_code ⟨X,hx⟩).trans ((r.equal hs (panel_of_core hx)
    (panel_of_core hy) eq).trans (r.tag_code ⟨Y,hy⟩).symm))

include r in
theorem nonempty (hs : Selection.UpTo T k) (hx : PanelWord T D X) (ne : X ≠ []) :
    FreeGroup.mk X ∉ (setData T D).toTower.N (k+1) := by
  intro bad
  have h0 : PanelWord T D [] := panel_of_core (nil_core r.lb T D)
  have e : (setData T D).toTower.cls (k+1) [] = (setData T D).toTower.cls (k+1) X :=
    QuotientGroup.eq.mpr (by
      simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using bad)
  have t := tag_sound (r.equal hs h0 hx e)
  exact ne ((r.attached hx).sound.2.mpr (t.2.mp ((r.attached h0).sound.2.mp rfl)))

include r in
theorem representative (X : Wd m) : ∃ Y, Core T D Y ∧
    (setData T D).toTower.cls (k+1) Y = (setData T D).toTower.cls (k+1) X :=
  ⟨_,(r.spec (r.chart.eval X)).1,r.chart.correct _ _ r.sound X⟩

end Burnside253.Paths.Bridge.Projection
