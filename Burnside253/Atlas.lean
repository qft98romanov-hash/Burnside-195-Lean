-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Orbit
import Burnside253.MarkTail
import Burnside253.MarkMirror
import Burnside253.MarkTurn

/-! A local realization on all marked inputs, stable under changes
of the starting word in the strip. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip)
open Marks (chain Frame)
variable {m n k : ℕ}

/-- Local requirements at an old canonical rank. Stability is required
only at the states in the strip, with no assumption on paths between
different families or on words resulting from appending a letter. -/
structure Atlas (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (f : Wd m → D.Can) (hn : 229 ≤ n) : Prop where
  selected : D.Rel = Selection.nextRel T k
  onto : ∀ q, ∃ X, Strip T D 83 X ∧ f X = q
  inverse : ∀ X, Strip T D 83 X → (f (FreeGroup.invRev X)).val = FreeGroup.invRev (f X).val
  build : ∀ X, Strip T D 83 X →
    ∃ F w s, let A := chain (nextRoots T (by omega)) X F
             Sheet T D A w s hn ∧ X = w zero ∧
             ∀ x, Strip T D 83 (w x) → (f (w x)).val = w (Incoming.solve A n)

variable {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {hn : 229 ≤ n} {X Y Z P U V : Wd m}

namespace Atlas
theorem orbit (h : Atlas T D f hn) (hx : Strip T D 83 X) :
    Orbit T D hn X (f X).val := by
  obtain ⟨F,w,s,g,e,b⟩ := h.build X hx
  exact ⟨_,_,_,g,e,by rw [← b zero (by rw [← e];exact hx)];exact congrArg (fun z => (f z).val) e⟩

theorem tables (h : Atlas T D f hn) : Tables T D f := by
  intro X hx
  obtain ⟨_,_,_,g,e,b⟩ := h.orbit hx
  rw [b,e];exact g.models

theorem trajectory (h : Atlas T D f hn) (hx : Strip T D 83 X) :
    Connected T D (n-40) X (f X).val := by
  obtain ⟨_,_,_,g,e,b⟩ := h.orbit hx
  rw [b,e];exact g.trajectory

theorem common (h : Atlas T D f hn) (hx : Core T D X) (hy : Core T D Y) (eq : f X = f Y) :
    Travel T D X Y := by
  have a := h.orbit (widen (p:=41) (q:=83) hx (by decide))
  rw [eq] at a
  exact a.common (h.orbit (widen (p:=41) hy (by decide))) hx hy

theorem constant_long (h : Atlas T D f hn) (hx : Strip T D 83 X) (hy : Strip T D 83 Y)
    (ins : Insertion T 20 X Y) : f X = f Y := by
  obtain ⟨F,w,s,g,e,b⟩ := h.build X hx
  have turn : ChartWords.LongTurn T D (w zero) Y := by
    obtain ⟨L,U,R,a,S,eq,rt,occ,pow,len,out⟩ :=
      realize h.selected (by omega) (by omega) hx ins
    have := Nat.mul_le_mul_right a.length (show 191 ≤ n-20 by omega)
    have := rt.prim.length_pos
    exact ⟨L,U,R,a,S,e.symm.trans eq,rt,occ,pow,by omega,out⟩
  obtain ⟨x,eq⟩ := g.closure (widen g.initial (by decide)) turn
  apply Subtype.ext
  exact (congrArg (fun z => (f z).val) e).trans ((b zero (by rw [← e];exact hx)).trans
    ((b x (by rw [eq];exact hy)).symm.trans (congrArg (fun z => (f z).val) eq)))

theorem const (h : Atlas T D f hn) : ConstantOnTurns T D f := by
  intro X Y hx hy turn
  rcases orient h.selected (by omega) (by omega) hx turn with l|r
  · exact h.constant_long hx hy l
  · exact (h.constant_long hy hx r).symm

theorem core (h : Atlas T D f hn) (q : D.Can) : ∃ X, Core T D X ∧ f X = q := by
  obtain ⟨X,hx,eq⟩ := h.onto q
  obtain ⟨F,w,s,g,e,b⟩ := h.build X hx
  obtain ⟨y,hy,_⟩ := g.chart.core zero
  refine ⟨_,hy,Eq.trans ?_ eq⟩
  apply Subtype.ext
  exact (b y (widen (p:=41) hy (by decide))).trans ((b zero (by rw [← e];exact hx)).symm.trans
    (congrArg (fun z => (f z).val) e.symm))

/-- In a short suffix replacement all initial cells except possibly
the final one still have their old core bound. -/
theorem before_last (h : Atlas T D f hn) (p : Fits (roots D n) (n+41) P)
    (v : Fits (roots D n) 20 V)
    (F : Marks.Mark (Fin m × Bool) → Frame) :
    let A := chain (nextRoots T (by omega)) (P++V) F
    ∀ i, live A i → i ≠ A.length → bound A n 41 zero i := by
  intro A i hi ne
  have fin : live A A.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
  have order := Marks.head_order hi fin (lt_of_le_of_ne hi.2 ne)
  let u := Marks.head hi
  let z := Marks.head fin
  have hu := Marks.mem_iff.mp (Marks.head_mem hi)
  have hz := Marks.mem_iff.mp (Marks.head_mem fin)
  have ov := (hu.overlap hz order.1).2
  have cut : u.stop < P.length := by
    by_contra! bad
    have hit : z ∈ Marks.touching P.length (Marks.all (nextRoots T (by omega)).family (P++V)) :=
      List.mem_filter.mpr ⟨Marks.head_mem fin,by
        have : P.length ≤ z.stop := bad.trans order.2.le
        simpa using this⟩
    have hv : Fits (nextRoots T (by omega)).set 20 V := by
      rw [nextRoots_eq T D _ h.selected];exact v
    have a := (Marks.reach hv hit).2.1
    change u.stop < z.start + 11*z.line.p at ov
    omega
  obtain ⟨L,U,R,a,e,_,sp,wid,ha,per,fr,_⟩ :=
    Marks.literal (nextRoots_ctx T D (by omega) h.selected) (Marks.head_mem hi)
  have pre : L++U <+: P := by
    apply List.prefix_of_prefix_length_le (show L++U <+: P++V from ⟨R,e.symm⟩)
      (List.prefix_append _ _)
    rw [List.length_append,sp];exact cut.le
  change a ∈ Rt (setData T D).toTower (k+1) at ha
  rw [rt_eq T D] at ha
  have b := p _ ha U (List.infix_append_right.trans pre.isInfix) fr
  unfold bound
  have e0 : len A zero i = ((Marks.head hi).width:ℤ) := Marks.head_base hi
  rw [e0,(Marks.head_site hi).1,← per,← wid]
  exact_mod_cast b

theorem safe (h : Atlas T D f hn) (e : T.can k Z = P++V)
    (p : Fits (roots D n) (n+41) P) (v : Fits (roots D n) 20 V) :
    Safe T D Z := by
  have strip : Strip T D 61 (P++V) :=
    ⟨by rw [← e];exact T.toTower.can_mem _ le_rfl _,p.append v⟩
  obtain ⟨F,w,s,g,base,_⟩ := h.build _ (widen strip (by decide))
  refine g.chart.safe h.selected (x:=zero) ?_ (e.trans base)
  intro j hj
  split
  · exact g.reads.width (q:=61) (by rwa [← base]) j hj
  · exact h.before_last p v F j hj (by assumption)

theorem append (h : Atlas T D f hn) (hx : Core T D X) (x : Fin m × Bool) :
    Safe T D (X++[x]) := by
  obtain ⟨P,U,V,ep,e,_,v⟩ := tails T D (by omega) h.selected hx.1 x
  exact h.safe e (hx.2.infix (by rw [ep];exact List.infix_append_left)) v

theorem prefixes (h : Atlas T D f hn) (hx : Core T D X) (pre : Z <+: X) :
    Safe T D Z := by
  have hc : X ∈ (setData T D).Can k := by rw [setData_Can_of_le T D le_rfl];exact hx.1
  obtain ⟨P,U,V,tri,eq,e⟩ := (setData T D).ih12 k le_rfl X Z hc pre
  rw [setData_can_of_le T D le_rfl] at e
  refine h.safe e (hx.2.infix ((show P <+: Z from ⟨U,eq.symm⟩).trans pre).isInfix) ?_
  rw [← rt_eq T D]
  have h3 := selected_ih3 T D (by omega) h.selected
  have hv := ((setData T D).toTower.sideFree_zero k h3 _ _ _ tri).2.2
  intro a ha W sub fr
  have := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp hv) W sub fr
  omega

end Atlas
end Burnside253.Paths
