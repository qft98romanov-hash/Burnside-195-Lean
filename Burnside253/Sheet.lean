-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Reversal
import Burnside253.SweepCommon
import Burnside253.Marks
import Burnside253.Tables

/-! Turn geometry on a finite family of words. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain State live site next flat)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {i : ℕ} {x : State}

def zero : State := fun _ => false

/-- Two readings at adjacent places. The first place stays to the
left and its start and phase persist. No upper bound on its change
of length at the right end is assumed. -/
def Neighbors (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 1 ≤ n) (p q : ℕ) (u v : ℤ) : Prop :=
  u = v ∨ ∃ (L U R a S X G Y : Wd m) (z : Line (Fin m × Bool)) (j e f : ℕ),
    Ready T D L U R a S ∧ Corresponds T D L R S X G Y ∧ a.length = q ∧
    (nextRoots T hn).family.current z ∧ z.p = p ∧ Run (L++U++R) z j e ∧
    j < L.length ∧ e < L.length+U.length ∧ (j+31*z.p ≤ e ∨ j+20*z.p+(e-L.length) ≤ e) ∧ Run (X++G++Y) z j f ∧
    ((u = (e:ℤ)-j ∧ v = (f:ℤ)-j) ∨ (v = (e:ℤ)-j ∧ u = (f:ℤ)-j))

theorem Neighbors.edit {p q : ℕ} {u v : ℤ} {hn : 1 ≤ n}
    (h : Neighbors T D hn p q u v) (sel : D.Rel = Selection.nextRel T k) :
    Geometry.Edit (nextRoots T hn).family p q u v := by
  rcases h with eq|⟨L,U,R,a,S,X,G,Y,z,j,e,f,r,g,eq,hz,pz,rz,jl,el,lg,rf,b⟩
  · exact .inl eq
  obtain ⟨y,t,l,c,d,py,change,_⟩ := r.left_change sel g
  exact .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pz,py.trans eq,change,rz,hz,jl,el,lg,rf,b⟩

/-- The hypotheses concern positions of images, the two cuts at a
single turn, and coverage of long readings. In each state x, s x i
is the start in letters of the image of mark i. -/
structure Sheet (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (A : Chain) (w : State → Wd m) (s : State → ℕ → ℕ) (hn : 229 ≤ n) : Prop where
  selected : D.Rel = Selection.nextRel T k
  initial : Strip T D 84 (w zero)
  large : ∀ i, live A i → 47 * (site A i true).p ≤ len A zero i
  same : ∀ x y, (∀ i, live A i → x i = y i) → w x = w y
  pair : ∀ x i, live A i →
    let y := Function.update x i false
    let z := Function.update x i true
    ∃ L U R a S X G Y : Wd m, Ready T D L U R a S ∧ Corresponds T D L R S X G Y ∧
      (site A i true).p = a.length ∧ w y = L++U++R ∧ w z = X++G++Y ∧
      s y i = L.length ∧ s z i = X.length ∧
      len A y i = (U.length:ℤ) ∧ len A z i = (G.length:ℤ)
  neighbor : ∀ i, live A i → ∀ d l b r r',
    let t := site A i d
    Neighbors T D (by omega) t.p t.q (t.F l b r) (t.F l b r')
  boost : ∀ i, live A i → (Descending.entry A i).bonus = true → (n:ℤ) ≤ 195
  ends : ∀ i, live A i → ∀ d, ¬live A (next i d) → flat (site A i d)
  order : ∀ x i, live A i → s x i ≤ s x A.length
  cover : ∀ x u, u ∈ Marks.all (nextRoots T (by omega)).family (w x) →
    95*u.line.p < u.width → ∃ i, live A i ∧ s x i = u.start ∧
      (site A i true).p = u.line.p ∧ len A x i = (u.width:ℤ)

namespace Sheet
variable {hn : 229 ≤ n}

theorem length_update (hi : live A i) (x : State) (b : Bool) :
    len A (Function.update x i b) i = (site A i true).F (x (i-1)) b (x (i+1)) := by
  have := hi.1
  unfold len
  rw [Function.update_self, Function.update_of_ne (show i-1 ≠ i by omega),
    Function.update_of_ne (show i+1 ≠ i by omega)]

theorem good (h : Sheet T D A w s hn) : Descending.Good A n := by
  refine Descending.of_edits (S:=(nextRoots T (by omega)).family) ?_ ?_ ?_ h.ends h.boost
  · intro j hj
    obtain ⟨_,_,_,_,_,_,_,_,r,_,p,_⟩ := h.pair zero j hj
    change 0 < (site A j true).p
    rw [p]; exact r.root.prim.length_pos
  · intro j hj l b r
    let x : State := fun i => if i = j-1 then l else r
    obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,_,_,_,_,u,v⟩ := h.pair x j hj
    have e : x (j-1) = l := by simp [x]
    have f : x (j+1) = r := by simp [x,show j+1 ≠ j-1 by omega]
    rw [length_update hj,e,f] at u v
    obtain ⟨lo,up,_⟩ := t.cost h.selected g
    have lower : (n:ℤ)*a.length+2 ≤ (U.length:ℤ)+G.length+20*a.length := by exact_mod_cast lo
    have upper : (U.length:ℤ)+G.length+2 ≤ (n:ℤ)*a.length+20*a.length := by exact_mod_cast up
    cases b <;> simp only [Adaptive.Site.H,Bool.not_false,Bool.not_true,u,v,p] <;> omega
  · intro j hj d l b r r'
    exact (h.neighbor j hj d l b r r').edit h.selected

theorem valid (h : Sheet T D A w s hn) : Incoming.Valid A n := ⟨h.good⟩

theorem locate (h : Sheet T D A w s hn) (x : State) (hi : live A i) :
    ∃ L U R a : Wd m, w x = L++U++R ∧ s x i = L.length ∧
      (site A i true).p = a.length ∧ len A x i = (U.length:ℤ) ∧ Selection.Root T k a ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ FracPower a U ∧ w x ∈ T.Can k := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,b,c,d,e,u,v⟩ := h.pair x i hi
  cases eq : x i
  · rw [← eq,Function.update_eq_self] at b d u
    exact ⟨L,U,R,a,b,d,p,u,t.root,t.maximal,⟨n,(show U <+: _ from ⟨S,t.eq⟩).isInfix⟩,
      by rw [b]; exact t.can⟩
  · rw [← eq,Function.update_eq_self] at c e v
    refine ⟨X,G,Y,FreeGroup.invRev a,c,e,by rwa [FreeGroup.invRev_length],v,
      t.root.inverse le_rfl,g.1,(t.cost h.selected g).2.2.2,?_⟩
    rw [c,← g.result]
    exact T.toTower.can_mem _ le_rfl _

theorem reads (h : Sheet T D A w s hn) : ChartWords.Reads D n A w := by
  intro x i hi
  obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := h.locate x hi
  exact ⟨a,by rw [← rt_eq T D];exact (at_root h.selected (by omega)).mpr ra,
    U,⟨L,R,b.symm⟩,fr,p,u.le⟩

theorem can (h : Sheet T D A w s hn) (x : State) : w x ∈ T.Can k := by
  by_cases hi : ∃ i, live A i
  · obtain ⟨i,hj⟩ := hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc⟩ := h.locate x hj
    exact hc
  · rw [h.same x zero (fun i a => (hi ⟨i,a⟩).elim)]
    exact h.initial.1

theorem turn_at (h : Sheet T D A w s hn) (hx : Width A n n x) (hi : live A i) :
    ∃ L U R a S : Wd m, w x = L++U++R ∧ s x i = L.length ∧
      (site A i true).p = a.length ∧ len A x i = (U.length:ℤ) ∧ Selection.Root T k a ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ U++S = (List.replicate n a).flatten ∧
      T.can k (L++FreeGroup.invRev S++R) = w (Function.update x i (!(x i))) := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,b,c,d,e,u,v⟩ := h.pair x i hi
  cases eq : x i
  · rw [← eq,Function.update_eq_self] at b d u
    exact ⟨L,U,R,a,S,b,d,p,u,t.root,t.maximal,t.eq,g.result.trans c.symm⟩
  · rw [← eq,Function.update_eq_self] at c e v
    have bd := hx _ hi
    unfold bound at bd
    rw [v,p,add_mul] at bd
    have sm : (G.length:ℤ) ≤ (n:ℤ)*a.length := by omega
    obtain ⟨a',W,ra,per,eq',ret⟩ := t.reverse_at h.selected g (by exact_mod_cast sm)
    exact ⟨X,G,Y,a',W,c,e,p.trans per.symm,v,ra,g.1,eq',ret.trans b.symm⟩

theorem covered (h : Sheet T D A w s hn) {a U : Wd m} (x : State)
    (ha : a ∈ roots D n) (sub : U <:+: w x) (fr : FracPower a U)
    (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧ (U.length:ℤ) ≤ len A x i := by
  obtain ⟨L,R,eq⟩ := sub
  rw [← nextRoots_eq T D (by omega) h.selected] at ha
  obtain ⟨u,hu,p,_,_,le⟩ := Marks.cover ha fr eq.symm (by omega)
  obtain ⟨i,hi,_,per,len⟩ := h.cover x u hu (by omega)
  exact ⟨_,hi,per.trans p,by omega⟩

theorem fit (h : Sheet T D A w s hn) (x : State) (q : ℕ) (_ : 41 ≤ q)
    (hx : Width A n q x) : Strip T D q (w x) := by
  refine ⟨h.can x,?_⟩
  intro a ha U sub fr
  by_cases long : 95*a.length < U.length
  · obtain ⟨j,hj,p,le⟩ := h.covered x ha sub fr long
    have b := hx j hj
    unfold bound at b
    rw [p] at b
    have t : 2*(U.length:ℤ) ≤ ((n:ℤ)+q)*a.length := by omega
    exact_mod_cast t
  · have := Nat.mul_le_mul_right a.length (show 190 ≤ n+q by omega)
    omega

/-- Only one neighbour of the final image can move. Thus both sides
stay longer than 31 periods at n ≥ 229. -/
theorem last_large (h : Sheet T D A w s hn) (x : State)
    (hi : live A A.length) :
    26 * (site A A.length true).p < len A x A.length := by
  let i := A.length
  let t := site A i true
  have g : t.Good n := h.good.table i hi true
  have small : 2*t.F false false false ≤ (n:ℤ)*t.p+84*t.p := by
    have b := h.reads.width (q:=84) h.initial i hi
    unfold bound at b
    rw [add_mul] at b; exact b
  have big : 47 * t.p ≤ t.F false false false := h.large i hi
  have same : ∀ l b, t.F l b (x (i+1)) = t.F l b false := by
    intro l b
    cases x (i+1)
    · rfl
    · exact (h.ends i hi true (by simp [Descending.next,Descending.live,i]) l b).symm
  change 26 * t.p < t.F (x (i-1)) (x i) (x (i+1))
  rw [same]
  have b := g.row false (x (i-1)) false false
  have a := g.row (x (i-1)) false false false
  have c := (g.sum (x (i-1)) false false).1
  change (n:ℤ)*t.p - 20*t.p < t.F (x (i-1)) false false + t.F (x (i-1)) true false at c
  have e := mul_le_mul_of_nonneg_right (show (229:ℤ) ≤ n by exact_mod_cast hn)
    (Int.natCast_nonneg t.p)
  cases x i <;> omega

theorem last (h : Sheet T D A w s hn) (x : State) (b : Guard A n 62 x) :
    Last (nextRoots T (by omega)).family n (w x) := by
  intro y l r cy ry lg
  let z : Marks.Mark _ := ⟨y,l,r⟩
  have hit : z ∈ Marks.all (nextRoots T (by omega)).family (w x) :=
    Marks.mem_iff.mpr ⟨cy,ry,y.rich_of_long (by change l+52*y.p ≤ r; omega)⟩
  obtain ⟨i,hi,st,_,_⟩ := h.cover x z hit (by change 95*y.p < r-l;omega)
  have fin : live A A.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
  obtain ⟨L,U,R,a,eq,atL,per,lu,root,occ,fr,_⟩ := h.locate x fin
  obtain ⟨t,ht,pt,run⟩ := run_of_maxOcc (nextRoots_ctx T D (by omega) h.selected)
    occ ((at_root h.selected (by omega)).mpr root) fr
  rw [← eq] at run
  have big := h.last_large x fin
  have sm := b.2 _ fin rfl
  unfold bound at sm
  rw [lu,per] at big sm
  have ord := h.order x i hi
  change s x i = l at st
  refine ⟨t,_,_,ht,run,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel_left,pt]
  have e : 2*(U.length:ℤ) ≤ ((n:ℤ)+62)*a.length := by
    rw [add_mul] at sm ⊢;omega
  exact_mod_cast e

theorem chart (h : Sheet T D A w s hn) : ChartWords T D A w hn := by
  refine ⟨h.good,h.same,h.fit,fun x b => h.last x ⟨b.1,fun i hi e => (b.2 i hi e).mono (by decide)⟩,?_⟩
  intro x y hx e
  obtain ⟨i,hi,big,rfl⟩ := e
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at hx hi
  refine ⟨L,U,R,a,S,eq,root,occ,pow,?_,out⟩
  rw [u,per] at big
  rw [show n-(n-22)=22 by omega]
  omega

theorem source (h : Sheet T D A w s hn) {y : State}
    (hx : Width A n 86 x) (f : Flip A 190 x y) : ChartWords.LongTurn T D (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := f
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at (hx.mono (by omega)) hi
  rw [u,per] at big
  exact ⟨L,U,R,a,S,eq,root,occ,pow,by omega,out⟩

theorem models (h : Sheet T D A w s hn) :
    Models (roots D n) n (w zero) (w (Incoming.solve A n)) := by
  refine ⟨A,h.valid,?_,fun _ ha _ sub fr lg => h.covered _ ha sub fr lg,?_⟩
  · intro j hj
    obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := h.locate zero hj
    exact ⟨a,by rw [← rt_eq T D];exact (at_root h.selected (by omega)).mpr ra,
      U,⟨L,R,b.symm⟩,fr,p,u⟩
  · intro eq; exact h.same _ _ (fun j _ => eq j)

end Sheet
end Burnside253.Paths
