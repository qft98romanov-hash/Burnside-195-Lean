-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgeEdge

/-! A chart of the full marking at offset 61. Its intermediate vertices
need not themselves be admissible initial words. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain State live site next flat)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {i : ℕ} {x : State}

/-- The hypotheses concern positions of images, the two cuts at a
single turn, and coverage of long readings. In each state x, s x i
is the start in letters of the image of mark i. -/
structure Sheet205 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (A : Chain) (w : State → Wd m) (s : State → ℕ → ℕ) (hn : 195 ≤ n) : Prop where
  selected : D.Rel = Selection.nextRel T k
  initial : w zero ∈ T.Can k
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

namespace Sheet205
variable {hn : 195 ≤ n}

open Sheet (length_update)

theorem good (h : Sheet205 T D A w s hn) : Descending.Good A n := by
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

theorem valid (h : Sheet205 T D A w s hn) : Incoming.Valid A n := ⟨h.good⟩

theorem locate (h : Sheet205 T D A w s hn) (x : State) (hi : live A i) :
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

theorem reads (h : Sheet205 T D A w s hn) : ChartWords.Reads D n A w := by
  intro x i hi
  obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := h.locate x hi
  exact ⟨a,by rw [← rt_eq T D];exact (at_root h.selected (by omega)).mpr ra,
    U,⟨L,R,b.symm⟩,fr,p,u.le⟩

theorem can (h : Sheet205 T D A w s hn) (x : State) : w x ∈ T.Can k := by
  by_cases hi : ∃ i, live A i
  · obtain ⟨i,hj⟩ := hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc⟩ := h.locate x hj
    exact hc
  · rw [h.same x zero (fun i a => (hi ⟨i,a⟩).elim)]
    exact h.initial

theorem turn_at (h : Sheet205 T D A w s hn) (hx : Width A n n x) (hi : live A i) :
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

theorem covered (h : Sheet205 T D A w s hn) {a U : Wd m} (x : State)
    (ha : a ∈ roots D n) (sub : U <:+: w x) (fr : FracPower a U)
    (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧ (U.length:ℤ) ≤ len A x i := by
  obtain ⟨L,R,eq⟩ := sub
  rw [← nextRoots_eq T D (by omega) h.selected] at ha
  obtain ⟨u,hu,p,_,_,le⟩ := Marks.cover ha fr eq.symm (by omega)
  obtain ⟨i,hi,_,per,len⟩ := h.cover x u hu (by omega)
  exact ⟨_,hi,per.trans p,by omega⟩

theorem fit (h : Sheet205 T D A w s hn) (x : State) (q : ℕ) (_ : 41 ≤ q)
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

end Sheet205
end Burnside253.Paths
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
section records
variable {hn : 1 ≤ n}
open Descending (State Chain live site entry)
open Cube (patch)
variable {O : Config m} {g : Cube227 T D hn N p O} {Z : Chain}

namespace Records227
variable (h : Records227 g Z)
include h
theorem sheet205 (lb : 195 ≤ n) (hw : O.w ∈ T.Can k)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Sheet205 T D Z (fun x => (g.v x).w) (fun x i => ((g.v x).s i).start) lb := by
  refine ⟨g.rules.selected,by rw [g.start];exact hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have low := (g.valid zero).reserve.low i (h.isOn.mp hi)
    simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at low
    rw [h.length_at hi]
    change 47 * ((entry Z i).p:ℤ) ≤ _
    rw [h.period i hi]
    exact_mod_cast low
  · intro x y a
    rw [g.agree (x:=x) (y:=y) (fun i hi => a i (h.isOn.mpr hi))]
  · intro x i hi
    obtain ⟨L,U,R,a,S,X,G,Y,t,c,e,a₁,a₂,s₁,s₂,w₁,w₂⟩ := (g.pair (h.isOn.mp hi) x).side
    exact ⟨L,U,R,a,S,X,G,Y,t,c,(h.period i hi).trans e,a₁,a₂,s₁,s₂,
      (h.length_at hi _).trans (congrArg Nat.cast w₁),
      (h.length_at hi _).trans (congrArg Nat.cast w₂)⟩
  · intro i hi d l b r r'
    cases r <;> cases r'
    · exact Or.inl rfl
    · exact h.edit hi d l b
    · exact (h.edit hi d l b).symm
    · exact Or.inl rfl
  · intro i hi;rw [h.boost _ hi];simp;omega
  · exact fun _ hi => h.ends hi
  · intro x i hi
    by_cases e : i = Z.length
    · rw [e]
    · have fin : live Z Z.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
      exact ((g.valid x).lt _ _ (h.isOn.mp hi) (h.isOn.mp fin) (lt_of_le_of_ne hi.2 e)).le
  · intro x u hu lg
    obtain ⟨i,oi,e,per⟩ := ((g.reach x).coverage g.rules.selected initial).final
      (g.valid x).toOrdered u hu lg
    have hi := h.isOn.mpr oi
    exact ⟨i,hi,by rw [e];rfl,(h.period i hi).trans per,
      by rw [h.length_at hi,e];rfl⟩

end Records227

end records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

open FreeGroup (invRev)

/-- The extra 20 units in the chart come from a correction at one end.
The central factor still carries the smaller bound. -/
def PanelWord (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X : Wd m) : Prop :=
  Strip T D 61 X ∧ ∃ L V R, X = L++V++R ∧ Fits (roots D n) 20 L ∧
    Fits (roots D n) (n+44) V ∧ Fits (roots D n) 20 R

private theorem fit_empty (S : Set (Wd m)) : Fits S 20 [] := by
  intro a ha u sub _
  have := sub.length_le
  rw [List.length_nil] at this
  omega

theorem panel_of_core {X : Wd m} (h : Core T D X) : PanelWord T D X :=
  ⟨widen (p:=41) h (by decide),[],X,[],by simp,fit_empty _,h.2.mono (by omega),fit_empty _⟩

theorem panel_of_tail {X V R : Wd m} (can : X ∈ T.Can k) (e : X = V++R)
    (fv : Fits (roots D n) (n+41) V) (fr : Fits (roots D n) 20 R) : PanelWord T D X :=
  ⟨⟨can,by rw [e,show n+61=n+41+20 by omega]; exact fv.append fr⟩,[],V,R,by simpa using e,
    fit_empty _,fv.mono (by omega),fr⟩

theorem PanelWord.inv {X : Wd m} (h : PanelWord T D X) (hn : 110 ≤ n)
    (sel : D.Rel = Selection.nextRel T k) : PanelWord T D (invRev X) := by
  obtain ⟨st,L,V,R,e,fl,fv,fr⟩ := h
  refine ⟨strip_inv T D hn sel st,invRev R,invRev V,invRev L,?_,?_⟩
  · rw [e,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  · rw [←nextRoots_eq T D (by omega) sel] at fl fv fr ⊢
    exact ⟨next_inv_fit T (by omega) fr,next_inv_fit T (by omega) fv,next_inv_fit T (by omega) fl⟩

structure Panel (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) where
  lb : 195 ≤ n
  N : ℕ
  p : ℕ → ℕ
  O : Config m
  g : Cube227 T D (by omega) N p O
  ix : Index (nextRoots T (by omega)) N p O
  A : Chain
  h : Records227 g A
  initial : PanelWord T D O.w

namespace Panel
variable (P : Panel T D)
abbrev w (x : State) : Wd m := (P.g.v x).w
abbrev b (x : State) (i : ℕ) := (P.g.v x).s i
abbrev s (x : State) (i : ℕ) := (P.b x i).start

theorem start : P.w zero = P.O.w := by unfold w; rw [P.g.start]

theorem create (lb : 195 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    {X : Wd m} (hx : PanelWord T D X) : ∃ P : Panel T D, P.w zero = X := by
  obtain ⟨L,V,R,eq,fl,fv,fr⟩ := hx.2
  obtain ⟨N,p,O,rfl,v,_,ix⟩ := initial_ends lb sel hx.1.1 eq fl fv fr
  let g := Cube227.make (rules227 sel) v
  obtain ⟨f,h,_⟩ := g.frames ix (fun _ _ _ => false)
  let P : Panel T D := ⟨lb,N,p,O,g,ix,_,h,hx⟩
  exact ⟨P,P.start⟩

theorem sheet : Sheet205 T D P.A P.w P.s P.lb :=
  P.h.sheet205 P.lb P.initial.1.1 P.ix.coverage

theorem target (x : State) : Core T D (P.w (Sweep.target P.A x)) :=
  P.sheet.fit _ 41 le_rfl (Sweep.target_core P.sheet.good x)

end Panel
end Burnside253.Paths.Bridge
