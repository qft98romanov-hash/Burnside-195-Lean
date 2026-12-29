-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerChain
import Burnside253.CornerBoundary
import Burnside253.MarkTail

/-! Canonicalized factors have a short extra word on either side.
A mark meeting such an end is an extreme mark. Each extreme costs
one fewer neighboring change in the cube construction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span Label span)
variable {m n k N i p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {I J : Span} {X L V R P M Q W : Wd m}

theorem end_stop (cut : X = L++R) (hr : Fits F.set 20 R)
    (bar : Bar F X p I) (after : Bar F X q J) (big : 47*q ≤ J.width)
    (lt : I.start < J.start) : I.stop ≤ L.length := by
  have aux := (bar.contact after lt).2
  obtain ⟨_,y,h,rfl,w⟩ := after
  rw [cut] at w
  have b := tail_bound hr _ _ _ h w
  have := y.pos
  unfold Span.contact Span.stop at *
  omega

theorem end_start {one : 1 ≤ n} (sel : D.Rel = Selection.nextRel T k)
    (cut : X = L++R) (fl : Fits (nextRoots T one).set 20 L)
    (bar : Bar (nextRoots T one) X p I) (before : Bar (nextRoots T one) X q J)
    (big : 47*q ≤ J.width) (lt : J.start < I.start) : L.length ≤ I.start := by
  have hi := bar.bound
  have hj := before.bound
  have t := end_stop (X:=invRev X) (L:=invRev R) (by rw [cut,FreeGroup.invRev_append])
    (next_inv_fit T one fl) (bar.mirror sel) (before.mirror sel) big
    (by have := before.order bar lt;unfold Span.reflect;dsimp;omega)
  rw [Span.end_refl hi,FreeGroup.invRev_length,cut,List.length_append] at t
  omega

private theorem left_cut (eq : L++V = P++M++Q) (left : L.length ≤ P.length) :
    ∃ H, V = H++M++Q := by
  have le : L <+: P :=
    List.prefix_of_prefix_length_le (List.prefix_append L V)
      (show P <+: L++V from ⟨M++Q,by rw [eq,List.append_assoc]⟩) left
  obtain ⟨H,rfl⟩ := le
  exact ⟨H,List.append_cancel_left (by simpa only [List.append_assoc] using eq :
    L++V = L++(H++M++Q))⟩

private theorem right_cut (eq : V++R = P++M++Q) (right : P.length+M.length ≤ V.length) :
    ∃ H, V = P++M++H := by
  have le : P++M <+: V :=
    List.prefix_of_prefix_length_le (List.prefix_append (P++M) Q)
      (show V <+: P++M++Q from ⟨R,eq⟩) (by rw [List.length_append];exact right)
  exact le.imp (fun _ h => h.symm)

theorem edge_width (hn : 195 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (eq : W = L++V++R) (fl : Fits (roots D n) 20 L) (fv : Fits (roots D n) (n+44) V)
    (fr : Fits (roots D n) 20 R) {g : ℕ → ℕ} {O : Config m} (word : O.w = W)
    (ord : Ordered (nextRoots T (by omega)) N g O)
    (large : ∀ j, On N j → Square.Rich (nextRoots T (by omega)) O.w (g j) (O.s j))
    (hi : On N i) : (O.s i).width + 72*g i ≤ n*g i + edgeCredit N i (g i) := by
  have a := ord.bar _ hi
  have b := large i hi
  have left : On N (i-1) → L.length ≤ (O.s i).start := by
    intro hl
    apply end_start sel (X:=O.w) (R:=V++R) (by rw [word,eq,List.append_assoc]) _
      a (ord.bar _ hl) (large _ hl).width (ord.lt _ _ hl hi (by have := hi.1;omega))
    rwa [nextRoots_eq T D _ sel]
  have right : On N (i+1) → (O.s i).stop ≤ (L++V).length := by
    intro hr
    apply end_stop (X:=O.w) (R:=R) (by rw [word,eq]) _ a
      (ord.bar _ hr) (large _ hr).width (ord.lt _ _ hi hr (by omega))
    rwa [nextRoots_eq T D _ sel]
  obtain ⟨u,hu,hp,hs⟩ := b.hit
  obtain ⟨P,M,Q,c,e,s,t,w,hc,p,f,_⟩ :=
    Marks.literal (nextRoots_ctx T D (by omega) sel) hu
  change c ∈ BurnsideOdd.S72.Rt (setData T D).toTower (k+1) at hc
  rw [rt_eq T D] at hc
  rw [hp] at p
  have whole := (word.trans eq).symm.trans e
  have pos := Nat.mul_le_mul_right (g i) hn
  rw [hs] at left right ⊢
  simp only [Span.stop,Marks.Mark.width,List.length_append] at right
  change On N (i-1) → L.length ≤ u.start at left
  change u.width + _ ≤ _
  rw [← w]
  unfold edgeCredit
  by_cases hl : On N (i-1)
  · rw [ite_eq_left hl]
    by_cases hr : On N (i+1)
    · rw [ite_eq_left hr]
      obtain ⟨H,h⟩ := right_cut whole (by rw [List.length_append];have := right hr;omega)
      obtain ⟨K,k⟩ := left_cut h (by have := left hl;omega)
      have bd := fv _ hc M ⟨K,H,k.symm⟩ f
      rw [p,Nat.add_mul] at bd
      omega
    · rw [ite_eq_right hr]
      rw [List.append_assoc] at whole
      obtain ⟨K,h⟩ := left_cut whole (by have := left hl;omega)
      have bd := (fv.append fr) _ hc M ⟨K,Q,h.symm⟩ f
      rw [p,Nat.add_mul,Nat.add_mul] at bd
      omega
  · rw [ite_eq_right hl]
    by_cases hr : On N (i+1)
    · rw [ite_eq_left hr]
      obtain ⟨H,h⟩ := right_cut whole (by rw [List.length_append];have := right hr;omega)
      have bd := (fl.append fv) _ hc M ⟨P,H,h.symm⟩ f
      rw [p,Nat.add_mul,Nat.add_mul] at bd
      omega
    · rw [ite_eq_right hr]
      have bd := ((fl.append fv).append fr) _ hc M ⟨P,Q,whole.symm⟩ f
      rw [p,Nat.add_mul,Nat.add_mul,Nat.add_mul] at bd
      omega

end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem initial_ends_of {A V B : Wd m} (hn : 195 ≤ n) (sel : D.Rel = Selection.nextRel T k) {O : Config m} {r : ℕ → ℕ} (hx : O.w ∈ T.Can k)
    (eq : O.w = A++V++B) (fl : Fits (roots D n) 20 A)
    (fv : Fits (roots D n) (n+44) V) (fr : Fits (roots D n) 20 B)
    (ix : Index (nextRoots T (by omega)) N r O) (ord : Ordered (nextRoots T (by omega)) N r O) :
    Valid227 T (by omega) N r ∅ O := by
  have low (j) (hj : On N j) := ix.rich hj
  refine ⟨ord,hx,?_,?_⟩
  swap
  · intro D' sel' i B hi _ step _
    have := edge_width hn sel eq fl fv fr (O:=O) rfl ord low hi
    have := (step.side.cost sel').1
    unfold edge
    omega
  constructor
  · intro i hi
    simpa [debt] using (low i hi).width
  · intro i hi _
    have := edge_width hn sel eq fl fv fr (O:=O) rfl ord low hi
    unfold allowance
    omega
  · intro j hj
    exact ord.start_room hj (low j hj) (ix.safe j hj)
  · intro i hi _ F ord'
    exact (ord.start_stamp hi (ix.rich hi) (ix.safe i hi)).reroot (ord'.bar i hi)
  · simp

theorem initial_ends {A V B : Wd m} (hn : 195 ≤ n) (sel : D.Rel = Selection.nextRel T k) (hx : W ∈ T.Can k)
    (eq : W = A++V++B) (fl : Fits (roots D n) 20 A)
    (fv : Fits (roots D n) (n+44) V) (fr : Fits (roots D n) 20 B) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid227 T (by omega) N p ∅ O ∧
      Coverage (nextRoots T (by omega)) N ∅ O ∧ Index (nextRoots T (by omega)) N p O := by
  let E := nextRoots T (by omega)
  obtain ⟨N,p,O,rfl,ix,_,ord⟩ := Index.make (Anchors.required E W)
  have low (j) (hj : On N j) := ix.rich hj
  refine ⟨N,p,O,rfl,⟨ord,hx,?_,?_⟩,ix.coverage,ix⟩
  swap
  · intro D' sel' i B hi _ step _
    have := edge_width hn sel eq fl fv fr (O:=O) rfl ord low hi
    have := (step.side.cost sel').1
    unfold edge
    omega
  constructor
  · intro i hi
    simpa [debt] using (low i hi).width
  · intro i hi _
    have := edge_width hn sel eq fl fv fr (O:=O) rfl ord low hi
    unfold allowance
    omega
  · intro j hj
    exact ord.start_room hj (low j hj) (ix.safe j hj)
  · intro i hi _ F ord'
    exact (ord.start_stamp hi (ix.rich hi) (ix.safe i hi)).reroot (ord'.bar i hi)
  · simp

end Burnside253.Paths.Track

