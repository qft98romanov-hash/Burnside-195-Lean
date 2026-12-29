-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportClass

/-! Restrict a bar to a literal interval containing it and compare
its two coordinates relative to the start of that interval. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k s t u s' t' u' q d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B C E : Wd m} {D : RankData m} {I J K M : Span}
    {F : Roots (Fin m × Bool)}
local notation "cv" => T.toTower.cls k

/-- Span in coordinates of the subword. -/
def atCut (s : ℕ) (I : Span) : Span := ⟨I.start-s,I.width⟩

@[simp] theorem cut_start : (atCut s I).start = I.start-s := rfl
@[simp] theorem cut_width : (atCut s I).width = I.width := rfl

theorem cut_stop (lo : s ≤ I.start) : (atCut s I).stop = I.stop-s := by
  simp only [Span.stop,cut_start,cut_width];omega

/-- A maximal reading stays maximal on restriction, including when
one or both blocking letters lie outside the interval. -/
theorem within (h : Bar F A q I) (lo : s ≤ I.start) (hi : I.stop ≤ t) :
    Bar F (part A s t) q (atCut s I) := by
  obtain ⟨big,x,c,px,r⟩ := h
  obtain ⟨y,cy,py,letters⟩ := F.translate c s 0
  simp only [Nat.zero_add] at letters
  have copy (j : ℕ) (b : s+j < t) : (part A s t)[j]? = A[s+j]? := by
    rw [part,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  have ord := r.order
  have bound := r.bound
  have cl : Closed F (part A s t) (atCut s I).start (atCut s I).stop := by
    rw [cut_start,cut_stop lo]
    intro z i j cz rd le ge
    obtain ⟨u,cu,_,tr⟩ := F.translate cz 0 s
    simp only [Nat.zero_add] at tr
    have lift : Reads A u (s+i) (s+j) := by
      have := rd.order
      have bd := rd.bound
      rw [part,List.length_take,List.length_drop] at bd
      refine ⟨by omega,by omega,?_⟩
      intro b low high
      obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ b by omega)
      rw [← copy _ (by omega), tr]
      exact rd.at_pos _ (by omega) (by omega)
    have := big.2 cu lift (by omega) (by omega)
    omega
  refine ⟨⟨big.1,cl⟩,y,cy,py.trans px,?_⟩
  rw [cut_start,cut_stop lo]
  refine ⟨⟨by omega,by rw [part,List.length_take,List.length_drop];omega,?_⟩,?_,?_⟩
  · intro j a b
    rw [copy j (by omega),letters]
    exact r.at_pos _ (by omega) (by omega)
  · intro j a
    rw [copy j (by omega),letters]
    exact r.left _ (by omega)
  rcases hi.eq_or_lt with eq|lt
  · rw [List.getElem?_eq_none (by rw [part,List.length_take];omega)]
    simp
  rw [copy _ (by omega),letters,Nat.add_sub_of_le (by omega)]
  exact r.right

theorem same_bar (a : Bar F A q I) (b : Bar F B q J)
    (la : s ≤ I.start) (ra : I.stop ≤ t)
    (lb : s' ≤ J.start) (rb : J.stop ≤ t')
    (eq : part A s t = part B s' t')
    (ha : I.start ≤ s+d) (ka : s+d+q ≤ I.stop)
    (hb : J.start ≤ s'+d) (kb : s'+d+q ≤ J.stop) :
    atCut s I = atCut s' J := by
  have localA := within a la ra
  rw [eq] at localA
  apply Bridge.common localA (within b lb rb) (a:=d)
  · rw [cut_start]; omega
  · rw [cut_stop la]; omega
  · rw [cut_start]; omega
  · rw [cut_stop lb]; omega

/-- A pair of actual turns in unrelated words. The selected interval
has two retained gates in each word. Equality of the relative starting
position and period determines the normalized output interval and the
whole new maximal reading. -/
theorem turn (left : Square.Side T D q A B I J) (right : Square.Side T D q C E K M)
    (sel : D.Rel = Selection.nextRel T k)
    (g : Gates T A B s t u) (h : Gates T C E s' t' u')
    (li : s ≤ I.start) (ri : I.stop ≤ t)
    (lj : s ≤ J.start) (rj : J.stop ≤ u)
    (lk : s' ≤ K.start) (rk : K.stop ≤ t')
    (lm : s' ≤ M.start) (rm : M.stop ≤ u')
    (bound : u ≤ B.length)
    (same : part A s t = part C s' t')
    (start : I.start-s = K.start-s') :
    part B s u = part E s' u' ∧ atCut s J = atCut s' M := by
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := left;exact r.pos
  obtain ⟨a,b⟩ := left.bars sel hn
  obtain ⟨c,e⟩ := right.bars sel hn
  obtain ⟨one,z,lz,rz,cz⟩ := effect left sel g.pre g.suf li
    (by have := a.1;unfold Span.stop at ri;omega) lj rj
  obtain ⟨two,y,ly,ry,cy⟩ := effect right sel h.pre h.suf lk
    (by have := c.1;unfold Span.stop at rk;omega) lm rm
  rw [same,start] at one cz
  have su : s ≤ u := by unfold Span.stop at rj;omega
  have st' : s' ≤ t' := by unfold Span.stop at rk;omega
  have su' : s' ≤ u' := by unfold Span.stop at rm;omega
  have src : C ∈ T.Can k := by
    obtain ⟨_,_,_,_,_,_,_,_,r,_,_,rfl,_⟩ := right
    exact r.can
  have same' := g.copy h su st' su' left.can src right.can same (one.trans two.symm)
  rw [← same'] at cy
  have sz : z ≤ u-s := by omega
  have sy : y ≤ u-s := by
    have q := congrArg List.length same'
    rw [size bound,part,List.length_take,List.length_drop] at q
    have := e.bound
    omega
  have eq := prefixes left.can su bound sz sy (cz.trans cy.symm)
  subst y
  exact ⟨same',same_bar b e lj rj lm rm same' lz rz ly ry⟩

end Burnside253.Paths.Track.Transport
