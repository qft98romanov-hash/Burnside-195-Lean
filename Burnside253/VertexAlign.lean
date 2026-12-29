-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexMiddle
import Burnside253.CornerMixed

/-! Compare a marked pair through gates of length ten periods.
A gate can fall just inside the next mark. In that case its own
periodic reading, extended from a full common period, transmits
the letter that blocks extension of the next mark. -/
namespace Burnside253.Paths.Track.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {F : Roots (Fin m × Bool)} {I J L R : Span} {p q a b c d : ℕ}
    {U V A B P Q P' Q' : Wd m} {x y : Line (Fin m × Bool)}
local notation "cv" => T.toTower.cls k

/-- Equality at corresponding positions inside the marked anchors. -/
def Anchor (U V : Wd m) (a b p : ℕ) : Prop :=
  ∀ t, t < p → U[a+t]? = V[b+t]?

theorem anchor (hu : Pair.Cut U A P) (hv : Pair.Cut V A P') (len : p ≤ A.length) :
    Anchor U V P.length P'.length p := by
  obtain ⟨X,ux⟩ := hu
  obtain ⟨Y,vy⟩ := hv
  intro t ht
  rw [ux,vy,at_middle _ _ _ (ht.trans_le len),at_middle _ _ _ (ht.trans_le len)]

theorem Anchor.symm (h : Anchor U V a b p) : Anchor V U b a p := fun i hi => (h i hi).symm

theorem Anchor.phase (h : Anchor U V a b p)
    (hx : Run U x I.start I.stop) (hy : Run V y J.start J.stop)
    (px : x.p = p) (py : y.p = p)
    (la : I.start ≤ a) (ra : a+p ≤ I.stop) (lb : J.start ≤ b) (rb : b+p ≤ J.stop)
    {i j : ℕ} (eq : i+b=j+a) : x.letter i = y.letter j := by
  have same := Line.phase (l:=a) (r:=b) (px.trans py.symm) (by
    intro t ht
    exact Option.some.inj ((hx.at_pos (a+t) (by omega) (by omega)).symm.trans
      ((h t (by omega)).trans (hy.at_pos (b+t) (by omega) (by omega)))))
  have pos : 1 ≤ p := px ▸ x.pos
  have lower : a ≤ a*p := by simpa using Nat.mul_le_mul_left a pos
  have at' := same (i+a*p-a)
  rw [show a+(i+a*p-a)=i+a*x.p by rw [px];omega,
    show b+(i+a*p-a)=j+a*y.p by rw [py];omega,periodic_add_mul x.periodic,
    periodic_add_mul y.periodic] at at'
  exact at'

theorem Anchor.inside (h : Anchor U V a b p) (u : Bar F U p I) (v : Bar F V p J)
    (la : I.start ≤ a) (ra : a+p ≤ I.stop) (lb : J.start ≤ b) (rb : b+p ≤ J.stop)
    {i j : ℕ} (eq : i+b=j+a) (li : I.start ≤ i) (ri : i < I.stop)
    (lj : J.start ≤ j) (rj : j < J.stop) : U[i]? = V[j]? := by
  obtain ⟨_,_,_,px,hx⟩ := u
  obtain ⟨_,_,_,py,hy⟩ := v
  rw [hx.at_pos _ li ri,hy.at_pos _ lj rj,h.phase hx hy px py la ra lb rb eq]

/-- The signed distance between two anchors, and the literal text
between them in case the first precedes the second. -/
theorem interval (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (ga : Pair.Gate (T.Can k) A) (gb : Pair.Gate (T.Can k) B)
    (pu : Pair.Cut U A P) (pv : Pair.Cut V A P')
    (qu : Pair.Cut U B Q) (qv : Pair.Cut V B Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q) :
    P.length+Q'.length = P'.length+Q.length ∧
      ∀ i j : ℕ, i+P'.length=j+P.length → P.length ≤ i → i < Q.length →
        U[i]? = V[j]? := by
  rcases le_total P'.length Q'.length with le|le
  · obtain ⟨H,eq,eq'⟩ := ga.interval gb u v pu qu pv qv le pl ql
    obtain ⟨X,ux⟩ := qu
    obtain ⟨Y,vy⟩ := qv
    subst Q Q'
    simp only [List.length_append]
    refine ⟨by omega,?_⟩
    intro i j h l r
    rw [ux,vy,List.append_assoc P H,List.append_assoc P' H,
      show i=P.length+(i-P.length) by omega,show j=P'.length+(i-P.length) by omega,
      at_middle _ _ _ (by rw [List.length_append];omega),at_middle _ _ _ (by rw [List.length_append];omega)]
  obtain ⟨H,eq,eq'⟩ := gb.interval ga u v qu pu qv pv le ql pl
  rw [eq,eq',List.length_append,List.length_append]
  exact ⟨by omega,fun _ _ _ _ _ => by omega⟩

/-- Transfer the letter immediately before the central span. -/
theorem Anchor.start_le (h : Anchor U V a b p) (u : Bar F U p I) (v : Bar F V p J)
    (la : I.start ≤ a) (ra : a+p ≤ I.stop) (lb : J.start ≤ b) (rb : b+p ≤ J.stop)
    (seen : ∀ i j : ℕ, i+b=j+a → I.start ≤ i+1 → J.start ≤ j+1 → i < a →
      U[i]? = V[j]?) (start : I.start = 0 → a=b) : b-J.start ≤ a-I.start := by
  by_contra! bad
  have nz : 0<I.start := by by_contra! z; have := start (by omega);omega
  let i := I.start-1
  let j := b-(a-i)
  have e : i+1=I.start := by unfold i;omega
  have pos := v.pos
  have eq : i+b=j+a := by unfold j;omega
  obtain ⟨_,_,_,px,hx⟩ := u
  obtain ⟨_,_,_,py,hy⟩ := v
  apply hx.left _ e
  rw [seen i j eq (by omega) (by omega) (by omega),hy.at_pos _ (by omega) (by omega),
      h.phase hx hy px py la ra lb rb eq]

theorem Anchor.stop_le (h : Anchor U V a b p) (u : Bar F U p I) (v : Bar F V p J)
    (la : I.start ≤ a) (ra : a+p ≤ I.stop) (lb : J.start ≤ b) (rb : b+p ≤ J.stop)
    (seen : ∀ i j : ℕ, i+b=j+a → i ≤ I.stop → j ≤ J.stop → a ≤ i →
      U[i]? = V[j]?) : J.stop-b ≤ I.stop-a := by
  by_contra! bad
  let j := b+(I.stop-a)
  have eq : I.stop+b=j+a := by unfold j;omega
  obtain ⟨_,_,_,px,hx⟩ := u
  obtain ⟨_,_,_,py,hy⟩ := v
  apply hx.right
  rw [seen I.stop j eq le_rfl (by omega) (by omega),hy.at_pos _ (by omega) (by omega),
      h.phase hx hy px py la ra lb rb eq]

/-- The distances from the first gate to its right endpoint and from
the second gate to its left endpoint are preserved simultaneously. -/
theorem align (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (ga : Pair.Gate (T.Can k) A) (gb : Pair.Gate (T.Can k) B)
    (pu : Pair.Cut U A P) (pv : Pair.Cut V A P')
    (qu : Pair.Cut U B Q) (qv : Pair.Cut V B Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q)
    (l : Bar F U p I) (l' : Bar F V p J) (r : Bar F U q L) (r' : Bar F V q R)
    (ord : I.start < L.start) (ord' : J.start < R.start)
    (lu : I.start ≤ P.length) (lu' : P.length+p ≤ I.stop)
    (lv : J.start ≤ P'.length) (lv' : P'.length+p ≤ J.stop)
    (ru : L.start ≤ Q.length) (ru' : Q.length+q ≤ L.stop)
    (rv : R.start ≤ Q'.length) (rv' : Q'.length+q ≤ R.stop)
    (len : p ≤ A.length) (len' : q ≤ B.length) :
    I.stop-P.length=J.stop-P'.length ∧ Q.length-L.start=Q'.length-R.start := by
  obtain ⟨eq,copy⟩ := interval u v ga gb pu pv qu qv pl ql
  have a := anchor pu pv len
  have b := anchor qu qv len'
  have left : ∀ i j : ℕ, i+Q'.length=j+Q.length → L.start ≤ i+1 → R.start ≤ j+1 →
      i < Q.length → U[i]? = V[j]? := by
    intro i j same low low' hi
    by_cases le : P.length ≤ i
    · exact copy i j (by omega) le hi
    exact a.inside l l' lu lu' lv lv' (by omega) (by omega) (by omega) (by omega) (by omega)
  have endL := l.order r ord
  have endR := l'.order r' ord'
  have right : ∀ i j : ℕ, i+P'.length=j+P.length → i ≤ I.stop → j ≤ J.stop →
      P.length ≤ i → U[i]? = V[j]? := by
    intro i j same low low' hi
    by_cases le : i < Q.length
    · exact copy i j same hi le
    exact b.inside r r' ru ru' rv rv' (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨le_antisymm ?_ (a.stop_le l l' lu lu' lv lv' right),
    le_antisymm ?_ (b.start_le r r' ru ru' rv rv' left (by omega))⟩
  · apply a.symm.stop_le l' l lv lv' lu lu'
    intro i j h il jl hi
    exact (right j i (by omega) jl il (by omega)).symm
  · apply b.symm.start_le r' r rv rv' ru ru' _ (by omega)
    intro i j h il jl hi
    exact (left j i (by omega) jl il (by omega)).symm

end Burnside253.Paths.Track.Bridge
