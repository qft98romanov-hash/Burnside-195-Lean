-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SpliceFit
import Burnside253.HubClauses
import Burnside253.VertexList
import Burnside253.MirrorFront49


/-! Comparison of the actual complete lists at a common prefix. A
strict end inequality preserves the right blocker. The reverse
comparison rules out inserted marks and hence any change of index. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry Hub
open Square (Span Label span)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m}

namespace Index
variable (ix : Index F N p X) (iy : Index F M q Y)
include ix iy

/-- An ordered copy of an interval starting at b cannot end earlier
than the length of the interval permits. The offsets are in letters. -/
theorem interval_lower {b c l r : ℕ} (hb : 0 < b) (start : b ≤ i)
    (hi : On N i) (hj : On M j)
    (pos : (X.s i).start+r = (Y.s j).start+l)
    (all : ∀ t, b ≤ t → t ≤ i → ∃ u, On M u ∧ c ≤ u ∧
      (X.s t).start+r = (Y.s u).start+l) : c+i ≤ b+j := by
  induction i,start using Nat.le_induction generalizing j with
  | base =>
    obtain ⟨u,hu,le,e⟩ := all b le_rfl le_rfl
    have := (iy.le_start hu hj).mpr (by omega)
    omega
  | succ i h ih =>
    obtain ⟨u,hu,le,e⟩ := all i h (by omega)
    have hi' : On N i := ⟨by omega,by have := hi.2;omega⟩
    have bound := ih hi' hu e (fun t ht lt => all t ht (by omega))
    have upper := (ix.strict hi' hi (Nat.lt_succ_self i)).1
    have test := iy.le_start hj hu
    omega

variable [fx : Forward ix P.length] [fy : Forward iy P.length]
include fx fy

theorem prefix_copy (ex : X.w = P++U) (ey : Y.w = P++W) (hi : On N i)
    (before : (X.s i).stop < P.length) :
    ∃ j, On M j ∧ X.s i = Y.s j ∧ p i = q j := by
  have same : SamePrefix X.w Y.w P.length := by
    intro t ht
    rw [ex,ey,List.getElem?_append_left ht,List.getElem?_append_left ht]
  have reg : Square.Rich F Y.w (p i) (X.s i) := by
    obtain ⟨x,c,eq,run,hit⟩ := ix.rich hi
    exact ⟨x,c,eq,run.copy same before (by rw [ey,List.length_append];omega),hit⟩
  have low : LightL F Y.w (p i) (X.s i) := by
    rcases fx.light i hi before with full|small
    · obtain ⟨x,c,eq,run,hit⟩ := full
      exact .inl ⟨x,c,eq,run.copy same before (by rw [ey,List.length_append];omega),hit⟩
    right
    intro r I bar rich lt
    have earlier := (bar.order (LetterBlock.bar reg) lt).trans before
    have copy : Square.Rich F X.w r I := by
      obtain ⟨x,c,eq,run,hit⟩ := rich
      exact ⟨x,c,eq,run.copy (fun t h => (same t h).symm) earlier
        (by rw [ex,List.length_append];omega),hit⟩
    exact small _ _ (LetterBlock.bar copy) copy lt
  obtain ⟨j,hj,s,t⟩ := fy.covers _ _ reg before low
  exact ⟨j,hj,s.symm,t.symm⟩

private theorem prefix_lower (ex : X.w = P++U) (ey : Y.w = P++W)
    (hi : On N i) (hj : On M j) (before : (X.s i).stop < P.length)
    (s : X.s i = Y.s j) : i ≤ j := by
  have low : 1+i ≤ 1+j := by
    apply ix.interval_lower iy (l:=0) (r:=0) (by decide) hi.1 hi hj (by rw [s])
    intro t ht lt
    have on : On N t := ⟨ht,lt.trans hi.2⟩
    obtain ⟨u,hu,eq,_⟩ := ix.prefix_copy iy ex ey on ((ix.le_stop on hi lt).trans_lt before)
    exact ⟨u,hu,hu.1,by rw [eq]⟩
  omega

theorem prefix_site (ex : X.w = P++U) (ey : Y.w = P++W) (hi : On N i)
    (before : (X.s i).stop < P.length) : On M i ∧ X.s i = Y.s i ∧ p i = q i := by
  obtain ⟨j,hj,s,per⟩ := ix.prefix_copy iy ex ey hi before
  have a := ix.prefix_lower iy ex ey hi hj before s
  have b := iy.prefix_lower ix ey ex hj hi (by rw [← s];exact before) s.symm
  obtain rfl := le_antisymm a b
  exact ⟨hj,s,per⟩

theorem prefix_sites (ex : X.w = P++U) (ey : Y.w = P++W) (hi : On N i)
    (before : (X.s i).stop < P.length) :
    ∀ j, On N j → j ≤ i → On M j ∧ X.s j = Y.s j ∧ p j = q j :=
  fun _ hj le => ix.prefix_site iy ex ey hj ((ix.le_stop hj hi le).trans_lt before)

end Index
namespace Index
variable (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
include ix

/-- No mark meeting a power of the new free period can cover a full
window of length twice that period. The witness of a canonical tenth
power need not be the word being indexed. -/
theorem stop_in_power {d z : ℕ} (ha : NewFree T a) (old : Z ∈ T.Can k)
    (sub : (List.replicate 10 a).flatten <:+: Z)
    (ex : X.w = L++(List.replicate d a).flatten++U)
    (hi : On N i) (start : (X.s i).start ≤ L.length+z) (room : z+2*a.length ≤ d*a.length) :
    (X.s i).stop < L.length+z+2*a.length := by
  by_contra! bad
  obtain ⟨u,hit,s,_⟩ := ix.label hi
  have good := Marks.mem_iff.mp hit
  have st : (X.s i).start = u.start := by rw [s]; rfl
  have en : (X.s i).stop = u.stop := by rw [s];exact Nat.add_sub_of_le good.run.order
  obtain ⟨b,hb,r,line⟩ := good.current
  let A := (List.replicate d a).flatten
  let V := (A.drop z).take (2*a.length)
  have len : V.length = 2*a.length := by
    unfold V A
    rw [List.length_take,List.length_drop,length_flatten_replicate]
    omega
  have fa : FracPower a V :=
    ⟨d,(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  have fb : FracPower b V := by
    apply fracPower_of_letters ((nextRoots T hn).primitive _ hb).length_pos (ρ:=r+(L.length+z))
    intro t ht
    rw [len] at ht
    have bound : z+t < A.length := by unfold A;rw [length_flatten_replicate];omega
    unfold V
    rw [List.getElem?_take_of_lt ht,List.getElem?_drop,← at_middle L A U bound]
    have rd := good.run
    rw [ex,line] at rd
    unfold A
    rw [rd.at_pos _ (by omega) (by omega),lineOf_pw]
    simp only [Nat.add_assoc]
  rw [nextRoots_eq T (Burnside253.Step.withRoots T) hn rfl] at hb
  exact (splice_overlap hn rfl ha.1 ha.2.2 old sub hb fa fb).ne len

end Index
end Burnside253.Paths.Track
