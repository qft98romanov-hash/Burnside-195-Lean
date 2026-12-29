import Burnside253.GlueCommon
import Burnside253.GlueBarrier
import Burnside253.GlueFlat

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
variable {m n k N M t j i u r s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}
namespace Index

theorem final_before (X : Config m) (hi : On N i) (st : (X.s i).start ≤ u) :
    ∃ t, i ≤ t ∧ On N t ∧ (X.s t).start ≤ u ∧
      (On N (t+1) → u < (X.s (t+1)).start) := by
  have h := hi.2
  induction h using Nat.decreasingInduction with
  | self =>
    exact ⟨_,le_rfl,hi,st,fun ha => by have := ha.2;omega⟩
  | of_succ j lt ih =>
    by_cases le : (X.s (j+1)).start ≤ u
    · obtain ⟨t,l,r⟩ := ih ⟨by omega,lt⟩ le
      exact ⟨t,by omega,r⟩
    exact ⟨_,le_rfl,hi,st,fun _ => Nat.lt_of_not_ge le⟩

end Index

theorem hidden_two_tens {Z : Wd m} {I : Square.Span}
    (bar : Square.Bar (nextRoots T hn) Z d I) (lg : 47*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      Z = H++ten c++[]++ten e++R ∧ H.length = I.start+11*d ∧
      (H++ten c++[]++ten e).length = I.start+31*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=11*d) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=21*d) (e:=0) bar (by omega)
  have m : H++ten c <+: Z := ⟨U,s.symm⟩
  have n : K <+: Z := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega



end Burnside253.Paths.Track
