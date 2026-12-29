-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearArm
import Burnside253.NextNoMark
import Burnside253.ClearKeepBase

/-! Project mark intervals to retained substrings. A projected mark
strictly inside the copy stays maximal and keeps its clean phase. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N j i s l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U W X Z : Wd m}

section
variable {α : Type} {D : Roots α} {P Q : List α} {a b u v : ℕ} {x : Line α}

private theorem move_read (cy : D.family.current x) (rd : Reads P x a b)
    (lo : l ≤ a) (hi : b ≤ r) (fits : s+(r-l) ≤ Q.length)
    (same : ∀ j, j < r-l → P[l+j]? = Q[s+j]?) :
    ∃ z, D.family.current z ∧ z.p=x.p ∧ Reads Q z (s+(a-l)) (s+(b-l)) := by
  have := rd.order
  obtain ⟨z,cz,pz,az⟩ := D.translate cy l s
  refine ⟨z,cz,pz,by omega,by omega,?_⟩
  intro i li ri
  have e := same (i-s) (by omega)
  have f := az (i-s)
  rw [Nat.add_sub_of_le (show s ≤ i by omega)] at e f
  rw [← e,f,rd.at_pos _ (by omega) (by omega)]

def armMark (D : Roots α) (Z : List α) (l r a b : ℕ) : Prop :=
  l ≤ a ∧ a < b ∧ b ≤ r ∧ ∃ z, D.family.current z ∧
    (l < a → b < r → Marks.marked D.family Z a b) ∧ Reads Z z a b

private theorem project_mark (mk : Marks.marked D.family P a b)
    (low : l ≤ u) (high : v ≤ r) (uv : u < v) (hit : a < v) (meet : u < b)
    (fits : s+(r-l) ≤ Q.length) (same : ∀ j, j < r-l → P[l+j]? = Q[s+j]?) :
    ∃ L R, armMark D Q s (s+(r-l)) L R ∧ L < s+(v-l) ∧ s+(u-l) < R := by
  obtain ⟨z,mem,rfl,rfl⟩ := mk
  have good := Marks.mem_iff.mp mem
  have := good.long
  have := z.line.pos
  have rd := good.run.toReads.restrict (a:=max l z.start) (b:=min r z.stop)
    (by omega) (by omega) (by omega)
  obtain ⟨y,cy,py,ry⟩ := move_read good.current rd (by omega) (by omega) fits same
  refine ⟨_,_,⟨by omega,by omega,by omega,y,cy,?_,ry⟩,by omega,by omega⟩
  intro ilo ihi
  have la : l < z.start := by omega
  have br : z.stop < r := by omega
  rw [Nat.max_eq_right la.le,Nat.min_eq_right br.le]
  exact copy_inside ⟨z,mem,rfl,rfl⟩ la br fits same
end


private theorem eq_subscript {α : Type} {P Q : List α} {i : ℕ} (sub : P <+: Q) (hi : i < P.length) :
    Q[i]? = P[i]? := by
  obtain ⟨R,eq⟩ := sub
  rw [←eq,List.getElem?_append_left hi]

theorem Records.copy_pair [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : i ∈ active N (Incoming.solve A n)) (early : (O.s i).start ≤ s)
    (fits : s+(r-l) ≤ U.length) (bound : r ≤ Z.length)
    (same : ∀ j, j < r-l → Z[l+j]? = O.w[s+j]?) :
    PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
  have hdr := h.clear_left ix tg fixed pre src on early
  intro x y a b cx cy lo mid hi rx ry
  obtain ⟨x',cx',px',rx'⟩ := move_read cx rx lo (by omega) (fits.trans src.length_le) same
  obtain ⟨y',cy',py',ry'⟩ := move_read cy ry (by omega) hi (fits.trans src.length_le) same
  have vx := x.pos
  have vy := y.pos
  rw [show s+(a+10*x.p-l) = s+(a-l)+10*x'.p by omega] at rx'
  rw [show s+(b+10*y.p-l) = s+(b-l)+10*y'.p by omega] at ry'
  obtain ⟨L,R,mk,lm,rm⟩ := hdr _ _ _ _ cx' cy' (by omega) (by omega) (by omega) rx' ry'
  have work {P} (pf : U <+: P) (m : Marks.marked (nextRoots T one).family P L R) :
      ∃ H J, armMark (nextRoots T one) Z l r H J ∧ H < b+10*y.p ∧ a < J := by
    have sub (j) (hj : j < s+(r-l)-s) : P[s+j]? = Z[l+j]? := by
      rw [same j (by omega),eq_subscript pf (by omega),eq_subscript src (by omega)]
    have out := project_mark (l:=s) (r:=s+(r-l)) (s:=l) m
      (by omega) (by omega) (by omega) lm rm (by omega) sub
    rwa [show l+(s+(r-l)-s) = r by omega,
      show l+(s+(b-l)+10*y'.p-s)=b+10*y.p by omega,
      show l+(s+(a-l)-s)=a by omega] at out
  exact mk.elim (work src) (work pre)


theorem Records.copy_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : i ∈ active N (Incoming.solve A n)) (early : (O.s i).start ≤ s)
    (fits : s+(r-l) ≤ U.length) (bound : r ≤ Z.length)
    (same : ∀ j, j < r-l → Z[l+j]? = O.w[s+j]?)
    (stream : Stream53 T one W) (eq : Z = F++ten W++G)
    (low : F.length ≤ l) (high : r ≤ F.length+10*W.length) :
    ArmWords (nextRoots T one) Z l r 52 (armMark (nextRoots T one) Z l r) ∧
      PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
  have pair := h.copy_pair ix tg fixed pre src on early fits bound same
  refine ⟨⟨?_,?_,pair.adjacent,fun _ _ mark => mark.2.1⟩,pair⟩
  · rintro L R ⟨hl,_,hr,z,cz,long,rd⟩ _ _
    rw [Nat.max_eq_right hl,Nat.min_eq_right hr]
    refine ⟨z,cz,?_,rd⟩
    intro late early
    obtain ⟨q,mq,sq,tq⟩ := long late early
    exact (stream.2 eq q mq (by omega) (by omega)).elim
  intro y cy a b lo hi rd
  obtain ⟨c,root,u,rfl⟩ := cy
  have cp := ((nextRoots T one).primitive _ root).length_pos
  change b < a+52*c.length
  by_cases pos : 0 < W.length
  · let P := Transport.part Z a b
    have size : P.length = b-a := Transport.size rd.bound
    have pc : FracPower c P := by
      apply fracPower_of_letters cp (ρ:=u+a)
      intro j hj
      rw [size] at hj
      unfold P
      rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,
        rd.at_pos _ (by omega) (by omega),lineOf_pw,Nat.add_assoc]
    have pw : FracPower W P := by
      apply fracPower_of_letters pos (ρ:=a-F.length)
      intro j hj
      rw [size] at hj
      unfold P
      rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,eq,
        show a+j = F.length+(a-F.length+j) by omega,
        at_middle F _ G (by rw [ten,length_flatten_replicate];omega),ten,
        Sec72.getElem?_pow (by omega)]
    have := stream.1 root pw pc
    omega
  omega

end Burnside253.Paths.Track

