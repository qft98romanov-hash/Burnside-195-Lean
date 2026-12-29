-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextNoLong
import Burnside253.WindowBridge

/-! A long reading in one circuit forces a rigid rotation. End that
rotation at the first wrong letter on the current line. The preceding
eleven periods recognize the line and ten provide a separator. -/
namespace Burnside253.Windows
open BurnsideOdd Geometry
variable {α : Type} {D : Roots α} {W a P : List α}

private theorem strictly_longer (hw : Primitive W) (pw' : FracPower W P)
    (pa : FracPower a P) (fit : P.length ≤ W.length) (big : 11*a.length ≤ P.length) :
    11*a.length < W.length := by
  by_contra! bad
  obtain ⟨r,e⟩ := Sec72.eq_rotate_pow_of_frac (k:=1) pw' (by omega)
  obtain ⟨s,f⟩ := Sec72.eq_rotate_pow_of_frac (k:=11) pa (by omega)
  rw [S41.pow_one] at e
  have := L515.primitive_rotate hw r _ _ (e.symm.trans f)
  omega

theorem Roots.rigid_of_long (D : Roots α) (hw : Primitive W) (ha : a ∈ D.set)
    (pw' : FracPower W P) (pa : FracPower a P) (fit : P.length ≤ W.length)
    (big : 11*a.length ≤ P.length) : ∃ j, j < W.length ∧ Rigid D (W.rotate j) := by
  classical
  have span := strictly_longer hw pw' pa fit big
  have pos := (D.primitive _ ha).length_pos
  obtain ⟨r,hr⟩ := pw'.letters
  obtain ⟨q,hq⟩ := pa.letters
  let x := lineOf W hw r
  let y := lineOf a (D.primitive _ ha) q
  have cur : D.family.current y := ⟨_,ha,q,rfl⟩
  have bad : ∃ i, x.letter i ≠ y.letter i := by
    by_contra! all
    have e : W.length = a.length := congrArg Line.p (Line.ext all)
    omega
  let j := Nat.find bad
  have wrong : x.letter j ≠ y.letter j := Nat.find_spec bad
  have past : 11*a.length ≤ j := by
    by_contra! lt
    apply wrong
    apply Option.some.inj
    exact (lineOf_pw hw r j).trans ((hr j (by omega)).symm.trans
      ((hq j (by omega)).trans (lineOf_pw (D.primitive _ ha) q j).symm))
  let Z := W.rotate (r+j+1)
  let s := W.length-1-11*a.length
  have len : Z.length = s+11*a.length+1 := by
    unfold Z s
    rw [List.length_rotate]
    omega
  obtain ⟨z,live,pz,atZ⟩ := D.translate cur (j-11*a.length) s
  have val (t : ℕ) (ht : t ≤ 11*a.length) :
      Z[s+t]? = some (x.letter (j-11*a.length+t)) := by
    rw [← pw_of_lt (by omega)]
    unfold Z x
    rw [Sec72.pw_rotate,lineOf_pw,
      show s+t+(r+j+1) = r+(j-11*a.length+t)+W.length by unfold s;omega,pw_add_length]
  have read (t : ℕ) (ht : t < 11*a.length) : Z[s+t]? = some (z.letter (s+t)) := by
    rw [atZ,val t ht.le]
    exact congrArg some (not_not.mp (Nat.find_min bad (show j-11*a.length+t < j by omega)))
  have blocked : Z[s+11*a.length]? ≠ some (z.letter (s+11*a.length)) := by
    rw [atZ,val _ le_rfl,Nat.sub_add_cancel past]
    exact fun e => wrong (Option.some.inj e)
  refine ⟨(r+j+1)%W.length,Nat.mod_lt _ hw.length_pos,?_⟩
  rw [List.rotate_mod]
  change Rigid D Z
  constructor
  · let V := (Z.drop s).take (10*a.length)
    have size : V.length = 10*a.length := by
      unfold V
      rw [List.length_take,List.length_drop]
      omega
    have frac : FracPower a V := by
      apply fracPower_of_letters pos (ρ:=q+(j-11*a.length))
      intro t ht
      rw [size] at ht
      unfold V
      rw [List.getElem?_take_of_lt ht,List.getElem?_drop,read _ (by omega),atZ]
      unfold y
      rw [lineOf_pw,Nat.add_assoc]
    obtain ⟨i,e⟩ := Sec72.eq_rotate_pow_of_frac frac size
    refine ⟨_,D.rotate _ ha i,?_⟩
    rw [← e]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · intro b hb fr
    obtain ⟨k,hk⟩ := fr.letters
    let u := lineOf b (D.primitive _ hb) k
    have live' : D.family.current u := ⟨_,hb,k,rfl⟩
    have text (i : ℕ) (hi : i < Z.length) : Z[i]? = some (u.letter i) :=
      (hk i hi).trans (lineOf_pw (D.primitive _ hb) k i).symm
    have match' : Match z u s (11*a.length) := by
      intro i lo hi
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact Option.some.inj ((read t (by omega)).symm.trans (text _ (by omega)))
    have same : z = u := by
      by_contra ne
      have small := (overlap live live' ne match').1
      rw [show z.p = a.length from pz] at small
      exact lt_irrefl _ small
    exact blocked (same.symm ▸ text _ (by omega))


/-- Absence of rigid rotations bounds every reading fitting into
a single circuit, in every phase. -/
theorem Roots.short_of_no_rigid (D : Roots α) (hw : Primitive W)
    (none : ∀ j, j < W.length → ¬Rigid D (W.rotate j))
    (ha : a ∈ D.set) (pw' : FracPower W P) (pa : FracPower a P)
    (fit : P.length ≤ W.length) : P.length < 11*a.length := by
  by_contra! long
  obtain ⟨j,hj,hit⟩ := D.rigid_of_long hw ha pw' pa fit long
  exact none j hj hit

/-- Formulation in terms of the rank's literal power test. -/
theorem Roots.free_of_no_rigid (D : Roots α) (hw : Primitive W)
    (none : ∀ j, j < W.length → ¬Rigid D (W.rotate j)) (i : ℕ) :
    Sec72.Free D.set 11 (W.rotate i) := by
  intro b hb sub
  have pw' : FracPower W (List.replicate 11 b).flatten :=
    S44b.frac_of_rotate i ⟨1,by rwa [S41.pow_one]⟩
  have fit := sub.length_le
  rw [List.length_rotate] at fit
  exact (D.short_of_no_rigid hw none hb pw' ⟨11,List.infix_refl _⟩ fit).ne
    (length_flatten_replicate ..)

theorem Roots.rigid_of_not_free (D : Roots α) (hw : Primitive W)
    {i : ℕ} (bad : ¬Sec72.Free D.set 11 (W.rotate i)) :
    ∃ j, j < W.length ∧ Rigid D (W.rotate j) := by
  by_contra! none
  exact bad (D.free_of_no_rigid hw none i)

end Burnside253.Windows
