-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridReadersJoint
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {K : Wd m}
theorem reader_end {z : Line (Fin m × Bool)} {j : ℕ}
    (cz : (nextRoots T one).family.current z) (r : Reads X z i j) (early : i < P.length)
    (fixed : P++x <+: X)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length) : j < P.length+11*z.p := by
  obtain ⟨R,e⟩ := fixed
  have pos := z.pos
  by_contra! beyond
  obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
    mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
  have same : SamePrefix X (P++(x++E++y)++Q) (P.length+x.length) := by
    intro t lt
    have b : t < (P++x).length := by rwa [List.length_append]
    have e' : P++(x++E++y)++Q = (P++x)++(E++y++Q) := by simp only [List.append_assoc]
    rw [← e,e',List.getElem?_append_left b,List.getElem?_append_left b]
  have p0 := u.pos
  have rd' := (r.restrict (a:=i) (b:=min j (P.length+x.length))
    le_rfl (by omega) (by omega)).copy same (by omega) (by simp only [List.length_append];omega)
  have agree : Match u z P.length (min j (P.length+x.length) - P.length) :=
    run.common rd' le_rfl (by omega) (by simp only [List.length_append];omega) le_rfl
  have uz : u=z := by
    by_contra ne
    have o := Geometry.overlap cu cz ne agree
    have o' := Geometry.overlap cz cu (Ne.symm ne) agree.symm
    omega
  subst z
  have := run.contains rd' (by simp only [List.length_append];omega) (by omega)
  omega



namespace Protect
open Square (Span Bar)
section
variable {q : ℕ} {I : Span}
theorem retainSoft31 {F : Roots (Fin m × Bool)} (bar : Bar F X q I) (st : I.start = P.length)
    (pre : P++Z <+: X) (keep : P++Z <+: A) (wide : 31*q ≤ Z.length)
    (last : P.length+Z.length ≤ I.stop) :
    ∃ J, Bar F A q J ∧ 31*q ≤ J.width ∧ J.start = P.length := by
  have same : SamePrefix X A (P++Z).length := by
    obtain ⟨D,e⟩ := pre
    obtain ⟨E,h⟩ := keep
    intro i hi
    rw [← e,← h,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have can := keep.length_le
  obtain ⟨_,x,cx,px,r⟩ := bar
  rw [st] at r
  have rd := (r.restrict (a:=P.length) (b:=P.length+Z.length) le_rfl (by omega)
    last).copy same (by simp) can
  obtain ⟨e,le,z⟩ := extend_right rd (by
    intro t a
    rw [←same t (by rw [List.length_append];omega)]
    exact r.left t a)
  refine ⟨⟨P.length,e-P.length⟩,Bar.of_long ?_ cx px ?_,?_,rfl⟩
  · change 11*q ≤ e-P.length;omega
  · change Run A x P.length (P.length + (e-P.length))
    rw [Nat.add_sub_of_le (by omega)]
    exact z
  · change 31*q ≤ e-P.length;omega


end

end Protect

theorem ArmReader.inside_tail (reader : ArmReader T one X U)
    (fit : Fits (nextRoots T one).set 20 D) (fit' : Fits (nextRoots T one).set 20 A)
    (cut : U++D++K++A <+: X) (len : P.length ≤ (U++D++K++A).length) (earlyP : U.length ≤ P.length)
    (fixed : P++x <+: X)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y)) (wide : 31*a.length ≤ x.length) :
    ∃ x B, (nextRoots T one).family.current x ∧ U++D = B++[x.letter 0] ∧
      2*x.p < K.length ∧ ∀ t, t < min K.length (11*x.p) → K[t]? = some (x.letter (1+t)) := by
  obtain ⟨z,i,j,cz,r,early,first,guarded,big⟩ := reader
  have last := reader_end cz r (early.trans_le earlyP) fixed mx root pw (by omega)
  have enough : U.length + 33*z.p ≤ j ∨ i+43*z.p ≤ P.length := by
    rcases guarded with long|long|block
    · exact .inl (by omega)
    · exact .inl (by omega)
    obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
      mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
    have bar : Square.Bar (nextRoots T one) (P++(x++E++y)++Q) a.length ⟨P.length,(x++E++y).length⟩ :=
      Square.Bar.of_long (by dsimp;simp only [List.length_append];omega) cu pu run
    have pre : P++x <+: P++(x++E++y)++Q := ⟨E++y++Q,by simp only [List.append_assoc]⟩
    obtain ⟨I,guard,high,start⟩ := Protect.retainSoft31 bar rfl pre fixed wide (by simp only [Square.Span.stop,List.length_append];omega)
    exact .inr (start ▸ block _ _ guard high (by omega))
  obtain ⟨R,cut⟩ := cut
  rw [←cut, List.append_assoc _ A] at r
  have left := inside fit cz
    (show Reads (U++D++(K++(A++R))) z i j from by rwa [←List.append_assoc (U++D) K])
  have right := inside fit' cz
    (show Reads (U++D++K++A++R) z i j from by rw [List.append_assoc _ A];exact r)
  rw [List.append_assoc (U++D) K] at r
  simp only [List.length_append] at len right
  have pos := z.pos
  have bound : (U++D).length+11*z.p < j := by rw [List.length_append];omega
  have st : i < (U++D).length := by rw [List.length_append];omega
  obtain ⟨x,cx,px,al⟩ := (nextRoots T one).translate cz ((U++D).length-1) 0
  simp only [Nat.zero_add] at al
  have last : ∃ B, U++D=B++[x.letter 0] := by
    have f := r.at_pos ((U++D).length-1) (by omega) (by omega)
    rw [List.getElem?_append_left (by omega),← Nat.add_zero ((U++D).length-1),←al] at f
    rw [Nat.add_zero] at f
    rcases List.eq_nil_or_concat (U++D) with e|⟨B,b,e⟩
    · rw [e,List.length_nil] at st;omega
    · rw [e,List.concat_eq_append] at f ⊢
      simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,
        List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
        Option.some.injEq] at f
      exact ⟨B,by rw [f]⟩
  obtain ⟨B,eq⟩ := last
  refine ⟨x,B,cx,eq,by omega,?_⟩
  intro t lt
  have f := r.at_pos ((U++D).length+t) (by omega) (by omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)] at f
  rw [al,show (U++D).length-1+(1+t)=(U++D).length+t by omega]
  exact f


theorem common_impossible {u v : Line (Fin m × Bool)} {J H : Wd m}
    (cu : (nextRoots T one).family.current u) (cv : (nextRoots T one).family.current v)
    (ea : U++A=J++[u.letter 0]) (eb : V++B=H++[v.letter 0])
    (ul : 2*u.p < K.length) (vl : 2*v.p < K.length)
    (f : ∀ t, t < min K.length (11*u.p) → K[t]? = some (u.letter (1+t)))
    (g : ∀ t, t < min K.length (11*v.p) → K[t]? = some (v.letter (1+t)))
    (red : FreeGroup.reduce ((U++A)++invRev (V++B)) = (U++A)++invRev (V++B)) : False := by
  have same : Match u v 1 (min K.length (min (11*u.p) (11*v.p))) := by
    intro t low hi
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le low
    exact Option.some.inj ((f r (by omega)).symm.trans (g r (by omega)))
  have eq : u=v := by
    by_contra ne
    have a := Geometry.overlap cu cv ne same
    have b := Geometry.overlap cv cu (Ne.symm ne) same.symm
    omega
  subst v
  rw [ea,eb,FreeGroup.invRev_append] at red
  have drop : FreeGroup.reduce ((J++[u.letter 0])++(invRev [u.letter 0]++invRev H)) =
      FreeGroup.reduce (J++invRev H) := by
    apply FreeGroup.reduce.sound
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have small : (FreeGroup.reduce (J++invRev H)).length ≤ (J++invRev H).length :=
    FreeGroup.reduce.red.length_le
  rw [drop] at red
  rw [red] at small
  simp only [List.length_append,FreeGroup.invRev_length,List.length_singleton] at small
  omega


end Burnside253.Paths.Track
