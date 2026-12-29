-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridReader
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem ArmReader.blocked (reader : ArmReader T one X U)
    (fixed : P++x <+: X)
    (gap : P=U++D) (small : Fits (nextRoots T one).set 40 D)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length) : False := by
  obtain ⟨z,i,j,cz,r,early,first,_,big⟩ := reader
  obtain ⟨R,e⟩ := fixed
  have rr : Reads (U++D++(x++R)) z i j := by
    rw [←List.append_assoc,←gap,e]
    exact r
  have second := inside small cz rr
  have len : P.length = U.length+D.length := by rw [gap,List.length_append]
  have pos := z.pos
  have beyond : P.length+11*z.p < j := by omega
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


theorem ArmReader.unguarded (reader : ArmReader T one X U) (wall : GridGuard T one X U) : False := by
  obtain ⟨P,x,D,E,y,Q,a,fixed,gap,small,mx,root,pw,wide⟩ := wall
  exact reader.blocked fixed gap (small.mono (by decide)) mx root pw wide

theorem ArmReader.blocked_right (reader : ArmReader T one (invRev Z) (invRev V))
    (fixed : y++Q <:+ Z)
    (gap : Q=D++V) (small : Fits (nextRoots T one).set 40 D)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ y.length) : False := by
  have hf : Fits (nextRoots T one).set 40 (invRev D) := by
    intro b hb R sub f
    have hh := small _ (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev f)
    simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh
  have rev := reverse_occ one rfl mx
  have fv := fracPower_invRev pw
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
  refine reader.blocked ?_ ?_ hf rev (root.inverse le_rfl) fv
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];exact wide)
  · obtain ⟨J,eq⟩ := fixed
    exact ⟨invRev J,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append]⟩
  · rw [gap,FreeGroup.invRev_append]

theorem side_fit60 (f : Sec72.Free (nextRoots T one).set 10 D) :
    Fits (nextRoots T one).set 20 D := by
  intro b hb W h fr
  have := Sec72.Free.bnd (nextRoots T one).rotate hb f W h fr
  omega

end Burnside253.Paths.Track
