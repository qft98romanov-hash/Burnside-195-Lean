-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftProtectBlock
import Burnside253.SoftOpposite


/-! Both contacts contain at least two periods. Their total length
ensures that one contains six periods for the canonical splice. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {K J H Y S : Wd m}

namespace Protect
open Square (Span Bar)
theorem no_reversed_reader
    (reader : ArmReader T one X U)
    (fixed : P++x <+: X)
    (pe : P=U++A++K++D)
    (first : Fits (nextRoots T one).set 20 A)
    (last : Fits (nextRoots T one).set 20 D)
    (red : FreeGroup.reduce ((U++A++B)++V) = (U++A++B)++V)
    (nonempty : B ≠ [])
    (rev : FracPower (invRev a) (invRev B++K))
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length) (full : 31*a.length ≤ x.length)
    (blocker : ∀ b S, Selection.Root T k b → FracPower b K → FracPower b S →
        2*b.length ≤ K.length → 2*b.length ≤ S.length →
        (6*b.length ≤ K.length ∨ 6*b.length ≤ S.length) → S.length ≤ 11*a.length →
        S <+: x++E++y → False) : False := by
  obtain ⟨z,i,j,cz,r,early,cheap,protect,big⟩ := reader
  have plen := congrArg List.length pe
  simp only [List.length_append] at plen
  have left := reader_end cz r (by omega) fixed mx root pw wide
  have inx := reader_before_end cz r (by omega) fixed mx root pw wide
  have enough : U.length + 33*z.p ≤ j ∨ i+43*z.p ≤ P.length := by
    rcases protect with long|long|block
    · exact .inl (by omega)
    · exact .inl (by omega)
    obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
      mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
    have bar : Square.Bar (nextRoots T one) (P++(x++E++y)++Q) a.length ⟨P.length,(x++E++y).length⟩ :=
      Bar.of_long (by dsimp;simp only [List.length_append];omega) cu pu run
    have pre : P++x <+: P++(x++E++y)++Q := ⟨E++y++Q,by simp only [List.append_assoc]⟩
    obtain ⟨I,guard,high,start⟩ := retainSoft31 bar rfl pre fixed full (by simp only [Square.Span.stop,List.length_append];omega)
    exact .inr (start ▸ block _ _ guard high (by omega))
  have small : j < P.length + 11*a.length := by
    let d := 11*a.length
    have cat : (x.take d)++(x.drop d++E)++y=x++E++y := by rw [← List.append_assoc,List.take_append_drop]
    have pref : P++x.take d <+: X :=
      (show P++x.take d <+: P++x from ⟨x.drop d,by rw [List.append_assoc,List.take_append_drop]⟩).trans fixed
    have len : (x.take d).length = 11*a.length := by rw [List.length_take];unfold d;omega
    have := reader_before_end (E:=x.drop d++E) (y:=y) cz r (by omega) pref
      (by rw [cat];exact mx) root (by rw [cat];exact pw) len.ge
    omega
  obtain ⟨R,e⟩ := fixed
  have rd : Reads (U++A++K++(D++x++R)) z i j := by
    rw [←e,pe] at r
    simpa only [List.append_assoc] using r
  have s := inside (P:=U) (Q:=K++(D++x++R)) first cz
    (show Reads (U++A++(K++(D++x++R))) z i j from by
      simpa only [List.append_assoc] using rd)
  have d := inside (P:=U++A++K) (Q:=x++R) last cz
    (show Reads (U++A++K++D++(x++R)) z i j from by
      simpa only [List.append_assoc] using rd)
  simp only [List.length_append] at d
  have p := z.pos
  have short := short_reversed (root.inverse le_rfl) rev red nonempty cz rd
    (by rw [List.length_append];omega) (by rw [List.length_append];omega)
  have sum : P.length + 12*z.p ≤ j + K.length := by omega
  have long : 2*z.p ≤ K.length := by omega
  have out : P.length+2*z.p ≤ j := by omega
  have reached : (U++A).length+K.length ≤ j := by rw [List.length_append];omega
  obtain ⟨b,hb,t,rfl⟩ := cz
  change 2*b.length ≤ K.length at long
  change P.length + 12*b.length ≤ j + K.length at sum
  change P.length+2*b.length ≤ j at out
  have kr : FracPower b K :=
    (frac_iff ((nextRoots T one).primitive _ hb) (U++A) K (D++x++R)).mpr
      ⟨t,rd.restrict (by rw [List.length_append];omega) (by omega) reached⟩
  let S := x.take (j-P.length)
  have len : S.length = j-P.length := by unfold S;rw [List.length_take];omega
  have xr : FracPower b S := by
    have f : Reads (P++S++(x.drop (j-P.length)++R))
        (lineOf b ((nextRoots T one).primitive _ hb) t) i j := by
      rw [←e] at r
      unfold S
      simpa only [List.append_assoc,←List.append_assoc (x.take (j-P.length)),
        List.take_append_drop] using r
    exact (frac_iff ((nextRoots T one).primitive _ hb) P S _).mpr
      ⟨t,f.restrict (by omega) (by omega) (by omega)⟩
  exact blocker b S hb kr xr long (by omega) (by omega) (by omega)
    ((List.take_prefix _ x).trans ((List.prefix_append _ E).trans (List.prefix_append _ y)))

end Protect
end Burnside253.Paths.Track
