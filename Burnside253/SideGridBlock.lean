-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridPrefix
import Burnside253.NextWindowHub

/-! A long reading on a fixed extension cannot start inside the visible
left shoulder of a prepared product. At most 32 periods fit on the shoulder,
10 on the absorbed side, and an overlap of 11 with the old maximal
reading is impossible. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N M z f c π d i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O X Y : Config m} {U V W F G P Q D x y a E : Wd m}
    {H : Grid} {I : Span}

theorem GridSlice.no_start (s : GridSlice O.w Y.w c π d)
    (pre : U <+: X.w) (src : U <+: O.w)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (full : U.length ≤ π+(d-c))
    (fixed : P++x <+: X.w)
    (gap : P=U++D) (small : Fits (nextRoots T one).set 20 D)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length)
    (mark : Bar (nextRoots T one) X.w j I) (big : Square.Rich (nextRoots T one) X.w j I)
    (start : π ≤ I.start) (early : I.start < U.length) : False := by
  have cut := s.of_prefix (e:=c+(U.length-π)) pre src (by omega) (by omega) (by omega)
  obtain ⟨z,cz,rfl,r,t,loT,hiT,clean⟩ := big
  have rd := r.toReads.restrict (a:=I.start) (b:=min I.stop U.length)
    le_rfl (by unfold Span.stop;omega) (by omega)
  have first := cut.short stream eq lo (by omega) cz rd start (by omega)
  have clip : U.length ≤ t+22*z.p := by
    by_contra! long
    have positive := z.pos
    exact cut.short_clean stream eq lo (by omega) cz rd start (by omega) clean (by omega) (by omega) (by omega)
  obtain ⟨R,e⟩ := fixed
  have rr : Reads (U++D++(x++R)) z I.start I.stop := by
    rw [←List.append_assoc,←gap,e]
    exact r.toReads
  have second := inside small cz rr
  have len : P.length = U.length+D.length := by rw [gap,List.length_append]
  have pos := z.pos
  have beyond : P.length+10*z.p ≤ t+47*z.p := by unfold Span.stop at *; omega
  obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
    mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
  have same : SamePrefix X.w (P++(x++E++y)++Q) (P.length+x.length) := by
    intro t lt
    have b : t < (P++x).length := by rwa [List.length_append]
    have e' : P++(x++E++y)++Q = (P++x)++(E++y++Q) := by simp only [List.append_assoc]
    rw [← e,e',List.getElem?_append_left b,List.getElem?_append_left b]
  have p0 := u.pos
  have rd' := (r.toReads.restrict (a:=I.start) (b:=min I.stop (P.length+x.length))
    le_rfl (by omega) (by omega)).copy same (by omega) (by simp only [List.length_append];omega)
  have agree : Match u z P.length (min I.stop (P.length+x.length) - P.length) :=
    run.common rd' le_rfl (by omega) (by simp only [List.length_append];omega) le_rfl
  have uz : u=z := by
    by_contra ne
    have o := Geometry.overlap cu cz ne agree
    have o' := Geometry.overlap cz cu (Ne.symm ne) agree.symm
    have lim : t+47*z.p ≤ min I.stop (P.length+x.length) := by omega
    have cl := (z.clean_mul t 47).mpr clean
    have := agree.symm.clean_right cz cu (Ne.symm ne) (by omega : t+47*z.p ≤ _) cl
    omega
  subst z
  have := run.contains rd' (by simp only [List.length_append];omega) (by omega)
  omega

theorem Index.no_start (iy : Index (nextRoots T one) M q X)
    (s : GridSlice O.w Y.w c π d)
    (pre : U <+: X.w) (src : U <+: O.w)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (full : U.length ≤ π+(d-c))
    (fixed : P++x <+: X.w)
    (gap : P=U++D) (small : Fits (nextRoots T one).set 20 D)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length)
    (after : On M i) (start : π ≤ (X.s i).start) (early : (X.s i).start < U.length) :
    False := by
  obtain ⟨u,hit,sp,per⟩ := iy.label after
  have mark : Bar (nextRoots T one) X.w (q i) (X.s i) := by
    rw [sp,per]
    exact Square.marked_bar hit
  exact s.no_start pre src stream eq lo hi full fixed gap small mx root pw wide mark
    (iy.rich after) start early

end Burnside253.Paths.Track


