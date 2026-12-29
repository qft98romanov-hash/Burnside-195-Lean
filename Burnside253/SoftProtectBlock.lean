import Burnside253.SideGridReadersAll
-- SPDX-License-Identifier: GPL-3.0-only

/-! A second blocker in the absorption case. If the suffix Y survives,
the predecessor of the reversed seam is present on both sides of the
free reduction. A reading through K cannot recover that letter. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {j : ℕ} {K J H : Wd m} {z : Line (Fin m × Bool)}
namespace Protect

theorem reader_before_end {z : Line (Fin m × Bool)} {j : ℕ}
    (cz : (nextRoots T one).family.current z) (r : Reads X z i j) (early : i < P.length)
    (fixed : P++x <+: X)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length) : j < P.length+x.length := by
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





theorem last_ne {b c : Fin m × Bool}
    (red : FreeGroup.reduce (((J++[b])++invRev (H++[c]))++V) =
      ((J++[b])++invRev (H++[c]))++V) : b ≠ c := by
  rintro rfl
  have drop : FreeGroup.reduce (((J++[b])++invRev (H++[b]))++V) =
      FreeGroup.reduce ((J++invRev H)++V) := by
    apply FreeGroup.reduce.sound
    simp only [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group
  have l : (FreeGroup.reduce ((J++invRev H)++V)).length ≤ ((J++invRev H)++V).length :=
    FreeGroup.reduce.red.length_le
  rw [←drop,red] at l
  simp only [List.length_append,List.length_singleton,FreeGroup.invRev_length] at l
  omega

theorem block {b c : Fin m × Bool}
    (ne : b ≠ c) (rt : Selection.Root T k a)
    (pw : FracPower a ([c]++K))
    (cz : (nextRoots T one).family.current z)
    (rd : Reads (J++[b]++K++R) z i j)
    (early : i ≤ J.length) (wide : J.length+1+11*z.p ≤ j) :
    K.length < 11*z.p := by
  by_contra! large
  obtain ⟨x,cx,px,align⟩ := (nextRoots T one).translate cz J.length 0
  obtain ⟨v,copy⟩ := (frac_iff rt.prim [] ([c]++K) []).mp pw
  let y := lineOf a rt.prim v
  have cy : (nextRoots T one).family.current y := ⟨a,rt,v,rfl⟩
  have orig (t : ℕ) (ht : t < 1+11*z.p) :
      ([b]++K)[t]? = some (x.letter t) := by
    have f := rd.at_pos (J.length+t) (by omega) (by omega)
    rw [List.append_assoc J [b] K,at_middle J ([b]++K) R
      (by rw [List.length_append,List.length_singleton];omega)] at f
    simpa only [Nat.zero_add] using f.trans (congrArg some (align t).symm)
  have ref (t : ℕ) (ht : t < 1+11*z.p) :
      ([c]++K)[t]? = some (y.letter t) := by
    simpa only [List.nil_append,List.append_nil] using
      copy.at_pos t (by simp) (by simp only [List.length_nil,List.length_append,List.length_singleton];omega)
  have common : Match x y 1 (11*z.p) := by
    intro t low hi
    apply Option.some.inj
    rw [←orig _ hi,←ref _ hi,List.getElem?_append_right (by simpa using low),
      List.getElem?_append_right (by simpa using low)]
    rfl
  have eq : x=y := by
    by_contra bad
    have := (Geometry.overlap cx cy bad common).1
    omega
  have f := orig 0 (by omega)
  rw [eq,←ref _ (by omega)] at f
  exact ne (by simpa using f)

theorem short_reversed
    (rt : Selection.Root T k a)
    (pw : FracPower a (invRev B++K))
    (red : FreeGroup.reduce ((L++B)++V) = (L++B)++V)
    (nonempty : B ≠ [])
    (cz : (nextRoots T one).family.current z)
    (rd : Reads (L++K++R) z i j)
    (early : i < L.length) (wide : L.length+11*z.p ≤ j) :
    K.length < 11*z.p := by
  rcases List.eq_nil_or_concat L with e|⟨J,b,e⟩
  · rw [e,List.length_nil] at early;omega
  rw [e,List.concat_eq_append] at red rd early wide
  rw [List.length_append,List.length_singleton] at early wide
  rcases List.eq_nil_or_concat (invRev B) with f|⟨H,c,f⟩
  · have := congrArg invRev f
    rw [FreeGroup.invRev_invRev] at this
    exact False.elim (nonempty this)
  rw [List.concat_eq_append] at f
  rw [f, List.append_assoc] at pw
  have e' : B = invRev (H++[c]) := by rw [←f,FreeGroup.invRev_invRev]
  rw [e'] at red
  apply block (last_ne red) rt _ cz rd (by omega) wide
  exact Sec72.fracPower_infix pw List.infix_append_right

end Protect
end Burnside253.Paths.Track
