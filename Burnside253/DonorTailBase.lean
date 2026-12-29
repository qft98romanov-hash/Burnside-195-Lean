-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftProtectTwo

/-! The common tail of the two operands, read from their outer ends.
The first alternative is the actual old product triangle. The second
keeps the last turn in the prepared case, so its cuts are literal. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {j p : ℕ} {K H J Y S : Wd m} {z : Line (Fin m × Bool)}

def DonorShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) : Prop :=
  (∃ D₁ D₂ K, T.toTower.Tri k D₁ D₂ M ∧
    Sec72.Free (nextRoots T one).set 10 D₁ ∧ Sec72.Free (nextRoots T one).set 10 D₂ ∧
    X=U++D₁++K ∧ Z=invRev K++D₂++V ∧ FreeGroup.reduce (X++Z)=(U++D₁)++(D₂++V)) ∨
  (∃ P x E y Q a, P++x <+: X ∧ y++Q <:+ Z ∧ Fits (roots (withRoots T) n) 62 E ∧
    Selection.Root T k a ∧ FracPower a (x++E++y) ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    SoftParts T P (x++E++y) Q a U M V)

/-- In this statement the second operand and its arm are already
inverted, while the middle word is in the donor's orientation. -/
def TailWitness (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) (p j : ℕ) : Prop :=
  ∃ D F K, Sec72.Free (nextRoots T one).set 10 D ∧ Sec72.Free (nextRoots T one).set 10 F ∧
    U++D++K <+: X ∧ V++F++K <+: Z ∧
    FreeGroup.reduce ((U++D)++invRev (V++F)) = (U++D)++invRev (V++F) ∧
    T.toTower.cls k M = T.toTower.cls k (D++invRev F) ∧
    21*p ≤ K.length ∧ (U++D++K).length ≤ j

namespace DonorTail

/-- The leftmost clean position in the donor reading limits contact
with the old root even when that root is clipped in the operand. -/
theorem clean_end {z : Line (Fin m × Bool)} {j : ℕ}
    (cz : (nextRoots T one).family.current z) (r : Reads X z i j) (early : i < P.length)
    (fixed : P++x <+: X)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length)
    {t : ℕ} (clean : z.clean t) (late : t+47*z.p ≤ j) :
    t+37*z.p < P.length := by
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
    have enough : t+47*z.p ≤ P.length+x.length := by
      have o := Geometry.overlap cu cz ne agree
      omega
    exact agree.symm.no_clean_right cz cu (Ne.symm ne) (r:=t+47*z.p)
      (by omega) (by omega) ((z.clean_mul t 47).mpr clean)
  subst z
  have := run.contains rd' (by simp only [List.length_append];omega) (by omega)
  omega

/-- Either the tail ends here, or one more free side separates it
from the old seam blocker. The seam itself can start inside the tail. -/
def EndBound (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U D K : Wd m) : Prop :=
  X=U++D++K ∨ ∃ A, Sec72.Free (nextRoots T one).set 10 A ∧ U++D++K++A <+: X ∧
    ∀ {z : Line (Fin m × Bool)} {i j}, (nextRoots T one).family.current z →
      Reads X z i j → i < U.length → ∀ t, z.clean t → t+47*z.p ≤ j →
      t+37*z.p < (U++D++K++A).length

structure Common (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V D F K : Wd m) : Prop where
  fd : Sec72.Free (nextRoots T one).set 10 D
  ff : Sec72.Free (nextRoots T one).set 10 F
  first : U++D++K <+: X
  second : V++F++K <+: Z
  reduced : FreeGroup.reduce ((U++D)++invRev (V++F)) = (U++D)++invRev (V++F)
  cls : T.toTower.cls k M = T.toTower.cls k (D++invRev F)
  left : EndBound T one X U D K
  right : EndBound T one Z V F K

theorem Common.mirror (w : Common T one X Z U M V D F K) :
    Common T one Z X V (invRev M) U F D K := by
  refine ⟨w.ff,w.fd,w.second,w.first,?_,?_,w.right,w.left⟩
  · have e := congrArg invRev w.reduced
    rw [←FreeGroup.reduce_invRev,FreeGroup.invRev_append,FreeGroup.invRev_invRev] at e
    exact e
  rw [T.toTower.cls_invRev,w.cls,←T.toTower.cls_invRev,FreeGroup.invRev_append,FreeGroup.invRev_invRev]

theorem following (cut : L++A <+: X)
    (free : Sec72.Free (nextRoots T one).set 10 A)
    (cost : ∀ l r, i ≤ l → r ≤ j → Geometry.Side (nextRoots T one).family X l r →
      2*r ≤ 2*l+5*p)
    (lo : i ≤ L.length) : 2*min j (L.length+A.length) ≤ 2*L.length+5*p := by
  obtain ⟨R,e⟩ := cut
  apply cost _ _ lo (min_le_left ..)
  rw [←e]
  intro u cu a t line endp
  exact side_of_free (nextRoots T one) free L R u cu a t line (endp.trans (min_le_right ..))

theorem Common.witness (w : Common T one X Z U M V D F K)
    (cz : (nextRoots T one).family.current z) (rd : Reads X z i j)
    (early : i < U.length) (near : U.length < i+12*z.p) (long : ∃ t, z.clean t ∧ t+47*z.p ≤ j ∧ U.length < t+11*z.p)
    (cost : ∀ l r, i ≤ l → r ≤ j → Geometry.Side (nextRoots T one).family X l r →
      2*r ≤ 2*l+5*z.p) : TailWitness T one X Z U M V z.p j := by
  obtain ⟨t,clean,late,near_t⟩ := long
  have first := following ((List.prefix_append _ _).trans w.first) w.fd cost early.le
  have pos := z.pos
  have enough : 21*z.p ≤ K.length := by
    rcases w.left with e|⟨A,fa,seen,stop⟩
    · have endp := rd.bound
      rw [e,List.length_append,List.length_append] at endp
      omega
    have last := stop cz rd early t clean late
    have second := following seen fa cost (by simp only [List.length_append];omega)
    simp only [List.length_append] at second last
    omega
  let J := K.take (21*z.p)
  have size : J.length=21*z.p := by rw [show J=K.take _ by rfl,List.length_take,Nat.min_eq_left enough]
  have part (B : Wd m) : B++J <+: B++K :=
    ⟨K.drop (21*z.p),by unfold J;rw [List.append_assoc,List.take_append_drop]⟩
  exact ⟨D,F,J,w.fd,w.ff,(part _).trans w.first,(part _).trans w.second,
    w.reduced,w.cls,size.ge,by rw [List.length_append,List.length_append,size];omega⟩

end DonorTail
end Burnside253.Paths.Track
