-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurnProduct

/-! There is at most one renewed reading above the 86 strip. In
particular, this includes both one-sided cases in the preparation. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {P Q X L R : Wd m}
    {u v : Marks.Mark (Fin m × Bool)}

/-- Cut the new middle after its first short side. -/
theorem Renew.cut (r : Renew D n P Q X) (fl : Fits (roots D n) (n+44) P)
    (fr : Fits (roots D n) (n+44) Q) :
    ∃ A B, X = A++B ∧ Fits (roots D n) (n+64) A ∧ Fits (roots D n) (n+86) B := by
  obtain ⟨L,G,R,e,p,q,_,t⟩ := r
  have l := fl.infix p.isInfix
  have y := fr.infix q.isInfix
  rcases t with short | ⟨Z,A,B,_,_,h,a,b⟩
  · exact ⟨L,G++R,by rw [e,List.append_assoc],l.mono (by omega),(short.append y).mono (by omega)⟩
  · exact ⟨L++A,B++R,by rw [e,h];simp only [List.append_assoc],
      (l.append a).mono (by omega),(b.append y).mono (by omega)⟩

theorem across_cut (left : Fits F.set (n+64) L) (right : Fits F.set (n+86) R)
    (h : Marks.Good F.family (L++R) u) (long : (n+86)*u.line.p < 2*u.width) :
    u.start < L.length ∧ L.length+11*u.line.p < u.stop := by
  have l := inside (P:=[]) (Q:=R) left h.current
    (by simpa only [List.nil_append] using h.run.toReads : Reads ([]++L++R) u.line u.start u.stop)
  have r := inside (P:=L) (Q:=[]) right h.current
    (by simpa only [List.append_nil] using h.run.toReads : Reads (L++R++[]) u.line u.start u.stop)
  have hi := h.run.bound
  rw [List.length_append] at hi
  simp only [List.length_nil,Nat.zero_add,Nat.add_mul] at l r
  unfold Marks.Mark.width at long
  rw [Nat.add_mul] at long
  omega

/-- The result holds for the strip 86, even when the inherited
window permits a larger bound. -/
theorem Renew.unique (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (r : Renew D n P Q X) (fl : Fits (roots D n) (n+44) P)
    (fr : Fits (roots D n) (n+44) Q)
    (hit : u ∈ Marks.all (nextRoots T hn).family X) (large : (n+86)*u.line.p < 2*u.width)
    (hit' : v ∈ Marks.all (nextRoots T hn).family X) (large' : (n+86)*v.line.p < 2*v.width) :
    u = v := by
  obtain ⟨A,B,e,l,y⟩ := r.cut fl fr
  rw [← nextRoots_eq T D hn sel] at l y
  rw [e] at hit hit'
  have hu := Marks.mem_iff.mp hit
  have hv := Marks.mem_iff.mp hit'
  obtain ⟨s,t⟩ := across_cut l y hu large
  obtain ⟨s',t'⟩ := across_cut l y hv large'
  rcases lt_trichotomy u.start v.start with lt|eq|gt
  · have := (hu.run.ordered_overlap hv.run hu.current hv.current lt ((hu.order hv).mp lt)).1
    omega
  · exact hu.start_inj hv eq
  · have := (hv.run.ordered_overlap hu.run hv.current hu.current gt ((hv.order hu).mp gt)).1
    omega

theorem Renew.exception (hn : 232 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (r : Renew D n P Q X) (fl : Fits (roots D n) (n+44) P)
    (fr : Fits (roots D n) (n+44) Q)
    (bad : ¬ Fits (roots D n) (n+(n-144)) X) :
    ∃! u, u ∈ Marks.all (nextRoots T (by omega)).family X ∧ (n-72)*u.line.p < u.width := by
  have one : 1 ≤ n := by omega
  rw [← nextRoots_eq T D one sel] at bad
  unfold Fits at bad
  push Not at bad
  obtain ⟨a,ha,U,⟨H,K,eq⟩,f,long⟩ := bad
  have small := Nat.mul_le_mul_right a.length (show 52 ≤ n-72 by omega)
  rw [show n+(n-144) = 2*(n-72) by omega,Nat.mul_assoc] at long
  obtain ⟨u,hit,per,_,_,cover⟩ := Marks.cover ha f eq.symm (show 52*a.length ≤ U.length by omega)
  have large : (n-72)*u.line.p < u.width := by rw [per];omega
  have over {w : Marks.Mark (Fin m × Bool)} (h : (n-72)*w.line.p < w.width) :
      (n+86)*w.line.p < 2*w.width := by
    have b := Nat.mul_le_mul_right w.line.p (show n+86 ≤ 2*(n-72) by omega)
    rw [Nat.mul_assoc] at b
    omega
  exact ⟨u,⟨hit,large⟩,fun _ v => r.unique one sel fl fr v.1 (over v.2) hit (over large)⟩

end Burnside253.Paths.WindowTurn
