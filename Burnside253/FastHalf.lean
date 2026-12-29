-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastBind

/-! Combine unequal decompositions of the same word, using the
prefix from the right estimate and the suffix from the left.
If these meet, the new middle can be empty. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L P Q R X D E U V : Wd m}

private theorem reverse_half_fit {q : ℕ} (hn : 1 ≤ n)
    (fit : Fits (roots (withRoots T) n) q X) :
    Fits (roots (withRoots T) n) q (invRev X) := by
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit ⊢
  intro b hb W sub fr
  have hh := fit _ (hb.inverse le_rfl) _ (by
    have := infix_invRev sub
    simpa only [FreeGroup.invRev_invRev] using this) (fracPower_invRev fr)
  simpa only [FreeGroup.invRev_length] using hh

private theorem front_trim209 (h : Front209 T A L E)
    (la : P <+: A) (e : X = L++E++R) (e' : X = P++D++Q)
    (lp : L.length ≤ P.length) (rq : R.length ≤ Q.length) :
    Fits (roots (withRoots T) n) 20 D ∨ Protected T P := by
  have size := congrArg List.length (e.symm.trans e')
  simp only [List.length_append] at size
  have sub := List.prefix_of_prefix_length_le (show P++D <+: X from ⟨Q,e'.symm⟩)
    (show L++E <+: X from ⟨R,e.symm⟩) (by rw [List.length_append,List.length_append];omega)
  obtain ⟨H,eh⟩ := sub
  rw [List.append_assoc] at eh
  exact (h la eh lp).imp_left (fun f => f.infix List.infix_append_left)

private theorem prefix_larger209 (la : L <+: A) (pa : P <+: A)
    (lt : L.length < A.length) (pt : P.length < A.length)
    (lx : L <+: X) (px : P <+: X) :
    ∃ G, G <+: A ∧ G.length < A.length ∧ G <+: X ∧
      L.length ≤ G.length ∧ P.length ≤ G.length := by
  rcases le_total L.length P.length with h|h
  · exact ⟨P,pa,pt,px,h,le_rfl⟩
  exact ⟨L,la,lt,lx,le_rfl,h⟩

private theorem suffix_rev209 (h : invRev R <+: invRev X) : R <:+ X := by
  obtain ⟨D,hd⟩ := h
  have z := congrArg invRev hd
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at z
  exact ⟨_,z⟩

theorem Half211.combine (h : Half211 T A B X) (lb : 195 ≤ n)
    (rev : Half211 T (invRev B) (invRev A) (invRev X))
    (fitB : Fits (roots (withRoots T) n) (n+(n-144)) B) : Renew211 T A B X := by
  have hn : 1 ≤ n := by omega
  obtain ⟨L,E,R,eq,la,strict,rb,short,sp,front,middle,left⟩ := h
  obtain ⟨Y,F,Z,ey,yb,yt,za,small,_,back,_,fr⟩ := rev
  have lx : L <+: X := ⟨E++R,by rw [eq,List.append_assoc]⟩
  have rx : R <:+ X := ⟨_,eq.symm⟩
  have pa := prefix_invRev_of_suffix za
  have px := prefix_invRev_of_suffix (show Z <:+ invRev X from ⟨_,ey.symm⟩)
  rw [FreeGroup.invRev_invRev] at pa px
  have pt : (invRev Z).length < A.length := by
    rw [FreeGroup.invRev_length] at small ⊢;exact small
  obtain ⟨P,pa,pt,px,lp,zp⟩ := prefix_larger209 la pa strict pt lx px
  have rt : (invRev R).length < (invRev B).length := by
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length];exact short
  obtain ⟨J,jb,jt,jx,rj,yj⟩ := prefix_larger209 (prefix_invRev_of_suffix rb) yb rt yt
    (prefix_invRev_of_suffix rx) (show Y <+: invRev X from ⟨F++Z,by rw [ey,List.append_assoc]⟩)
  let Q := invRev J
  have qe : invRev Q = J := FreeGroup.invRev_invRev
  have qb : Q <:+ B := suffix_rev209 (by rw [qe];exact jb)
  have qx : Q <:+ X := suffix_rev209 (by rw [qe];exact jx)
  have qt : Q.length < B.length := by
    unfold Q;rw [FreeGroup.invRev_length] at jt ⊢;exact jt
  have rq : R.length ≤ Q.length := by
    unfold Q;rw [FreeGroup.invRev_length] at rj ⊢;exact rj
  have s := congrArg List.length eq
  have t := congrArg List.length ey
  simp only [List.length_append,FreeGroup.invRev_length] at s t zp
  by_cases meet : X.length ≤ P.length + Q.length
  · let i := min P.length (L++E).length
    have up : i ≤ X.length := (min_le_left ..).trans px.length_le
    have len : (X.take i).length = i := by rw [List.length_take,min_eq_left up]
    have take : X.take i <+: P := List.prefix_of_prefix_length_le (List.take_prefix _ _) px
      (by rw [len];exact min_le_left ..)
    have drop : X.drop i <:+ Q := List.suffix_of_suffix_length_le (List.drop_suffix _ _) qx
      (by rw [List.length_drop];unfold i;rw [List.length_append];omega)
    have pre : X.take i <+: L++E := List.prefix_of_prefix_length_le (List.take_prefix _ _)
      (show L++E <+: X from ⟨_,eq.symm⟩) (by rw [len];exact min_le_right ..)
    have nil := middle.infix (show ([] : Wd m) <:+: E from List.nil_prefix.isInfix)
    have nil20 : Fits (roots (withRoots T) n) 20 ([] : Wd m) := by
      intro b hb M sub f;have z := sub.length_le;rw [List.length_nil] at z;omega
    refine ⟨X.take i,[],X.drop i,by rw [List.append_nil,List.take_append_drop],take.trans pa,
      take.length_le.trans_lt pt,drop.trans qb,drop.length_le.trans_lt qt,?_,
      .inl nil20,.inl nil20,nil,?_,?_⟩
    · intro a F U G ha dense e fu occ large
      rw [List.length_nil];omega
    · rw [List.append_nil];exact left.trim (by omega) pre
    · rw [List.nil_append];exact credit_of_fits (by omega) (reverse_half_fit hn (fitB.infix (drop.trans qb).isInfix))
  obtain ⟨W,wp⟩ := px
  have wlen := congrArg List.length wp
  rw [List.length_append] at wlen
  obtain ⟨D,hd⟩ := List.suffix_of_suffix_length_le qx (show W <:+ X from ⟨P,wp⟩) (by omega)
  have word : X=P++D++Q := by rw [List.append_assoc,hd,wp]
  have revword : invRev X=invRev Q++invRev D++invRev P := by
    rw [word,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  have d := congrArg List.length word
  simp only [List.length_append] at d
  have le : P++D <+: L++E := List.prefix_of_prefix_length_le
    (show P++D <+: X from ⟨Q,word.symm⟩) (show L++E <+: X from ⟨_,eq.symm⟩)
    (by rw [List.length_append,List.length_append];omega)
  have ri : invRev Q++invRev D <+: Y++F := List.prefix_of_prefix_length_le
    (show invRev Q++invRev D <+: invRev X from ⟨_,revword.symm⟩)
    (show Y++F <+: invRev X from ⟨_,ey.symm⟩)
    (by simp only [List.length_append,FreeGroup.invRev_length];omega)
  refine ⟨P,D,Q,word,pa,pt,qb,qt,?_,front_trim209 front pa eq word lp rq,?_,?_,
    left.trim (by omega) le,?_⟩
  · intro a F U G ha dense e fu occ large
    have bound := sp ha dense (eq.symm.trans (word.trans e)) fu occ large
    omega
  · have g := front_trim209 back (prefix_invRev_of_suffix qb) ey revword
      (by rw [qe];exact yj) (by rw [FreeGroup.invRev_length];omega)
    exact g.imp_left (fun f => by simpa only [FreeGroup.invRev_invRev] using reverse_half_fit hn f)
  · obtain ⟨H,eh⟩ := le
    have len := congrArg List.length eh
    simp only [List.length_append] at len
    have sub : D++H <:+ E := List.suffix_of_suffix_length_le
      (show D++H <:+ L++E from ⟨P,by rw [←List.append_assoc,eh]⟩)
      (List.suffix_append _ _) (by rw [List.length_append];omega)
    exact middle.infix (List.infix_append_left.trans sub.isInfix)
  · rw [FreeGroup.invRev_append];exact fr.trim (by omega) ri

end Burnside253.Paths.WindowTurn
