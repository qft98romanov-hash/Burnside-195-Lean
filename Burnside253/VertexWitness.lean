-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexCycle
import Burnside253.PadInterval

/-! Ten copies in the output from translation of the bits in the input.
There are no new-rank hypotheses on products, prefixes or splicing. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i j r q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {x : State} {O A B : Config m} {L a U : Wd m}
local notation "cv" => T.toTower.cls k

open BurnsideOdd.S72c
namespace Cube
variable (g : Cube T D hn N p O)

def edits (x : State) (j : ℕ) : Wd m :=
  (g.v x).w ++ invRev (g.v (fromIndex x j)).w

theorem edits_old (x : State) (j : ℕ) :
    cv (g.edits x j) = g.corr x j := by
  rw [edits,T.toTower.cls_append,T.toTower.cls_invRev]; rfl

theorem edits_new (x : State) (j : ℕ) :
    (setData T D).toTower.cls (k+1) (g.edits x j) = 1 := by
  let Z := (setData T D).toTower
  change Z.cls (k+1) _ = 1
  rw [edits,Z.cls_append,Z.cls_invRev]
  apply mul_inv_eq_one.mpr
  exact ((g.reach _).value g.rules.selected).trans ((g.reach _).value g.rules.selected).symm

end Cube
namespace Repeat
variable (h : Repeat N O p x i r L a)
include h

theorem cuts (g : Cube T D hn N p O) :
    ∃ b F H, Selection.Root T k b ∧
      Conj (relN (setData T D).Rel (k+1)) a F ∧ ∀ j : ℕ, j ≤ 10 →
      ∃ Q, Pair.Cut (g.v x).w b Q ∧ cv Q = cv F ^ j * cv H ∧
        Square.Bar (nextRoots T hn) (g.v x).w b.length ((g.v x).s (i+j*r)) ∧
        ((g.v x).s (i+j*r)).start ≤ Q.length ∧
        Q.length + b.length ≤ ((g.v x).s (i+j*r)).stop := by
  let Z := (setData T D).toTower
  let b := signedRoot (O.phase p i) (x i)
  let F := g.edits x (i+r) ++ (L++a++invRev L) ++ invRev (g.edits x i)
  let H := g.edits x i ++ O.pre i ++ offset (O.phase p i) (x i)
  refine ⟨b,F,H,g.signed_root (h.valid le_rfl (by omega)) _,?_,?_⟩
  · refine conj_of_quot (FreeGroup.mk L) ?_
    change Z.cls (k+1) F = Z.cls (k+1) L * Z.cls (k+1) a * (Z.cls (k+1) L)⁻¹
    have e (l) : Z.cls (k+1) (g.edits x l) = 1 := g.edits_new x l
    simp only [F,Z.cls_append,Z.cls_invRev,e,inv_one,one_mul,mul_one]
  intro j hj
  have le := Nat.add_le_add_left (Nat.mul_le_mul_right r hj) i
  have on := h.valid (Nat.le_add_right _ _) le
  obtain ⟨Q,cut,lo,up,eq⟩ := g.retained11 x on
  obtain ⟨ph,bit⟩ := h.same T j hj
  rw [ph,bit] at cut eq
  have len : b.length = p (i+j*r) := by
    unfold b signedRoot
    rw [←ph]
    split <;> simp only [FreeGroup.invRev_length,g.phase_length on]
  refine ⟨Q,cut,?_,by rw [len]; exact (g.valid x).bar _ on,lo,by rw [len];exact up⟩
  have f : cv F = g.corr x (i+r) * cv (L++a++invRev L) * (g.corr x i)⁻¹ := by
    unfold F
    rw [T.toTower.cls_append,T.toTower.cls_append,
      T.toTower.cls_invRev,g.edits_old,g.edits_old]
  rw [eq,h.displace g j hj,f,mul_assoc]
  unfold H
  simp only [T.toTower.cls_append,g.edits_old]

/-- Recover a literal tenth power. No labels on the edited prefixes and
no upper bounds on their drift are assumed. -/
theorem recover (g : Cube T D hn N p O) :
    ∃ Y, Conj (relN (setData T D).Rel (k+1)) a Y ∧
      (ten Y <:+: (g.v x).w ∨ ten Y <:+: invRev (g.v x).w) := by
  obtain ⟨b,F,H,hb,con,cuts⟩ := h.cuts g
  obtain ⟨P,z,p₀,bp,lp,rp⟩ := cuts 0 (by decide)
  obtain ⟨Q,s,p₁,bq,lq,rq⟩ := cuts 1 (by decide)
  rw [pow_zero,one_mul] at p₀
  rw [pow_one] at p₁
  have ord (j : ℕ) (hj : j+1 ≤ 10) :
      ((g.v x).s (i+j*r)).start < ((g.v x).s (i+(j+1)*r)).start := by
    have gap := h.gap
    have hi := Nat.add_le_add_left (Nat.mul_le_mul_right r hj) i
    rw [Nat.succ_mul] at hi ⊢
    exact (g.valid x).lt _ _ (h.valid (by omega) (by omega)) (h.valid (by omega) hi) (by omega)
  have before : P.length ≤ Q.length := by
    have edge := ord 0 (by decide)
    have stop := bp.order bq edge
    obtain ⟨_,x,cx,px,hx⟩ := bp
    obtain ⟨_,y,cy,py,hy⟩ := bq
    have := (hx.ordered_overlap hy cx cy edge stop).2.2.2 (px.trans py.symm)
    omega
  obtain ⟨Y,hY⟩ := List.prefix_of_prefix_length_le z.prefix s.prefix before
  have steps (j : ℕ) (hj : j ≤ 10) :
      ∃ W, Pair.Cut (g.v x).w b W ∧ cv W = cv F ^ j * cv H ∧
        Square.Bar (nextRoots T hn) (g.v x).w b.length ((g.v x).s (i+j*r)) ∧
        ((g.v x).s (i+j*r)).start ≤ W.length ∧
        W.length + b.length ≤ ((g.v x).s (i+j*r)).stop ∧
        W=P++(List.replicate j Y).flatten := by
    induction j with
    | zero => exact ⟨P,z,by rw [pow_zero,one_mul,p₀],bp,lp,rp,by simp⟩
    | succ j ih =>
      obtain ⟨W,cw,ew,bw,lw,rw,step⟩ := ih (by omega)
      obtain ⟨U,cu,eu,bu,lu,ru⟩ := cuts (j+1) hj
      have pl : cv W = cv F^j * cv P := by rw [ew,p₀]
      have ql : cv U = cv F^j * cv Q := by rw [eu,p₁,pow_succ,mul_assoc]
      obtain ⟨K,eK,fK⟩ := (Bridge.one_segment (g.valid x).can (g.valid x).can
        hb hb z cw s cu pl ql bp bw bq bu (ord 0 (by decide)) (ord j hj)
        lp rp lw rw lq rq lu ru rfl rfl).2 before
      have same := List.append_cancel_left (eK.symm.trans hY.symm)
      refine ⟨U,cu,eu,bu,lu,ru,?_⟩
      rw [fK,step,same,Sec72.flatten_replicate_succ,List.append_assoc]
  obtain ⟨V,t,_,_,_,_,vt⟩ := steps 10 le_rfl
  have sub : ten Y <:+: (g.v x).w ∨ ten Y <:+: invRev (g.v x).w := by
    rw [vt] at t
    exact .inl (List.infix_append_right.trans t.prefix.isInfix)
  let W := invRev H ++ F ++ H
  have ey : cv Y = cv W := by
    have c := congrArg cv hY
    rw [Tower.cls_append,p₀,p₁] at c
    unfold W
    rw [Tower.cls_append,Tower.cls_append,Tower.cls_invRev, mul_assoc,← c, inv_mul_cancel_left]
  refine ⟨Y,conj_trans con (conj_of_quot (FreeGroup.mk H)⁻¹ ?_),sub⟩
  let Z := (setData T D).toTower
  have lift : Z.cls (k+1) Y = Z.cls (k+1) W :=
    QuotientGroup.eq.mpr (old_subgroup T D (QuotientGroup.eq.mp ey))
  rw [map_inv,inv_inv]
  change Z.cls (k+1) Y = (Z.cls (k+1) H)⁻¹ * Z.cls (k+1) F * Z.cls (k+1) H
  rw [lift]
  unfold W
  rw [Z.cls_append,Z.cls_append,Z.cls_invRev]

theorem witness (g : Cube T D hn N p O) (can : (g.v x).w ∈ D.Can)
    (inv : ∀ X, X ∈ D.Can → invRev X ∈ D.Can) :
    Inside.Witness (setData T D).toTower (k+1) a := by
  obtain ⟨Y,cy,sub⟩ := h.recover g
  have m' {X} (hX : X ∈ D.Can) : X ∈ (setData T D).toTower.Can (k+1) := by
    rw [setData_Can_succ];exact hX
  rcases sub with s|s
  · exact ⟨Y,_,cy,m' can,s⟩
  · exact ⟨Y,_,cy,m' (inv _ can),s⟩
end Repeat
end Burnside253.Paths.Track
