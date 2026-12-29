-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LocalGeometry
import Burnside253.First.NF

/-! Pass from a local map on old words to a global canonical map. The ambient
tower is only used for its relator list, never for new-rank canonicity. -/
namespace Burnside253.Action
open BurnsideOdd First
variable {m n k : ℕ} {R : ℕ∞} {Q : Type}
local notation "Letter" => Fin m × Bool

def Readable (ok : Wd m → Prop) (W : Wd m) : Prop := ∀ A, A <+: W → ok A

structure Chart (m : ℕ) (Q : Type) where
  F : Wd m → Q
  L : (Fin m × Bool) → Q → Q
  R : (Fin m × Bool) → Q → Q
  ok : Wd m → Prop
  left : ∀ A, ok (FreeGroup.invRev A) → ∀ x, L x (F A) = F (x::A)
  right : ∀ A, ok A → ∀ x, R x (F A) = F (A++[x])
  free : ∀ A B, FreeGroup.mk A = FreeGroup.mk B → F A = F B
  cover : ∀ q, ∃ A, F A = q ∧ Readable ok A ∧
    ∀ x, ok (x :: A) ∧ ok (FreeGroup.invRev A) ∧
      ok (FreeGroup.invRev (x :: A)) ∧ ok (FreeGroup.invRev (A ++ [x]))

namespace Chart
variable (C : Chart m Q)

theorem undo (x : Letter) (q : Q) : C.L (li x) (C.L x q) = q := by
  obtain ⟨A,rfl,h,adj⟩ := C.cover q
  rw [C.left A (adj x).2.1, C.left (x::A) (adj x).2.2.1]
  apply C.free
  change FreeGroup.mk (FreeGroup.invRev [x] ++ ([x] ++ A)) = _
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel_left]

theorem commute (x y : Letter) (q : Q) : C.L x (C.R y q) = C.R y (C.L x q) := by
  obtain ⟨A,rfl,h,adj⟩ := C.cover q
  have ok := h A (List.prefix_refl A)
  rw [C.right _ ok, C.left A (adj x).2.1, C.left (A++[y]) (adj y).2.2.2, C.right _ (adj x).1]
  rfl

def perm (x : Letter) : Equiv.Perm Q where
  toFun := C.L x
  invFun := C.L (li x)
  left_inv := C.undo x
  right_inv q := by simpa only [li_li] using C.undo (li x) q

noncomputable def act : FreeGroup (Fin m) →* Equiv.Perm Q :=
  FreeGroup.lift (fun i => C.perm (i,true))

theorem letter (x : Letter) (q : Q) :
    C.act (FreeGroup.mk [x]) q = C.L x q := by
  rw [act,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton]
  obtain ⟨_,b⟩ := x
  cases b <;> rfl

theorem act_cons (x : Letter) (A : Wd m) (q : Q) :
    C.act (FreeGroup.mk (x::A)) q = C.L x (C.act (FreeGroup.mk A) q) := by
  rw [show x :: A = [x] ++ A from rfl, ← FreeGroup.mul_mk,map_mul,
    Equiv.Perm.mul_apply, C.letter]

theorem comm_word (A : Wd m) (y : Letter) (q : Q) :
    C.act (FreeGroup.mk A) (C.R y q) = C.R y (C.act (FreeGroup.mk A) q) := by
  induction A with
  | nil => rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl, map_one]; rfl
  | cons x A ih => rw [C.act_cons, C.act_cons, ih, C.commute]

noncomputable def eval (A : Wd m) := C.act (FreeGroup.mk A) (C.F [])

theorem eval_nil : C.eval [] = C.F [] := by
  unfold eval
  rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl,map_one]; rfl

theorem act_snoc (A : Wd m) (x : Letter) :
    C.eval (A ++ [x]) = C.R x (C.eval A) := by
  have e := C.right [] (by
    obtain ⟨V,_,h,_⟩ := C.cover (C.F [])
    exact h [] List.nil_prefix) x
  have l := C.left [] (by
    obtain ⟨V,_,h,_⟩ := C.cover (C.F [])
    exact h [] List.nil_prefix) x
  unfold eval
  rw [← FreeGroup.mul_mk,map_mul,Equiv.Perm.mul_apply,C.letter,l]
  exact (congrArg (C.act (FreeGroup.mk A)) e.symm).trans (C.comm_word A x _)

theorem read (A : Wd m) (h : Readable C.ok A) : C.eval A = C.F A := by
  induction A using List.reverseRecOn with
  | nil => exact C.eval_nil
  | append_singleton A x ih =>
    have pre := List.prefix_append A [x]
    rw [C.act_snoc, ih (fun _ hp => h _ (hp.trans pre)), C.right _ (h A pre)]

theorem test (W : Wd m) (he : C.eval W = C.F []) :
    C.act (FreeGroup.mk W) = 1 := by
  ext q
  obtain ⟨A,rfl,h,-⟩ := C.cover q
  change C.act (FreeGroup.mk W) (C.F A) = C.F A
  rw [← C.read A h]
  clear h
  induction A using List.reverseRecOn with
  | nil => rw [C.eval_nil]; exact he
  | append_singleton A x ih => rw [C.act_snoc, C.comm_word, ih]

def Split (W : Wd m) : Prop :=
  ∃ P S : Wd m, W = P ++ S ∧ Readable C.ok P ∧ Readable C.ok (FreeGroup.invRev S) ∧
     C.F P = C.F (FreeGroup.invRev S)

theorem kill {W : Wd m} (hw : C.Split W) : C.act (FreeGroup.mk W) = 1 := by
  obtain ⟨P,S,rfl,hP,hS,e⟩ := hw
  have eq : C.eval P = C.eval (FreeGroup.invRev S) :=
    (C.read P hP).trans (e.trans (C.read _ hS).symm)
  have r : C.eval (S ++ P) = C.F [] := by
    unfold eval at *
    rw [← FreeGroup.mul_mk,map_mul,Equiv.Perm.mul_apply,eq,← FreeGroup.inv_mk,map_inv]
    exact Equiv.apply_symm_apply (C.act (FreeGroup.mk S)) _
  have h := C.test _ r
  rw [← FreeGroup.mul_mk,map_mul] at h ⊢
  exact mul_eq_one_comm.mp h

variable (U : Tower m n 10 0 R)

def Checks (k : ℕ) : Prop := ∀ j, j ≤ k → ∀ W ∈ U.Rel j, C.Split W

theorem factors (h : C.Checks U k) : U.N k ≤ C.act.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨W,⟨j,hj,hw⟩,rfl⟩
  exact C.kill (h j hj W hw)

theorem agree (h : C.Checks U k) {A B : Wd m} (e : U.cls k A = U.cls k B) :
    C.eval A = C.eval B := by
  have he : (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ U.N k := QuotientGroup.eq.mp e
  have he' := MonoidHom.mem_ker.mp (C.factors U h he)
  rw [map_mul,map_inv,inv_mul_eq_one] at he'
  unfold eval
  rw [he']

variable (val : Q → Wd m)
def Sound (k : ℕ) : Prop := ∀ A, C.ok A → U.cls k (val (C.F A)) = U.cls k A

theorem correct (h : C.Sound U val k) (A : Wd m) :
    U.cls k (val (C.eval A)) = U.cls k A := by
  induction A with
  | nil =>
    rw [C.eval_nil]
    obtain ⟨V,_,r,_⟩ := C.cover (C.F [])
    exact h [] (r [] List.nil_prefix)
  | cons x A ih =>
    obtain ⟨B,hB,r,a⟩ := C.cover (C.eval A)
    have h0 := r B (List.prefix_refl _)
    have e : U.cls k B = U.cls k A := (h _ h0).symm.trans (by rw [hB]; exact ih)
    have e' : C.eval (x::A) = C.F (x::B) := by
      rw [show C.eval (x::A) = C.L x (C.eval A) from C.act_cons x A _, ← hB, C.left B (a x).2.1]
    rw [e',h _ (a x).1,show x :: B = [x]++B from rfl,show x :: A = [x]++A from rfl,
      U.cls_append, U.cls_append k [x] A, e]

theorem kernel (h : C.Checks U k) (hs : C.Sound U val k) (A B : Wd m) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ U.N k ↔ val (C.eval A) = val (C.eval B) := by
  constructor
  · exact fun e => congrArg val (C.agree U h (QuotientGroup.eq.mpr e))
  · intro e
    have eq : U.cls k A = U.cls k B := by
      rw [← C.correct U val hs A, ← C.correct U val hs B, e]
    exact QuotientGroup.eq.mp eq

theorem fixes (h : C.Checks U k) (hs : C.Sound U val k) (q : Q) :
    C.eval (val q) = q := by
  obtain ⟨A,rfl,hA,-⟩ := C.cover q
  exact (C.agree U h (hs _ (hA _ (List.prefix_refl _)))).trans (C.read _ hA)

def Reflects : Prop := ∀ q, ∃ A, C.F A = q ∧ Readable C.ok A ∧
  Readable C.ok (FreeGroup.invRev A) ∧
  val (C.F (FreeGroup.invRev A)) = FreeGroup.invRev (val q)

theorem mirror (h : C.Checks U k) (hs : C.Sound U val k) (inv : C.Reflects val)
    (W : Wd m) : val (C.eval (FreeGroup.invRev W)) = FreeGroup.invRev (val (C.eval W)) := by
  obtain ⟨B,hB,r,ri,e⟩ := inv (C.eval W)
  have eq : U.cls k B = U.cls k W := by
    rw [← hs B (r _ (List.prefix_refl _)), hB, C.correct U val hs]
  have eq' : U.cls k (FreeGroup.invRev W) = U.cls k (FreeGroup.invRev B) := by
    rw [U.cls_invRev,U.cls_invRev,eq]
  rw [C.agree U h eq', C.read _ ri,e]

end Chart
end Burnside253.Action
