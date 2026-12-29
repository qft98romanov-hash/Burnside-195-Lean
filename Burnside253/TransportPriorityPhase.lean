-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportPriority

/-! The signed phase after rebasing is forced by the retained cut. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State Chain SetB swap entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State}
namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

include f

theorem rebase_rotate (base : g.v x = Y) (hi : On N i) :
    (Y.phase p' i).rotate (g.depth x i) = signedRoot (O.phase p i) (x i) := by
  have per := g.rebase_period f base hi
  have len := f.phase_length hi
  let a := signedRoot (O.phase p i) (x i)
  have al : a.length = p' i := by
    unfold a signedRoot
    split <;> simp only [FreeGroup.invRev_length,g.phase_length hi,per]
  obtain ⟨⟨U,cut⟩,lo,up,_⟩ := (g.retained11 x hi).choose_spec
  unfold depth
  rw [dite_eq_left hi]
  generalize (g.retained11 x hi).choose = Q at cut lo up ⊢
  rw [base] at cut lo up ⊢
  obtain ⟨_,y,_,py,run⟩ := (f.valid zero).bar _ hi
  rw [f.start] at run
  have pos := y.pos
  rw [per] at up
  have e : Y.w = Q ++ a ++ U := cut
  change _ = a
  apply List.ext_getElem (by rw [List.length_rotate,len,al])
  intro j h₁ h₂
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem h₁,← List.getElem?_eq_getElem h₂,
    List.getElem?_rotate (by omega),len]
  let d := Q.length-(Y.s i).start
  have lt := Nat.mod_lt (j+d) (show 0 < p' i by omega)
  unfold d at lt
  have e' := at_middle Q a U h₂
  rw [← e] at e'
  rw [Config.phase,List.getElem?_take,ite_eq_left lt,List.getElem?_drop,
    ← e',run.at_pos _ (by omega) (by omega),run.at_pos _ (by omega) (by omega)]
  have z := periodic_add_mul y.periodic ((Y.s i).start+(j+d)%p' i) ((j+d)/p' i)
  rw [py, Nat.add_assoc,Nat.mod_add_div',show (Y.s i).start+(j+d)=Q.length+j by
    unfold d;omega] at z
  exact congrArg some z.symm

theorem rebase_phase (base : g.v x = Y) (hi : On N i) :
    Y.phase p' i = signedRoot (Priority.phase (O.phase p i) (g.coord x i)) (x i) := by
  have e := g.rebase_rotate f base hi
  rw [← Priority.phase_nat] at e
  have h := congrArg (fun a => Priority.phase a (-(g.depth x i : ℤ))) e
  simp only [Priority.phase_add,add_neg_cancel] at h
  rw [show Priority.phase (Y.phase p' i) 0 = Y.phase p' i by simp [Priority.phase]] at h
  rw [h,coord]
  cases bit : x i <;> simp only [signedRoot,Bool.false_eq_true,↓reduceIte]
  · apply Priority.phase_mod
    rw [g.phase_length hi,sub_eq_neg_add,Int.add_mul_emod_self_right]
  rw [Priority.phase_neg,neg_neg]
  apply congrArg FreeGroup.invRev
  apply Priority.phase_mod
  rw [g.phase_length hi,Int.sub_mul_emod_self_right]

end Cube
namespace Records
variable {g : Cube T D hn N p O} {f : Cube T D hn N p' Y} {R S : Chain}
    {code : Wd m → ℕ}

theorem solve_priority (h : Records g R) (h' : Records f S) (base : g.v x = Y)
    (good : Incoming.Valid R n) (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live R i → (entry R i).tie = g.priority code i)
    (tf : ∀ i, live S i → (entry S i).tie = f.priority code i)
    (change : ∀ i, live S i → ∀ L R : SetB,
      (∀ z, Descending.optimal (Descending.site S i true) L R z) →
      g.changeAt f i (x i) (Descending.Mirror.mask S x i false) (g.coord x i)) :
    f.v (Incoming.solve S n) = g.v (Incoming.solve R n) := by
  apply h.solve_rebase h' base good
  intro i hi L R both
  have on := h'.isOn.mp hi
  have ch := change i hi L R both
  have size := (g.phase_root on).length_ge_two hs hk
  rw [g.phase_length on] at size
  obtain ⟨l,_,hl,_,_⟩ := both false
  simp only [id_eq,Bool.false_eq_true,↓reduceIte,tf i hi,tg i (h.isOn.mpr on)]
  exact g.priority_axis f base on inj odd (fun _ => size) (g.rebase_phase f base on) ch ⟨l,hl⟩

end Records
end Burnside253.Paths.Track



