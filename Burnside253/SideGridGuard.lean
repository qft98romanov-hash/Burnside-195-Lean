-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridBlock

/-! Records for the three possible parts of a prepared seam.
Their lengths need not be positive. Each nonempty outer part provides
a guard on its corresponding operand when the seam is 32-free. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k c π d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {U V W F G P Q D x y a E X Z M A B C : Wd m}

def GridGuard (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X U : Wd m) : Prop :=
  ∃ P x D E y Q a, P++x <+: X ∧ P=U++D ∧ Fits (nextRoots T one).set 20 D ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    Selection.Root T k a ∧ FracPower a (x++E++y) ∧ 11*a.length ≤ x.length

theorem GridGuard.avoid (h : GridGuard T one X U) (s : GridSlice O.w Y.w c π d)
    (src : U <+: O.w) (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (full : U.length ≤ π+(d-c)) {e : ℕ} (fit : e ≤ U.length) :
    ∀ i t, Marks.marked (nextRoots T one).family X i t → π < i → i < e → False := by
  obtain ⟨P,x,D,E,y,Q,a,fixed,gap,small,mx,root,pw,wide⟩ := h
  have pre : U <+: X :=
    (show U <+: P from ⟨_,gap.symm⟩).trans ((List.prefix_append _ _).trans fixed)
  rintro _ _ ⟨u,hit,rfl,rfl⟩ start early
  exact s.no_start (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src stream eq lo hi full fixed gap small
    mx root pw wide (Square.marked_bar hit) (ordered_rich hit)
    start.le (early.trans_le fit)

def GridNarrow (T : TowerFull m n 10 0 (k : ℕ∞)) (M : Wd m) : Prop :=
  ∀ a, Selection.Root T k a → ∀ S, S <:+: M → FracPower a S → S.length ≤ 31*a.length

theorem GridSlice.narrow (s : GridSlice O.w Y.w c π d)
    (word : O.w = U++M++V) (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (st : π ≤ U.length) (en : U.length+M.length ≤ π+(d-c)) : GridNarrow T M := by
  rintro a ha R ⟨P,Q,e⟩ read
  have len := congrArg List.length e
  simp only [List.length_append] at len
  obtain ⟨i,rd⟩ := (frac_iff ha.prim (U++P) R (Q++V)).mp read
  have rd' : Reads O.w (lineOf a ha.prim i) (U.length+P.length)
      (U.length+P.length+R.length) := by
    rw [word,←e]
    simpa only [List.append_assoc,List.length_append] using rd
  have l := s.short stream eq lo hi (show (nextRoots T one).family.current (lineOf a ha.prim i)
    from ⟨a,ha,i,rfl⟩) rd' (by omega) (by omega)
  change _ ≤ _+31*a.length at l
  have := ha.prim.length_pos
  omega

def NoRigid (D : Roots (Fin m × Bool)) (A : Wd m) : Prop :=
  ∀ {W}, Rigid D W → ¬ W <:+: A

theorem NoRigid.free {D : Roots (Fin m × Bool)} (h : Sec72.Free D.set 10 A) :
    NoRigid D A := by
  intro W rw' sub
  obtain ⟨b,hb,inside⟩ := rw'.separator
  exact h b hb (inside.trans sub)

theorem NoRigid.periodic {D : Roots (Fin m × Bool)} (ha : a ∈ D.set) (fr : FracPower a A) :
    NoRigid D A :=
  fun rg sub => rg.blocked _ ha (Sec72.fracPower_infix fr sub)

theorem NoRigid.nil {D : Roots (Fin m × Bool)} : NoRigid D [] := by
  apply NoRigid.free
  intro a ha bad
  have := (D.primitive _ ha).length_pos
  have len := bad.length_le
  rw [length_flatten_replicate,List.length_nil] at len
  omega

theorem NoRigid.side
    (h : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Side A) :
    NoRigid (nextRoots T one) A := by
  apply NoRigid.free
  rw [nextRoots_ctx T (withRoots T) one rfl]
  exact (selected_axioms one (D:=withRoots T) rfl).side_runs A h

theorem NoRigid.infix {D : Roots (Fin m × Bool)} (h : NoRigid D A) (sub : B <:+: A) :
    NoRigid D B := fun rg f => h rg (f.trans sub)

def GridShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X Z U M V : Wd m) : Prop :=
  ∃ A B C, M=A++B++C ∧ NoRigid (nextRoots T one) A ∧
    NoRigid (nextRoots T one) B ∧ NoRigid (nextRoots T one) C ∧
    (GridNarrow T M → (A ≠ [] → GridGuard T one X U) ∧
      (C ≠ [] → GridGuard T one (invRev Z) (invRev V)))

theorem GridShape.single (h : NoRigid (nextRoots T one) M) : GridShape T one X Z U M V :=
  ⟨[],M,[],by simp,NoRigid.nil,h,NoRigid.nil,fun _ => ⟨fun f => False.elim (f rfl),
    fun f => False.elim (f rfl)⟩⟩

end Burnside253.Paths.Track

