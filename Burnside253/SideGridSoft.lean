import Burnside253.SideGridTail
-- SPDX-License-Identifier: GPL-3.0-only

/-! Typed pieces of the soft window, including the literal equations
at both cancellations in the absorption case. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {H Y : Wd m}

def SoftFraction (T : TowerFull m n 10 0 (k : ℕ∞)) (B : Wd m) : Prop :=
  B = [] ∨ ∃ a, Selection.Root T k a ∧ FracPower a B

def SoftLayout (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (M : Wd m) : Prop :=
  ∃ A B C, M=A++B++C ∧ Sec72.Free (nextRoots T one).set 10 A ∧
    ((Sec72.Free (nextRoots T one).set 10 B ∧ SoftFraction T C) ∨
      (SoftFraction T B ∧ Sec72.Free (nextRoots T one).set 10 C))

/-- Free cancellation at the second node. In the first alternative
there is no further cancellation. The second alternative remembers
both occurrences of K', including reducedness after cancellation. -/
def SoftLoss (T : TowerFull m n 10 0 (k : ℕ∞))
    (P u Q a L H E₃ Z : Wd m) : Prop :=
  ∃ D₁ D₂ D₃ E₁ E₂ e t,
    (setData T (withRoots T)).toTower.Tri k D₁ D₂ D₃ ∧
    (setData T (withRoots T)).toTower.Tri k E₁ E₂ E₃ ∧
    P=L++e++D₁ ∧ D₃=H++t ∧ (H=[] ∨ e=[]) ∧
    ((e++t <+: E₁ ∧ Q=E₂++Z) ∨
      ∃ s K', s <:+ u ∧ s.length+n*a.length < u.length+10*a.length ∧
        e++t = E₁++K' ∧ s++Q=invRev K'++E₂++Z ∧
        FreeGroup.reduce ((L++H++E₁++K')++(s++Q)) = (L++H++E₁)++(E₂++Z) ∧
        ∃ v Y N A₁, (setData T (withRoots T)).TurnP1 k a P A₁ D₁ D₂ D₃ v Y ∧
          u=invRev v++s ∧ u <+: (List.replicate N a).flatten ∧ P++u++Q ∈ T.Can k ∧ 150 ≤ n)

/-- The three alternatives are literal deletion, ordinary type two,
and absorption (types three and four distinguished by H nonempty/empty). -/
def SoftParts (T : TowerFull m n 10 0 (k : ℕ∞))
    (P u Q a L M R : Wd m) : Prop :=
  (L=P ∧ R=Q ∧ u=(List.replicate n a).flatten++M ∧ FracPower a M) ∨
  (∃ V d₁ d₂ d₃ G e₁ e₂ e₃, TurnCompl n a u V ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L d₁ d₂ d₃ G e₁ e₂ e₃ R ∧
    M=d₃++G++e₃ ∧
    ((FracPower (invRev a) G ∧ n*a.length ≤ u.length+20*a.length+G.length) ∨
      (FracPower a G ∧ n*a.length ≤ u.length))) ∨
  (∃ H E₃ Y D, M=H++E₃++Y ∧ Y <:+ u ∧ Q=D++R ∧ (Y=[] ∨ D=[]) ∧
    n*a.length < u.length+20*a.length ∧ SoftLoss T P u Q a L H E₃ (Y++R))

def SoftSpans (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P u Q a X : Wd m) : Prop :=
  ∃ L M R, X=L++M++R ∧ L <+: P ∧ R <:+ Q ∧ Seam (nextRoots T one) L M R ∧
    SoftParts T P u Q a L M R

/-- For an unprepared product, retain both sides, the common cancelled
tail and its reducedness witness. The last preparation turn otherwise
retains the two blocks x,y in the fixed operands. -/
def SoftShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) : Prop :=
  (∃ D₁ D₂ K, Sec72.Free (nextRoots T one).set 10 M ∧
    Sec72.Free (nextRoots T one).set 10 D₁ ∧ Sec72.Free (nextRoots T one).set 10 D₂ ∧
    X=U++D₁++K ∧ Z=invRev K++D₂++V ∧ FreeGroup.reduce (X++Z)=(U++D₁)++(D₂++V)) ∨
  (∃ P x E y Q a, P++x <+: X ∧ y++Q <:+ Z ∧ Fits (roots (withRoots T) n) 62 E ∧
    Selection.Root T k a ∧ FracPower a (x++E++y) ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    SoftParts T P (x++E++y) Q a U M V)

theorem soft_nil : Sec72.Free (nextRoots T one).set 10 [] := by
  intro a ha bad
  have := ((nextRoots T one).primitive _ ha).length_pos
  have ll := bad.length_le
  rw [length_flatten_replicate,List.length_nil] at ll
  omega

theorem soft_side (side : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Side A) :
    Sec72.Free (nextRoots T one).set 10 A := by
  rw [nextRoots_ctx T (withRoots T) one rfl]
  exact (selected_axioms one (D:=withRoots T) rfl).side_runs A side

theorem SoftParts.layout (h : SoftParts T P U Q a L M R)
    (rt : Selection.Root T k a) (fr : FracPower a U) : SoftLayout T one M := by
  rcases h with ⟨_,_,_,f⟩ | ⟨_,_,_,_,G,_,_,_,_,cut,rfl,s⟩ |
    ⟨H,E₃,Y,D,rfl,sy,_,_,_,d₁,d₂,d₃,e₁,e₂,e,t,td,te,_,eq,_⟩
  · exact ⟨[],M,[],by simp,soft_nil,.inr ⟨.inr ⟨_,rt,f⟩,soft_nil⟩⟩
  · refine ⟨_,_,_,rfl,soft_side ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩,
      .inr ⟨.inr ?_,soft_side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩⟩⟩
    rcases s with s|s
    · exact ⟨_,rt.inverse le_rfl,s.1⟩
    · exact ⟨_,rt,s.1⟩
  refine ⟨_,_,_,rfl,?_,.inl ⟨soft_side ⟨_,_,_,te,.inr (.inr rfl)⟩,
    .inr ⟨a,rt,Sec72.fracPower_infix fr sy.isInfix⟩⟩⟩
  intro b hb sub
  exact soft_side (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩ _ hb
    (sub.trans (show H <+: d₃ from ⟨_,eq.symm⟩).isInfix)

theorem SoftShape.layout (h : SoftShape T one X Z U M V) : SoftLayout T one M := by
  rcases h with ⟨_,_,_,f,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rt,fr,_,parts⟩
  · exact ⟨[],M,[],by simp,soft_nil,.inl ⟨f,.inl rfl⟩⟩
  exact parts.layout rt fr

end Burnside253.Paths.Track
