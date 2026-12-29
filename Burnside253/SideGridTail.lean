-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridResidual

/-! The absorption and literal cases of product preparation. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {Y : Wd m}

theorem grid_empty {q : ℕ} : Fits (nextRoots T one).set q [] := by
  intro b _ R sub _
  have := sub.length_le
  rw [List.length_nil] at this
  omega

theorem grid_tail (pos : 1 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (small : U.length ≤ n*a.length + 11*a.length)
    (cost : n*a.length ≤ U.length + 49*a.length)
    (res : T.can k (P++V++Q) = L++(A++B)++Y) (tail : TurnTail n 10 a U Q Y)
    (left : L <+: P) (fit : Fits (nextRoots T pos).set 40 (A++B))
    (fa : NoRigid (nextRoots T pos) A) (fb : NoRigid (nextRoots T pos) B)
    (pl : A ≠ [] → ∃ D, P=L++D ∧ Fits (nextRoots T pos).set 20 D) :
    GridSpans T pos P U Q a (T.can k (P++V++Q)) := by
  rcases tail_split249 pos rfl rt can occ pre large hv res tail with (s|⟨W,e,sw,f⟩)|⟨W,e,h⟩
  · exact ⟨L,A++B,Y,res,left,s,.of_fit (fit.mono (by decide)),
      A,B,[],by rw [List.append_nil],fa,fb,NoRigid.nil,pl,fun f => False.elim (f rfl),fun _ => by omega, fun h => False.elim (by omega)⟩
  · rw [← nextRoots_eq T (withRoots T) pos rfl] at f
    have fw : FracPower a W := ⟨i,sw.isInfix.trans pre.isInfix⟩
    have nw : NoRigid (nextRoots T pos) W := by
      intro G;exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt) fw
    exact ⟨L,A++B++W,Q,by rw [res,e];simp only [List.append_assoc],left,List.suffix_refl _,
      .of_fit ((fit.append f).mono (by decide)),A,B,W,rfl,fa,fb,nw,pl,
      fun _ => ⟨[],by simp,grid_empty⟩,fun _ => by omega, fun h => False.elim (by omega)⟩
  · have f := remainder (D:=withRoots T) pos rfl rt pre small e
    rw [← nextRoots_eq T (withRoots T) pos rfl] at f
    have fw : FracPower a W := ⟨i,(show W <:+ U from ⟨_,e.symm⟩).isInfix.trans pre.isInfix⟩
    apply GridSpans.single cost (.of_fit (f.mono (by decide))) _ (res.trans h)
    intro G;exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt) fw

theorem grid_forms (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    GridSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have high := Nat.mul_le_mul_right a.length hn
  by_cases cost : n*a.length ≤ U.length + 49*a.length
  swap
  · have bad := lt_of_not_ge cost
    have eq : U++invRev V = (List.replicate n a).flatten := by
      rcases hv with eq|eq
      · exact eq
      rw [eq,List.length_append,length_flatten_replicate] at bad;omega
    have ready : Ready T (withRoots T) P U Q a (invRev V) :=
      ⟨can,rt,occ,eq,by omega,by omega⟩
    obtain ⟨X,B,Z,_,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,_,_,cut,_⟩ := ready.exists_corresponding sel
    rw [FreeGroup.invRev_invRev] at cut
    exact grid_type2 hn rt can occ pre long small hv cut
  have h3 := selected_ih3 T (withRoots T) pos sel
  have ha := (at_root sel pos).mpr rt
  have old : P++U++Q ∈ (setData T (withRoots T)).Can k := by
    rw [setData_Can_of_le T (withRoots T) le_rfl];exact can
  have large : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  have cuts := (setData T (withRoots T)).lemma_4_25_i_gen (i:=k) (by simp) h3
    ((setData T (withRoots T)).toTower.sideFree_zero k h3) (by omega) ha old
    (fun L c h f => by
      have := (occ.2 [c] [] L Q h (by simp) ⟨a,ha,by simpa using f⟩).1
      contradiction)
    (fun R c h f => by
      have := (occ.2 [] [c] P R (by simp) h ⟨a,ha,by simpa using f⟩).2
      contradiction) pre large hv
  rcases cuts with ⟨L,D₁,D₂,D₃,W,E₁,E₂,E₃,R,h⟩|⟨L,D₁,H,E₃,Z,h⟩|⟨L,E₃,Z,h⟩
  · exact grid_type2 hn rt can occ pre long small hv
      ⟨h.hL,h.hR,h.hv,h.hres,h.hne,h.triD,h.triE⟩
  · obtain ⟨D₂,D₃,t,td,eq⟩ := h.triD
    obtain ⟨E₁,E₂,te⟩ := h.triE
    have d := grid_fit (one:=pos) (A:=D₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
    have e := grid_fit (one:=pos) (A:=E₃) ⟨_,_,_,te,.inr (.inr rfl)⟩
    have sub : H <:+: D₃ := ⟨[],t,by simp [eq]⟩
    have s := d.infix sub
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl,List.append_assoc L H E₃] at res
    exact grid_tail pos rt can occ pre large hv small cost res h.tail ⟨_,h.hL.symm⟩
      (s.append e) (NoRigid.infix (NoRigid.side ⟨_,_,_,td,.inr (.inr rfl)⟩) sub)
      (NoRigid.side ⟨_,_,_,te,.inr (.inr rfl)⟩)
      (fun _ => ⟨D₁,h.hL,grid_fit ⟨_,_,_,td,.inl rfl⟩⟩)
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    have e := grid_fit (one:=pos) (A:=E₃) ⟨_,_,_,te,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl] at res
    exact grid_tail (A:=[]) (B:=E₃) pos rt can occ pre large hv small cost
      (by rw [List.nil_append]; exact res) h.tail h.hL
      (by rw [List.nil_append]; exact e.mono (by decide)) NoRigid.nil
      (NoRigid.side ⟨_,_,_,te,.inr (.inr rfl)⟩) (fun f => False.elim (f rfl))

theorem grid_turn (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    GridSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have hp := rt.prim.length_pos
  rcases le_or_gt U.length (n*a.length + 11*a.length) with small|big
  · exact grid_forms hn rt can occ pre long small hv
  rcases hv with eq|eq
  · have := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at this
    omega
  rw [eq] at can occ pre big upper
  simp only [List.length_append,length_flatten_replicate] at big upper
  have p : V <+: (List.replicate i a).flatten := by
    obtain ⟨Z,e⟩ := pre.trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [flatten_replicate_add,List.append_assoc] at e
    exact ⟨Z,List.append_cancel_left e⟩
  have tenV := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    p (by rw [length_flatten_replicate];omega)
  have old := (erase_old pos sel rt can tenV).1
  rw [T.ih6 k le_rfl _ old]
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) pos sel)
    occ ((at_root sel pos).mpr rt) (show FracPower a _ from ⟨i,pre.isInfix⟩)
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])
  have seam : Seam (nextRoots T pos) P V Q :=
    .inr ⟨[],V,[],by simp,grid_empty,grid_empty,x,_,_,cx,short,by simp,by simp,by omega,by omega⟩
  apply GridSpans.single (by rw [eq,List.length_append,length_flatten_replicate];omega) seam _ rfl
  intro M;exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt) ⟨i,p.isInfix⟩

end Burnside253.Paths.Track

