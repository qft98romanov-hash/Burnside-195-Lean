-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongGate
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
open First BurnsideOdd.S71d Burnside253.Stage
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c L R P Q : Wd m}

set_option maxHeartbeats 1200000 in
theorem RecoverArm.dense_four [Stable T] (six : Splice6 T) (lb : 195 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    {F H R S : Wd m}
    (h : RecoverArm T' (F++H++R) (F++C) W b)
    (ready : Ready T' (withRoots T') F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 111*a.length < C.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (fr : FracPower b W) (wide : 8*a.length < W.length) (wideQ : b.length ≤ W.length) (largeQ : 4*a.length ≤ b.length)
    (sh : H.length ≤ 95*a.length) :
    ¬QuietPowers T a 37 := by
  intro q1
  have ha := ready.root
  have one : 1 ≤ n := by omega
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  have nb : NewFree T b := ⟨hb.prim,hb.red,fun j hj => by rw [←rels j hj];exact hb.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  obtain ⟨Y,yb,occ⟩ := hb.short one
  rw [can] at za yb
  have old := (TailChart.fixed_strip (by omega) za).1
  apply h.no_five_sharp ready sub large hb lt wide sh
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩

  have q2 : QuietPowers T b 74 :=
    fun _ hc _ => count_next one na old hit q1 hb.prim fw fr wideQ (by omega) hc
  intro G V J K U fv size fj deep x y no
  rw [can] at x y
  have band := quiet_band lb na za hit nb yb occ q1 q2 fv size fj deep x y no
  rw [near_rule lb odd sel pos can rels]
  have result := held_normal (G:=[]) lb odd six sel pos na za hit fv size
    (by rw [List.append_nil];exact x) y (by rw [List.append_nil];exact no) q1
    (by rw [List.append_nil];exact band)
  rwa [List.append_nil] at result

set_option maxHeartbeats 1200000 in
theorem RecoverArm.force_opposed [Stable T] (six : Splice6 T) (lb : 195 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    {F H R S : Wd m}
    (h : RecoverArm T' (F++H++R) (F++C) W b)
    (ready : Ready T' (withRoots T') F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 113*a.length < C.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (fr : FracPower b W) (wide : 8*a.length < W.length) (wideQ : b.length ≤ W.length) (largeQ : 4*a.length ≤ b.length)
    (sh : H.length ≤ 95*a.length) :
    Opposed T a := by
  by_contra none
  have one : 1 ≤ n := by omega
  have thick := h.dense_four six lb odd sel pos can rels ready sub (by omega) hb lt fr wide wideQ largeQ sh
  have ha := ready.root
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  rw [can] at za
  apply h.no_seven ready sub large hb lt wide wideQ largeQ sh
  intro G V J K U fv size fj deep x y no
  rw [can] at x y
  have band := opposed_band (Stable.mix (T:=T)) odd lb na za hit none fv size fj deep x y no
  rw [near_rule lb odd sel pos can rels]
  exact dense_band lb odd six sel pos na za hit thick fv size x y no band

#print axioms RecoverArm.force_opposed
end Burnside253.Paths.WindowTurn
