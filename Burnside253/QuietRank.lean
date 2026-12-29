-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

open Decided (fixedWords)

variable {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}

theorem no_quiet [Stable T] [Splice6 T] (lb : 195 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0<k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (oldProduct : QuietClear T lb)
    (r : Ready T' (withRoots T') F H R a S)
    (sub : H++B++W <+: (List.replicate n a).flatten)
    (large : 113*a.length < H.length+B.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (recov : RecoverArm T' (F++H++R) (F++(H++B)) W b)
    (late : 92*a.length ≤ H.length) (early : H.length ≤ 94*a.length)
    (wide : 0<W.length) (quiet : QuietPowers T a 12) : False := by
  obtain ⟨K,J,Y,d,q,line,enough,eq⟩ := recov
  let D := F++(H++B)++W++invRev K
  let Z := invRev (K++invRev W++(J++Y))
  let X := F++H++R
  have x : X ∈ fixedWords T := by rw [←can];exact r.can
  have z : Z ∈ fixedWords T := by
    rw [can] at q
    exact fixed_rev146 (by omega) q
  have val : Decided.rule227 lb T (X++Z) = D := by
    rw [←near_rule lb odd sel pos can rels]
    exact recover_old d eq
  obtain ⟨L,E,R',U,M,V,pre,suf,prep,structured,win⟩ := oldProduct X Z x z
  rw [val] at prep
  have ml : ¬ReachesLeft D L (F++H) := by
    rintro ⟨P,h,u,e⟩
    exact missed_left r sub wide (show D=F++(H++B)++W++invRev K from rfl) ⟨P,h,u.trans pre,e⟩
  obtain ⟨G,room,no⟩ := missed_right (D:=D) (Z:=Z) (F:=F) (K:=K) (U:=Y) r.pos r.root hb lt
    sub (by omega) line enough rfl rfl
  have mr : ¬ReachesRight D R' G := by
    rintro ⟨P,h,u,e⟩
    exact no ⟨P,h,u.trans suf,e⟩
  have px : (List.replicate 113 a).flatten <+: H++B++W :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le (by omega : 113≤n)) sub
      (by rw [length_flatten_replicate,List.length_append,List.length_append];omega)
  obtain ⟨A,hA⟩ := px
  have w : D=F++(List.replicate 113 a).flatten++(A++invRev K) := by
    rw [← List.append_assoc,List.append_assoc F,hA]
    simp only [D,List.append_assoc]
  have ha : NewFree T a := ⟨r.root.prim,r.root.red,fun j hj => by
    rw [←rels j hj];exact r.root.fresh j hj⟩
  exact quiet_impossible prep lb x z pre suf ml mr structured win quiet ha w
    (by rw [List.length_append];omega) (by rw [List.length_append];omega) room

#print axioms no_quiet
end Burnside253.Paths.WindowTurn
