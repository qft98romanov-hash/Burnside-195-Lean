-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ShiftSeven
import Burnside253.CornerOverlap
import Burnside253.GlueHidden

/-! Two separators inside a power of length six. If the left and right
marks each consume a separator, their periods force two short shifts of
the long stream, which contradict primitivity. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {s u t v j : ℕ}

private theorem shift_one (h : Match x y s u) (j : ℕ) (d : ℕ) (hd : y.p+d=x.p) :
    ∀ i, s+j*x.p+y.p ≤ i → i < s+j*x.p+u → x.letter (i+d) = x.letter i := by
  intro i lo hi
  let a := i-j*x.p-y.p
  have eq : i = a+y.p+j*x.p := by unfold a;omega
  rw [eq,Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic,
    Nat.add_assoc,hd,x.periodic]
  rw [h a (by omega) (by omega),h (a+y.p) (by omega) (by omega),y.periodic]

theorem six_shifts (h : Match x y s u) (g : Match x z t v)
    (p : y.p < x.p) (q : z.p < x.p) (len : t+v = s+6*x.p)
    (both : 3*x.p < u+v) : False := by
  have short : v < x.p+z.p := by
    by_contra! bad
    have := congrArg Line.p (eq_of_sum g bad)
    omega
  let d := x.p-y.p
  let e := x.p-z.p
  have hd : y.p+d=x.p := Nat.add_sub_of_le p.le
  have he : z.p+e=x.p := Nat.add_sub_of_le q.le
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e)
    (shift_one h 5 d hd) (shift_one g 0 e he) (by omega) (by omega) (by omega)
  have := y.pos
  omega

end Burnside253.Geometry

namespace Burnside253.Paths.Track.Index
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
variable {m n k i j N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}
    {a b U V L Z D B C H K : Wd m} {x : Line (Fin m × Bool)} {s t : ℕ}

private theorem reads_ten (cx : (nextRoots T hn).family.current x) (rd : Reads U x s t)
    (hb : Selection.Root T k b) (eq : U = H++ten b++K) (lo : s ≤ H.length)
    (hi : H.length+(ten b).length ≤ t) : x.p < 10*b.length := by
  obtain ⟨r,run⟩ := (frac_iff hb.prim H (ten b) K).mp ⟨10,List.infix_refl _⟩
  rw [eq] at rd
  have hit := run.common rd le_rfl lo le_rfl hi
  rw [Nat.add_sub_cancel_left,ten,length_flatten_replicate] at hit
  have cur : (nextRoots T hn).family.current (lineOf b hb.prim r) := ⟨b,hb,r,rfl⟩
  by_contra! bad
  exact (nextRoots T hn).family.exclude cur cx bad H.length H.length
    (fun i h => hit _ (by omega) (by change i < 10*b.length at h;omega))

theorem split_six (ix : Index (nextRoots T hn) N p O) (ha : Primitive a)
    (ex : O.w = L++(List.replicate 6 a).flatten++U)
    (hb : Selection.Root T k b)
    (eq : (List.replicate 3 a).flatten = D++ten b++B++ten b++C)
    (len : (ten b++B).length = a.length)
    (left : On N i) (right : On N j)
    (start : (O.s i).start ≤ L.length)
    (stop : L.length+6*a.length ≤ (O.s j).stop)
    (first : L.length+a.length+D.length < (O.s i).stop) :
    L.length+3*a.length+D.length+(ten b).length ≤ (O.s j).start := by
  by_contra! bad
  obtain ⟨u,hit,si,_⟩ := ix.label left
  obtain ⟨w,hit',sj,_⟩ := ix.label right
  obtain ⟨_,y,cy,_,ry⟩ := Square.marked_bar hit
  obtain ⟨_,z,cz,_,rz⟩ := Square.marked_bar hit'
  rw [si] at start first
  rw [sj] at stop bad
  have l := congrArg List.length eq
  simp only [List.length_append,length_flatten_replicate] at l len
  have eb : (ten b).length = 10*b.length := length_flatten_replicate _ _
  have p : y.p < a.length := by
    apply lt_of_lt_of_le _ (show 10*b.length ≤ a.length by omega)
    apply reads_ten cy ry.toReads hb (H:=L++D)
      (K:=B++ten b++C++(List.replicate 3 a).flatten++U)
    · rw [ex,show 6 = 3+3 by decide,flatten_replicate_add]
      conv => lhs; arg 1;arg 2;arg 1; rw [eq]
      simp only [List.append_assoc]
    · rw [List.length_append];omega
    · rw [List.length_append];omega
  have q : z.p < a.length := by
    apply lt_of_lt_of_le _ (show 10*b.length ≤ a.length by omega)
    apply reads_ten cz rz.toReads hb (H:=L++(List.replicate 3 a).flatten++D++ten b++B)
      (K:=C++U)
    · rw [ex,show 6 = 3+3 by decide,flatten_replicate_add]
      conv => lhs; arg 1;arg 2;arg 2; rw [eq]
      simp only [List.append_assoc]
    · simp only [List.length_append,length_flatten_replicate];omega
    · simp only [List.length_append,length_flatten_replicate];omega
  obtain ⟨r,rd⟩ := (frac_iff ha L (List.replicate 6 a).flatten U).mp ⟨6,List.infix_refl _⟩
  rw [←ex,length_flatten_replicate] at rd
  let E := L.length+6*a.length
  let u := min E (Square.span u).stop
  let t := max L.length (Square.span w).start
  have a₀ := rd.common ry.toReads (l:=L.length) (r:=u) le_rfl start (min_le_left ..) (min_le_right ..)
  have b₀ := rd.common rz.toReads (l:=t) (r:=E) (le_max_left ..) (le_max_right ..) le_rfl stop
  apply six_shifts a₀ b₀ p q
  · change t + (E-t) = L.length + 6*a.length
    unfold t E
    omega
  · change 3*a.length < u-L.length+(E-t)
    unfold u t E
    omega

end Burnside253.Paths.Track.Index
