-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawPair
import Burnside253.SoftRaw

/-! Local bounds for the interval before a returning occurrence.
The argument can spend up to 39 periods on the gap. The intended
costs are 10+12+10 on a full arm and 12+10 on a clipped arm. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
variable {m n k c s t u K J i N d R : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ}
    {O Y : Config m} {F G W L U a S V B P X : Wd m} {E : Roots (Fin m × Bool)}

def ReturnGap (E : Roots (Fin m × Bool)) (X : Wd m) (s t K : ℕ) : Prop :=
  ∀ x, E.family.current x → ∀ l r, Reads X x l r → s ≤ l → r ≤ t → r ≤ l + K*x.p

theorem ReturnGap.side (h : Geometry.Side E.family X s t) : ReturnGap E X s t 10 :=
  fun _ cx _ _ rd le hi => (h.bound cx rd le hi).le

theorem ReturnGap.append (left : ReturnGap E X s t K) (right : ReturnGap E X t u J) :
    ReturnGap E X s u (K+J) := by
  intro x cx l r rd low high
  rw [Nat.add_mul]
  rcases le_total r t with stop|after
  · have := left x cx l r rd low stop
    omega
  rcases le_total t l with start|before
  · have := right x cx l r rd start high
    omega
  have := left x cx l t (rd.restrict le_rfl before after) low le_rfl
  have := right x cx t r (rd.restrict before after le_rfl) le_rfl high
  omega

theorem ReturnGap.mono (h : ReturnGap E X s t K) (le : s ≤ u) (hi : d ≤ t) (cost : K ≤ J) :
    ReturnGap E X u d J := by
  intro x cx l r rd lo high
  exact (h x cx l r rd (le.trans lo) (high.trans hi)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ cost) _)

theorem GridSlice.return_gap (sl : GridSlice O.w Y.w c s R)
    (pre : U <+: X) (src : U <+: O.w) (fit : U.length=s+(d-c)) (le : d ≤ R)
    (st : Stream12 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : R ≤ F.length+10*W.length) :
    ReturnGap (nextRoots T hn) X s U.length 12 := by
  intro x cx l r rd low high
  by_cases cd : c ≤ d
  · have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src cd le fit.ge
    obtain ⟨y,cy,per,read⟩ := sub.transfer cx rd low (high.trans fit.le)
    have := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
    omega
  omega

/-- Every reading starting before the returning occurrence loses
at most eleven periods beyond the end of the gap. -/
theorem ReturnGap.short (gap : ReturnGap E X s t K) (cost : K ≤ 35)
    {J : Span} {p : ℕ} (bar : Bar E X p J) (pos : t = J.start)
    {x : Line (Fin m × Bool)} {l r : ℕ}
    (cx : E.family.current x) (rd : Reads X x l r) (start : l < t) :
    r < max s l + 46*x.p := by
  have bound := raw_overlap bar cx rd (start.trans_eq pos)
  have posx := x.pos
  by_cases lo : max s l ≤ min r t
  · have sub := rd.restrict (le_max_right _ _) lo (min_le_left _ _)
    have := gap x cx _ _ sub (le_max_left _ _) (min_le_right _ _)
    have := Nat.mul_le_mul_right x.p cost
    omega
  have := x.pos
  omega

theorem ReturnGap.short32 (gap : ReturnGap E X s t K) (cost : K ≤ 32)
    {J : Span} {p : ℕ} (bar : Bar E X p J) (pos : t = J.start)
    {x : Line (Fin m × Bool)} {l r : ℕ}
    (cx : E.family.current x) (rd : Reads X x l r) (start : l < t) :
    r < max s l + 43*x.p := by
  have bound := raw_overlap bar cx rd (start.trans_eq pos)
  have posx := x.pos
  by_cases lo : max s l ≤ min r t
  · have sub := rd.restrict (le_max_right _ _) lo (min_le_left _ _)
    have := gap x cx _ _ sub (le_max_left _ _) (min_le_right _ _)
    have := Nat.mul_le_mul_right x.p cost
    omega
  have := x.pos
  omega

theorem ready_gate {A : Wd m} (h : Ready T D L U A a S) : ten a <+: U :=
  S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    ⟨S,h.eq⟩ (by rw [ten,length_flatten_replicate];have := h.large;omega)

theorem ready_bar {A : Wd m} (h : Ready T D L U A a S)
    (sel : D.Rel = Selection.nextRel T k) (init : O.w = L++U++A) :
    Bar (nextRoots T hn) O.w a.length ⟨L.length,U.length⟩ := by
  obtain ⟨x,cx,per,rd⟩ := run_of_maxOcc (nextRoots_ctx T D hn sel) h.maximal
    ((at_root sel hn).mpr h.root) ⟨n,(show U <+: _ from ⟨S,h.eq⟩).isInfix⟩
  rw [init]
  exact ⟨⟨h.large,Closed.of_maxOcc (nextRoots_ctx T D hn sel) h.maximal⟩,x,cx,per,rd⟩

theorem ready_after {A : Wd m} (h : Ready T D L U A a S)
    (sel : D.Rel = Selection.nextRel T k) (init : O.w=L++U++A)
    (long : 21*a.length ≤ U.length)
    (ord : Ordered (nextRoots T hn) N p O) (on : On N i)
    (late : L.length < (O.s i).start) : (L++ten a).length ≤ (O.s i).start := by
  have bar := ready_bar (hn:=hn) h sel init
  have touch := (bar.contact (ord.bar _ on) late).1
  change L.length + U.length - (O.s i).start < 11*a.length at touch
  rw [List.length_append,ten,length_flatten_replicate]
  omega

end Burnside253.Paths.Track
