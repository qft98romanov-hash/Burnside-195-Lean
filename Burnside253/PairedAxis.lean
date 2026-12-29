-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairedReading
import Burnside253.Relate
import Burnside253.PinRecords

/-! Partial changes of coordinates between independently indexed words. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

structure Contact (g : Cube T D hn N p O) (_f : Cube T D hn M q Y) (x : State) : Prop where
  word : (g.v x).w = Y.w

namespace Contact
variable (c : Contact g f x)
include c

theorem order : Incoming.OrderedPairs (MatchSites N M (g.v x) Y) :=
  fun _ _ _ _ e t => e.lt t (g.valid x).toOrdered f.pin_start

theorem before (e : MatchSites N M (g.v x) Y i j) :
    (g.v x).pre i = Y.pre j ∧ (g.v x).phase p i = Y.phase q j := by
  simp only [Config.pre,Config.phase,c.word,e.2.2,e.period (g.valid x).toOrdered f.pin_start c.word,
    and_self]

theorem after {a b : State} (ab : Together (MatchSites N M (g.v x) Y) a b) :
    (g.v (renameBits x a)).w = (f.v b).w ∧
    ∀ i j, MatchSites N M (g.v x) Y i j →
      (g.v (renameBits x a)).pre i = (f.v b).pre j ∧ g.w (renameBits x a) i = f.w b j := by
  obtain ⟨w,t⟩ := g.relate_zero f c.word (a:=a) (b:=b)
    ⟨ab.1,fun i _ => ab.2.1 i,fun j _ => ab.2.2 j⟩
  refine ⟨w,fun i j e => ⟨?_,(t i j e).width (g.valid _).toOrdered (f.valid _).toOrdered w⟩⟩
  rw [Config.pre,Config.pre,w,(t i j e).2.2]

theorem paired (h : Records g A) (hf : Records f B) :
    Paired (relabel A x) B (MatchSites N M (g.v x) Y) := by
  refine ⟨fun _ _ e => ⟨(h.renamed x).mpr e.1,hf.isOn.mpr e.2.1⟩,
    fun _ _ _ _ e t => e.eq_iff t (g.valid _).toOrdered f.pin_start,?_,
    h.linear_shift x,hf.linear,?_⟩
  · intro i j e
    rw [relabel_entry ((h.renamed x).mpr e.1)]
    dsimp only [relabelEntry]
    rw [h.period _ (h.isOn.mpr e.1),hf.period _ (hf.isOn.mpr e.2.1),
      e.period (g.valid _).toOrdered f.pin_start c.word]
  · intro a b ab i j e
    rw [h.read_shift e.1,hf.read_at e.2.1,((c.after ab).2 _ _ e).2]

theorem anchor (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j) (b : Bool) :
    f.leftAt j b false =
      Cube.axis (x i) (g.coord x i) (g.leftAt i (swap (x i) b) (swap (x (i-1)) false)) := by
  let a := duo i i b false
  let v := duo j j b false
  have hi := e.1
  have hj := e.2.1
  have hx := hi.1
  have hy := hj.1
  have corr : g.corr (renameBits x a) i = g.corr x i := by
    apply g.corr_before hi
    intro t _ lt
    rw [renameBits,show a t = false by simp [a,duo,switch,ne_of_lt lt]]
    cases x t <;> rfl
  have uv : Together (MatchSites N M (g.v x) Y) a v :=
    (c.paired h hf).pair_duo e e b false
  have u := f.pre_walk hj v
  rw [← ((c.after uv).2 i j e).1,g.pre_walk hi,corr,
    f.corr_initial hj (by intro t _ lt;simp [v,duo,switch,ne_of_lt lt]),
    one_mul,← (c.before e).2,g.vertex_phase hi] at u
  rw [← (c.before e).1,g.pre_walk hi x,mul_assoc (g.corr x i * T.toTower.cls k (O.pre i))] at u
  have t := mul_left_cancel u
  have ax : f.coord v j = Cube.axis (x i) (g.coord x i) (g.coord (renameBits x a) i) := by
    unfold Cube.axis
    cases bit : x i
    · simp only [bit,signedRoot,Bool.false_eq_true,↓reduceIte,← walk_add] at t
      have eq := walk_injective T (g.phase_root hi) t
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    · simp only [bit,signedRoot,↓reduceIte,walk_inv,← walk_add] at t
      have eq := walk_injective T (g.phase_root hi) t
      simp only [↓reduceIte]
      omega
  rw [f.coord_actual hj,g.coord_actual hi (renameBits x a)] at ax
  simpa only [a,v,renameBits,duo,switch,show i-1 ≠ i by omega,show j-1 ≠ j by omega,
    ↓reduceIte] using ax

end Contact
end Burnside253.Paths.Track
