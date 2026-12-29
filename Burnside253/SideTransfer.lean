-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideSingle

/-! Transfer with an asymmetric boundary. The output word needs
two intervening separators on its input, the fixed operand just one.
The second may extend beyond the common prefix when the first survives. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k


theorem Records.transfer_last (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) N' p' O')
    [Forward ix (P++ten b).length] [Forward iy (P++ten b).length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (fixed : Incoming.ZeroTest B n) (hi : On N i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (after' : On N' (i+1) → (P++ten b).length ≤ (O'.s (i+1)).start)
    (link : P++ten b++Q++ten c <+: O'.w ∨
      ∃ V, (g.v (patch i false true false)).w = V++ten b++(Q++ten c++U)) :
    Incoming.solve A n i = false := by
  have wide : (O.s i).stop < (P++ten b).length := by
    have := hb.prim.length_pos
    rw [List.length_append,ten,length_flatten_replicate];omega
  have ex : O.w = P++ten b++(Q++ten c++U) := by simp only [e,List.append_assoc]
  have pref := h.prefix_match hf ix iy ex e' hi wide tg tf
  have mks j (lo : 0 < j) (le : j ≤ i) :=
    (ix.prefix_sites iy ex e' hi wide j ⟨lo,le.trans hi.2⟩ le).2
  have on := hf.isOn.mp pref.lastB
  have data : (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
      g.priority listCode i = f.priority listCode i ∧
      (∀ l s, g.mark (patch i l s false) i 87 ↔ f.mark (patch i l s false) i 87) := by
    rcases link with ⟨V,hv⟩ | kept
    · exact g.barrier_tag_column f hi on e hv.symm hb hc before mks listCode
    exact g.kept_tag_column f hi on ex e' hb kept before mks listCode
  refine h.last_from_columns hf pref fixed data.1 data.2.2 ?_ ?_ ?_
  · intro l s
    change (entry A i).F l s false = (entry A i).F l s true
    rw [h.reading _ pref.lastA,h.reading _ pref.lastA,g.barrier_flat hi e hb hc before after]
  · intro l r _
    cases r
    · rfl
    rw [hf.reading _ pref.lastB,hf.reading _ pref.lastB,
      f.unturned on e' hb (by rw [←(mks i hi.1 le_rfl).1];exact before) after']
  · intro L R S
    rw [tg _ pref.lastA,tf _ pref.lastB,data.2.1]
    rfl

end Burnside253.Paths.Track

