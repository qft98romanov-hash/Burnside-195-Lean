-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.MirrorInit
import Burnside253.ReflectCoord

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

namespace Computed

theorem reflection [st : Stable T] (c : Computed T X Z) (d : Computed T Y W) (eq : Y = invRev X) :
    W = invRev Z := by
  obtain ⟨g,ix,h,tg⟩ := c
  obtain ⟨_,_,_,f,base,iy,hf,tf⟩ := g.reversed_chart ix (by have := st.lb;omega)
  exact (d.functional (.make f iy hf tf) (eq.trans base.word.symm)).trans
    (h.reflect_output hf base tg tf).word

#print axioms reflection
end Computed
end Burnside253.Paths.Hub
