-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeftChart

/-! The periodic obstruction reaches the actual boundary match,
even when its input entry was trimmed. The final differing query
must continue at the same counter, and the relabeling transports
that continuation without changing the counter. -/
namespace Burnside253.Paths.Track.Records.Trimmed
open Descending Adaptive Incoming
variable {A B : Chain} {n : ℤ} {u : ℕ} (t : Trimmed A B u)
include t
theorem continues_at {k : ℕ} {s : Bool}
    (diff : request n (walk A u true) k s ≠ request n (walk B u true) k s) :
    (atSite A u true).calc.Continues n (phase (atSite A u true) k) s := by
  intro same
  have cmp := t.pref.shared_test t.payCol n k s
  have f : flat (atSite B u true).t := t.payFlat
  have eq := calc_flat (n:=n) (c:=atSite B u true) f (phase (atSite B u true) k) s
  apply diff
  rw [walk_eq t.pref.lastA,walk_eq t.pref.lastB,request_flat (c:=atSite B u true) f,
    request,ite_eq_left same]
  exact cmp.trans eq


end Burnside253.Paths.Track.Records.Trimmed

