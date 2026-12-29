-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ShiftHidden

/-! Inside the auxiliary ten-copy chart every missing site in the seventh
copy has an earlier missing copy. The large left contact translates with
it, since its own start is strictly inside the power. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Square (Span Bar)
variable {m n k N M i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain} {I : Span}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}

theorem raw_stop {d z p : ℕ} {I : Span} (ha : NewFree T a) (old : Z ∈ T.Can k)
    (sub : (List.replicate 10 a).flatten <:+: Z)
    (ex : X.w = L++(List.replicate d a).flatten++U)
    (reg : Square.Rich (nextRoots T hn) X.w p I) (start : I.start ≤ L.length+z) (room : z+2*a.length ≤ d*a.length) :
    I.stop < L.length+z+2*a.length := by
  by_contra! bad
  obtain ⟨u,hit,_,s⟩ := reg.hit
  have good := Marks.mem_iff.mp hit
  have st : I.start = u.start := by rw [s]
  have en : I.stop = u.stop := by rw [s];exact Nat.add_sub_of_le good.run.order
  obtain ⟨b,hb,r,line⟩ := good.current
  let A := (List.replicate d a).flatten
  let V := (A.drop z).take (2*a.length)
  have len : V.length = 2*a.length := by
    unfold V A
    rw [List.length_take,List.length_drop,length_flatten_replicate]
    omega
  have fa : FracPower a V :=
    ⟨d,(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  have fb : FracPower b V := by
    apply fracPower_of_letters ((nextRoots T hn).primitive _ hb).length_pos (ρ:=r+(L.length+z))
    intro t ht
    rw [len] at ht
    have bound : z+t < A.length := by unfold A;rw [length_flatten_replicate];omega
    unfold V
    rw [List.getElem?_take_of_lt ht,List.getElem?_drop,← at_middle L A U bound]
    have rd := good.run
    rw [ex,line] at rd
    unfold A
    rw [rd.at_pos _ (by omega) (by omega),lineOf_pw]
    simp only [Nat.add_assoc]
  rw [nextRoots_eq T (Burnside253.Step.withRoots T) hn rfl] at hb
  exact (splice_overlap hn rfl ha.1 ha.2.2 old sub hb fa fb).ne len



theorem Index.seventh (ix : Index (nextRoots T hn) N p X)
    (front : ∀ d, Forward ix d)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (pos : d ≤ L.length+3*a.length)
    (six : ix.ReadyBand (d+1) (L.length+6*a.length)) :
    ix.ReadyBand (d+1) (L.length+7*a.length) := by
  intro r I reg left right
  rcases lt_or_ge I.stop (L.length+6*a.length) with early|late
  · exact six r I reg left early
  have deep : L.length+4*a.length < I.start := by
    by_contra! low
    have := raw_stop ha old sub ex reg low (by omega)
    omega
  have bl := Index.block_shift ex (by decide)
  let J : Span := ⟨I.start-a.length,I.width⟩
  have js : J.start+a.length = I.start := by simp only [J];omega
  have jw : J.width = I.width := rfl
  have je : J.stop+a.length = I.stop := by unfold Span.stop;omega
  have hit : Square.Rich (nextRoots T hn) X.w r J :=
    bl.symm.rich reg (by omega) (by omega) (by omega) jw.symm
  obtain ⟨j,hj,s,v⟩ := six r J hit (by omega) (by omega)
  have small := (front (J.stop+1)).light j hj (by rw [s];omega)
  rw [s,v] at small
  apply (front (I.stop+1)).covers _ _ reg (by omega)
  rcases small with big|small
  · exact .inl (bl.marked big (by omega) (by omega) (by omega) jw)
  right
  intro b H bar rich lt
  by_contra! heavy
  have hb : H.stop < I.stop := bar.order (LetterBlock.bar reg) lt
  have deep' : L.length+2*a.length < H.start := by
    by_contra! low
    have := raw_stop ha old sub ex rich low (by omega)
    have := (LetterBlock.bar reg).pos
    unfold Span.contact at heavy
    omega
  let K : Span := ⟨H.start-a.length,H.width⟩
  have ks : K.start+a.length = H.start := by simp only [K];omega
  have kw : K.width = H.width := rfl
  have ke : K.stop+a.length = H.stop := by unfold Span.stop;omega
  have copy : Square.Rich (nextRoots T hn) X.w b K :=
    bl.symm.rich rich (by omega) (by omega) (by omega) kw.symm
  have stop := small _ _ (LetterBlock.bar copy) copy (by omega)
  unfold Span.contact at stop heavy
  omega

theorem Records.complete_or_hidden (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (front : ∀ d, Forward ix d) (dest : ∀ d, Forward iy d)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    (head : On N i) (room : (X.s i).start+(X.s i).stop ≤ 2*L.length+6*a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j) :
    Incoming.step A n zero i = Incoming.step B n zero i ∨
    ix.ReadyBand (X.s i).start (L.length+7*a.length) := by
  have middle : (X.s i).start ≤ L.length+3*a.length := by unfold Span.stop at room;omega
  have ex' : X.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++U) := by
    rw [ex,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  by_cases six : ix.ReadyBand ((X.s i).start+1) (L.length+6*a.length)
  · right
    intro r I reg left right
    rcases left.eq_or_lt with eq|lt
    · obtain ⟨e,w⟩ := (ix.bar head).inject (LetterBlock.bar reg) eq
      exact ⟨i,head,e,w⟩
    exact ix.seventh front ha old sub ex middle six r I reg lt right
  left
  unfold Index.ReadyBand at six
  push Not at six
  obtain ⟨r,I,reg,left,right,miss⟩ := six
  letI := front (L++(List.replicate 6 a).flatten).length
  letI := dest (L++(List.replicate 6 a).flatten).length
  apply h.hidden_prefix hf ix iy ex' ey head reg left
    (by rw [List.length_append,length_flatten_replicate];omega) _ tg tf
  intro j hj eq
  obtain ⟨s,w⟩ := (ix.bar hj).inject (LetterBlock.bar reg) eq
  exact miss j hj s w

#print axioms Records.complete_or_hidden
end Burnside253.Paths.Track
