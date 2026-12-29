-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerMixed
import Burnside253.LyndonCarry

/-! Charge an actual intersection to each end of a central bar.
After a turn the charge on that side has been spent. Before the turn
the same charge is the reserve against deletion. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k N i j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Config m} {p : ℕ → ℕ} {s : Finset ℕ}

theorem touch_right (hj : On N j) (hr : On N (j+1)) :
    touch N A j = (A.s j).contact (A.s (j+1)) := by
  rw [touch,ite_eq_left (And.intro hj hr)]

theorem touch_left (hj : On N j) (hl : On N (j-1)) :
    touch N A (j-1) = (A.s (j-1)).contact (A.s j) := by
  have eq := Nat.sub_add_cancel hj.1
  have on : On N (j-1+1) := eq.symm ▸ hj
  rw [touch_right hl on,eq]

theorem Ordered.touches (ord : Ordered F N p A) (hj : On N j) :
    touch N A (j-1) < 11*p j ∧ touch N A j < 11*p j := by
  have pos := (ord.bar j hj).pos
  constructor
  · by_cases hl : On N (j-1)
    · rw [touch_left hj hl]
      exact ((ord.bar _ hl).contact (ord.bar _ hj) (ord.lt _ _ hl hj (by have := hj.1;omega))).2
    · simp only [touch,hl,false_and,ite_false];omega
  · by_cases hr : On N (j+1)
    · rw [touch_right hj hr]
      exact ((ord.bar _ hj).contact (ord.bar _ hr) (ord.lt _ _ hj hr (by omega))).1
    · simp only [touch,hr,and_false,ite_false];omega

theorem small_sum {q r : ℕ} {I J : Span} {W : Wd m} (h : Bar F W q I)
    (b : Bar F W r J) (lt : I.start < J.start) : I.contact J < q+r := by
  have early := h.order b lt
  obtain ⟨_,x,cx,rfl,rx⟩ := h
  obtain ⟨_,y,cy,rfl,ry⟩ := b
  have := rx.ordered_overlap ry cx cy lt early
  have := x.pos
  have := y.pos
  unfold Span.contact
  omega

theorem Ordered.saving (ord : Ordered F N p A) (hj : On N j) (small : HasSmall N p j) :
    (On N (j-1) ∧ p (j-1) ≤ p j ∧ touch N A (j-1) < 2*p j) ∨
    (On N (j+1) ∧ p (j+1) ≤ p j ∧ touch N A j < 2*p j) := by
  rcases small with ⟨hl,le⟩|⟨hr,le⟩
  · left
    refine ⟨hl,le,?_⟩
    rw [touch_left hj hl]
    have := small_sum (ord.bar _ hl) (ord.bar _ hj) (ord.lt _ _ hl hj (by have := hj.1; omega))
    omega
  · right
    refine ⟨hr,le,?_⟩
    rw [touch_right hj hr]
    have := small_sum (ord.bar _ hj) (ord.bar _ hr) (ord.lt _ _ hj hr (by omega))
    omega

theorem allowance_case (N : ℕ) (p : ℕ → ℕ) (i : ℕ)
    (extra : ¬allowance N p i ≤ edgeCredit N i (p i)) :
    HasSmall N p i ∧ allowance N p i = 7*p i ∧ edgeCredit N i (p i) = 0 := by
  unfold allowance at *
  have sm : HasSmall N p i := by
    by_contra neg
    simp [neg] at extra
  rw [ite_eq_left sm] at *
  refine ⟨sm,by omega,?_⟩
  unfold edgeCredit at *
  split_ifs at * <;> omega

theorem Ordered.joint (ord : Ordered F N p A) (hj : On N j)
    (wide : t*p j + 10*p j ≤ (A.s j).width) :
    t*p j + touch N A (j-1) + touch N A j < (A.s j).width + 11*p j := by
  obtain ⟨a,b⟩ := ord.touches hj
  by_cases hl : On N (j-1)
  swap
  · have : touch N A (j-1) = 0 := by simp [touch,hl]
    omega
  by_cases hr : On N (j+1)
  swap
  · have : touch N A j = 0 := by simp [touch,hr]
    omega
  rw [touch_left hj hl,touch_right hj hr]
  exact (ord.bar _ hl).contacts (ord.bar _ hj) (ord.bar _ hr)
    (ord.lt _ _ hl hj (by have := hj.1;omega)) (ord.lt _ _ hj hr (by omega)) wide

theorem Ordered.spent_le (ord : Ordered F N p A) (jOn : On N j) :
    spent N A s j (p j) ≤ debt s j (p j) := by
  have := ord.touches jOn
  unfold spent debt
  split_ifs <;> omega

theorem ordered_rich {u : Square.Label m} {X : Wd m} (mem : u ∈ Marks.all F.family X) :
    Square.Rich F X u.line.p (Square.span u) := by
  have g := Marks.mem_iff.mp mem
  have e : (Square.span u).stop = u.stop := by
    have := g.run.order
    simp only [Square.span,Span.stop,Marks.Mark.width]; omega
  refine ⟨u.line,g.current,rfl,?_,?_⟩
  · rw [e];exact g.run
  · rw [e];exact g.rich

theorem Ordered.start_room (ord : Ordered F N p A) (hj : On N j)
    (reg : Square.Rich F A.w (p j) (A.s j))
    (safe : Marked F A.w (p j) (A.s j) 50 ∨ Discount N A ∅ j (p j)) :
    10*p j + remaining N A ∅ j (p j) ≤ (A.s j).width := by
  rcases safe with full|cold
  swap
  · have small := cold
    obtain ⟨x,cx,px,rx,a,lo,hi,clean⟩ := reg
    have l : touch N A (j-1) + (A.s j).start ≤ a + 10*p j := by
      by_cases hl : On N (j-1)
      · rw [touch_left hj hl]
        have left := ord.bar _ hl
        have lt := ord.lt _ _ hl hj (by have := hj.1;omega)
        have stop := left.order (ord.bar _ hj) lt
        obtain ⟨_,y,cy,_,ry⟩ := left
        by_cases inter : (A.s j).start ≤ (A.s (j-1)).stop
        · have hit := rx.common ry.toReads (l:=(A.s j).start) (r:=(A.s (j-1)).stop)
            le_rfl lt.le stop.le le_rfl
          have := hit.clean_left cx cy (ry.distinct rx lt stop inter).symm lo clean
          unfold Span.contact;omega
        unfold Span.contact;omega
      · simp only [touch,hl,false_and,ite_false]
        omega
    have r : touch N A j + a + 37*p j ≤ (A.s j).stop := by
      by_cases hr : On N (j+1)
      · rw [touch_right hj hr]
        have right := ord.bar _ hr
        have lt := ord.lt _ _ hj hr (by omega)
        have stop := (ord.bar _ hj).order right lt
        obtain ⟨_,y,cy,_,ry⟩ := right
        by_cases inter : (A.s (j+1)).start ≤ (A.s j).stop
        · have hit := rx.common ry.toReads (l:=(A.s (j+1)).start) (r:=(A.s j).stop)
            lt.le le_rfl le_rfl stop.le
          have ck := (x.clean_mul a 47).mpr clean
          have := hit.clean_right cx cy (rx.distinct ry lt stop inter)
            (by omega) ck
          unfold Span.contact;omega
        unfold Span.contact;omega
      · simp only [touch,hr,and_false,ite_false]
        omega
    simp only [remaining,Finset.notMem_empty,ite_false]
    unfold Discount at small
    unfold Span.stop at r hi
    unfold charge;split_ifs <;> omega
  obtain ⟨x,cx,px,rx,a,lo,hi,clean⟩ := full
  have l : touch N A (j-1) + (A.s j).start ≤ a + 10*p j := by
    by_cases hl : On N (j-1)
    · rw [touch_left hj hl]
      have left := ord.bar _ hl
      have lt := ord.lt _ _ hl hj (by have := hj.1;omega)
      have stop := left.order (ord.bar _ hj) lt
      obtain ⟨_,y,cy,_,ry⟩ := left
      by_cases inter : (A.s j).start ≤ (A.s (j-1)).stop
      · have hit := rx.common ry.toReads (l:=(A.s j).start) (r:=(A.s (j-1)).stop)
          le_rfl lt.le stop.le le_rfl
        have := hit.clean_left cx cy (ry.distinct rx lt stop inter).symm lo clean
        unfold Span.contact;omega
      unfold Span.contact;omega
    · simp only [touch,hl,false_and,ite_false]
      omega
  have r : touch N A j + a + 40*p j ≤ (A.s j).stop := by
    by_cases hr : On N (j+1)
    · rw [touch_right hj hr]
      have right := ord.bar _ hr
      have lt := ord.lt _ _ hj hr (by omega)
      have stop := (ord.bar _ hj).order right lt
      obtain ⟨_,y,cy,_,ry⟩ := right
      by_cases inter : (A.s (j+1)).start ≤ (A.s j).stop
      · have hit := rx.common ry.toReads (l:=(A.s (j+1)).start) (r:=(A.s j).stop)
          lt.le le_rfl le_rfl stop.le
        have ck := (x.clean_mul a 50).mpr clean
        have := hit.clean_right cx cy (rx.distinct ry lt stop inter)
          (by omega) ck
        unfold Span.contact;omega
      unfold Span.contact;omega
    · simp only [touch,hr,and_false,ite_false]
      omega
  simp only [remaining,Finset.notMem_empty,ite_false]
  have := charge_le (p j) (touch N A (j-1))
  have := charge_le (p j) (touch N A j)
  unfold Span.stop at hi r
  omega

theorem Ordered.start_stamp (_ord : Ordered F N p A) (_hj : On N j)
    (reg : Square.Rich F A.w (p j) (A.s j))
    (safe : Marked F A.w (p j) (A.s j) 50 ∨ Discount N A ∅ j (p j)) :
    Marked F A.w (p j) (A.s j) (due N A ∅ j (p j)) := by
  by_cases cold : Discount N A ∅ j (p j)
  · simp [due,cold,unpaid]
    obtain ⟨x,c,p',r,a,l,u,cl⟩ := reg
    exact ⟨x,c,p',r,a,l,by omega,cl⟩
  simpa [due,cold] using safe.resolve_right cold

theorem Reserve.start_band {q : ℕ} (bound : q+144 ≤ n) (ord : Ordered F N p A)
    (lower : ∀ j, On N j → Square.Rich F A.w (p j) (A.s j))
    (seed : SafeSeed F N p A)
    (upper : ∀ j, On N j → 2*(A.s j).width ≤ (n+q)*p j) :
    Reserve n N p ∅ A := by
  constructor
  · intro j hj
    simpa [debt] using (lower j hj).width
  · intro j hj _
    have := Nat.mul_le_mul_right (p j) bound
    have hi := upper j hj
    rw [Nat.add_mul] at hi this
    omega
  · intro j hj; simpa using ord.start_room hj (lower j hj) (seed j hj)
  · intro j hj _ G ord'
    exact (ord.start_stamp hj (lower j hj) (seed j hj)).reroot (ord'.bar j hj)
  · simp

theorem Reserve.start (bound : 227 ≤ n) (ord : Ordered F N p A)
    (lower : ∀ j, On N j → Square.Rich F A.w (p j) (A.s j))
    (seed : SafeSeed F N p A)
    (upper : ∀ j, On N j → 2*(A.s j).width ≤ (n+83)*p j) :
    Reserve n N p ∅ A :=
  Reserve.start_band (q:=83) bound ord lower seed upper

/-- This is the key room estimate at 227, with no exceptional periods. -/
theorem Reserve.turn_room (h : Reserve n N p s A) (ord : Ordered F N p A)
    (hj : On N j) (fresh : j ∉ s) :
    (A.s j).width + 31*p j < n*p j := by
  have cap := h.high j hj fresh
  by_cases standard : allowance N p j ≤ edgeCredit N j (p j)
  swap
  · obtain ⟨sm,al,_⟩ := allowance_case N p j standard
    rw [al] at cap
    have limits := ord.touches hj
    have z := ord.saving hj sm
    unfold spent at cap
    split_ifs at cap <;> omega
  have cap : (A.s j).width + 72*p j ≤ n*p j + spent N A s j (p j) + edgeCredit N j (p j) := by omega
  have sum : (A.s j).width + 52*p j ≤ n*p j + touch N A (j-1) + touch N A j := by
    have l : j-1 ∈ s → On N (j-1) := h.inside _
    have r : j+1 ∈ s → On N (j+1) := h.inside _
    unfold spent edgeCredit at cap
    split_ifs at cap <;> grind
  have size := h.keep j hj
  rw [if_neg fresh] at size
  have := ord.touches hj
  have hd : 41 ≤ n := by
    by_contra! bad
    have := Nat.mul_le_mul_right (p j) (show n ≤ 40 by omega)
    omega
  have eq : (n-41)*p j + 41*p j = n*p j := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hd]
  by_contra! bad
  have := ord.joint (t:=n-41) hj (by omega)
  omega

theorem Reserve.beside (h : Reserve n N p s A) (hj : On N j) (hi : On N i) (fresh : i ∉ s)
    (near : j+1 = i ∨ i+1 = j) : 27*p j ≤ (A.s j).width ∧
      (j ∉ s → 27*p j ≤ (A.s j).width) := by
  by_cases own : j ∈ s
  swap
  · exact ⟨h.fresh_beside hj own fresh near, fun _ => h.fresh_beside hj own fresh near⟩
  have low := h.low j hj
  rw [if_pos own,if_pos own] at low
  have l : j-1 ∈ s → On N (j-1) := h.inside _
  have r : j+1 ∈ s → On N (j+1) := h.inside _
  have hk := h.keep j hj
  simp only [remaining,if_pos own,Nat.zero_max] at hk
  unfold debt edgeCredit at low
  rcases near with eq|eq
  · rw [eq,ite_eq_right fresh] at low
    split_ifs at low hk <;> grind
  · rw [show j-1=i by omega,ite_eq_right fresh] at low
    split_ifs at low hk <;> grind

theorem Reserve.center_keep (h : Reserve n N p s A) (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (hi : On N i) (fresh : i ∉ s)
    (ed : Square.Side T D (p i) A.w B.w (A.s i) (B.s i))
    (pay : 51*p i + 2 ≤ (B.s i).width + debt s i (p i) + edgeCredit N i (p i)) :
    11*p i + remaining N B (insert i s) i (p i) ≤ (B.s i).width := by
  have newWide : 11*p i ≤ (B.s i).width := by
    obtain ⟨L,U,R,a,S,X,G,Y,t,g,e,_,_,_,_,_,w⟩ := ed
    rw [w,e]; exact (t.cost sel g).2.2.1
  have cap := h.high i hi fresh
  have total := (ed.cost sel).1
  have pos := hi.1
  have right := now.touches hi
  have before := old.touches hi
  by_cases standard : allowance N p i ≤ edgeCredit N i (p i)
  swap
  · obtain ⟨sm,al,edge0⟩ := allowance_case N p i standard
    rw [al] at cap
    have next := now.saving hi sm
    have big := newWide
    simp only [remaining,Finset.mem_insert,eq_self_iff_true,true_or,ite_true,Nat.zero_max,show i-1 ≠ i by omega,show i+1 ≠ i by omega,false_or]
    rw [edge0] at pay
    by_cases l : i-1 ∈ s
    · by_cases r : i+1 ∈ s
      · simp [l,r]; exact big
      simp only [l,r,spent,debt,ite_true,ite_false] at cap pay ⊢
      by_cases smallL : p (i-1) ≤ p i
      · have hl := h.inside _ l
        have contact := small_sum (old.bar _ hl) (old.bar _ hi)
          (old.lt _ _ hl hi (by omega))
        rw [touch_left hi hl] at cap
        omega
      omega
    by_cases r : i+1 ∈ s
    · simp only [l,r,spent,debt,ite_true,ite_false] at cap pay ⊢
      by_cases smallR : p (i+1) ≤ p i
      · have hr := h.inside _ r
        have contact := small_sum (old.bar _ hi) (old.bar _ hr)
          (old.lt _ _ hi hr (by omega))
        rw [touch_right hi hr] at cap
        omega
      omega
    simp only [l,r,debt,ite_true,ite_false] at pay ⊢
    omega
  have cap : (A.s i).width + 72*p i ≤ n*p i + spent N A s i (p i) + edgeCredit N i (p i) := by omega
  have both : 11*p i ≤ (B.s i).width := newWide
  simp only [remaining,Finset.mem_insert,eq_self_iff_true,true_or,ite_true,Nat.zero_max,show i-1 ≠ i by omega,show i+1 ≠ i by omega,false_or]
  unfold spent edgeCredit at cap
  by_cases left : i-1 ∈ s
  · by_cases rgt : i+1 ∈ s
    · simpa [left,rgt] using both
    simp only [ite_eq_left left,ite_eq_right rgt] at cap ⊢
    have hl := h.inside _ left
    rw [ite_eq_left hl] at cap
    by_cases hr : On N (i+1)
    swap
    · have : touch N B i = 0 := by simp [touch,hr]
      rw [ite_eq_right hr] at cap
      omega
    rw [ite_eq_left hr] at cap
    have mixed := ed.mixed_left sel (old.bar _ hl) (now.bar _ hr)
      (old.lt _ _ hl hi (by omega)) (now.lt _ _ hi hr (by omega))
      (by rw [← touch_left hi hl];omega)
    rw [← touch_right hi hr] at mixed
    omega
  · by_cases rgt : i+1 ∈ s
    · simp only [ite_eq_right left,ite_eq_left rgt] at cap ⊢
      have hr := h.inside _ rgt
      rw [ite_eq_left hr] at cap
      by_cases hl : On N (i-1)
      swap
      · have : touch N B (i-1) = 0 := by simp [touch,hl]
        rw [ite_eq_right hl] at cap
        omega
      rw [ite_eq_left hl] at cap
      have mixed := ed.mixed_right sel (old.bar _ hr) (now.bar _ hl)
        (old.lt _ _ hi hr (by omega)) (now.lt _ _ hl hi (by omega))
        (by rw [← touch_right hi hr];omega)
      rw [← touch_left hi hl] at mixed
      omega
    simp only [ite_eq_right left,ite_eq_right rgt] at cap ⊢
    by_cases hl : On N (i-1)
    swap
    · have : touch N B (i-1) = 0 := by simp [touch,hl]
      rw [ite_eq_right hl] at cap
      by_cases hr : On N (i+1)
      · rw [ite_eq_left hr] at cap;omega
      · have : touch N B i = 0 := by simp [touch,hr]
        rw [ite_eq_right hr] at cap;omega
    rw [ite_eq_left hl] at cap
    by_cases hr : On N (i+1)
    swap
    · have : touch N B i = 0 := by simp [touch,hr]
      rw [ite_eq_right hr] at cap
      omega
    rw [ite_eq_left hr] at cap
    have := now.joint (t:=42) hi (by omega)
    omega

end Burnside253.Paths.Track
