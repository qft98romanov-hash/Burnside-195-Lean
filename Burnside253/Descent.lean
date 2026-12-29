/-
Integer cyclic descent for the step from the previous rank to the next.
The word is a literal list, and cuts are cuts in this list. Import Std only.
The energy is a maximum over disjoint intervals, with FLOOR rounding.
The proof of the cut estimate follows the strategy of Burnside367.Packing.
-/
import Std
namespace Burnside253.Descent

variable {α : Type}

def copies (w : List α) (i : Nat) := (List.replicate i w).flatten

theorem copies_zero (w : List α) : copies w 0 = [] := by simp [copies]

theorem copies_step (w : List α) (i : Nat) : copies w (i+1) = w ++ copies w i := by
  simp [copies, List.replicate_succ]

theorem copies_add (w : List α) (i j : Nat) :
    copies w (i+j) = copies w i ++ copies w j := by
  induction i with
  | zero => simp [copies_zero]
  | succ i h => rw [Nat.succ_add, copies_step, copies_step, h, List.append_assoc]

theorem copies_len (w : List α) (i : Nat) : (copies w i).length = i*w.length := by
  induction i with
  | zero => simp [copies_zero]
  | succ i h => rw [copies_step, List.length_append, h, Nat.succ_mul, Nat.add_comm]

def Periodic (p : Nat) (X : List α) : Prop :=
  ∀ j, j+p < X.length → X[j]? = X[j+p]?

/-- The input is a family of readings on the current periodic lines, including
all phases. The last field is the consequence of root selection (IH 5). -/
structure Lines (α : Type) where
  read : Nat → List α → Prop
  pos : ∀ {p X}, read p X → 0 < p
  sub : ∀ {p X Y}, read p Y → X <:+: Y → read p X
  per : ∀ {p X}, read p X → Periodic p X
  overlap : ∀ {p d X}, read p X → read d X →
    11 * min p d ≤ X.length → p = d

variable {S : Lines α} {X Y Z : List α} {i j k p q : Nat}

/-- Every current reading in X has length at most t times its period. -/
def Thin (S : Lines α) (t : Nat) (X : List α) : Prop :=
  ∀ {d U}, S.read d U → U <:+: X → U.length ≤ t*d

theorem Thin.sub (h : Thin S i X) (sub : Y <:+: X) : Thin S i Y :=
  fun r a => h r (a.trans sub)

theorem Thin.join (a : Thin S i X) (b : Thin S j Y) : Thin S (i+j) (X++Y) := by
  intro d U r e
  rw [Nat.add_mul]
  rcases List.infix_append_iff.mp e with h|h|⟨A,B,rfl,l,z⟩
  · have := a r h; omega
  · have := b r h; omega
  · rw [List.length_append]
    exact Nat.add_le_add (a (S.sub r List.infix_append_left) l.isInfix)
      (b (S.sub r List.infix_append_right) z.isInfix)

/-- A positive block earns k exactly up to floor(length/p)-20, because
(k+20)*p ≤ length. No arithmetic over the reals or common denominator. -/
inductive Pack (S : Lines α) : List α → Nat → Prop
  | empty (X : List α) : Pack S X 0
  | piece {X : List α} {p k : Nat} (r : S.read p X) (h : (k+20)*p ≤ X.length) : Pack S X k
  | join {X Y : List α} {i j : Nat} : Pack S X i → Pack S Y j → Pack S (X++Y) (i+j)

theorem Pack.bound (e : Pack S X k) : k ≤ X.length := by
  induction e with
  | empty => omega
  | @piece _ p k r h => have := Nat.le_mul_of_pos_right (k+20) (S.pos r); omega
  | join _ _ l r => rw [List.length_append]; omega

private theorem largest (P : Nat → Prop) (h₀ : P 0) (n : Nat) :
    ∃ k, P k ∧ ∀ j, P j → j ≤ n → j ≤ k := by
  induction n with
  | zero => exact ⟨0, h₀, fun _ _ h => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,fun _ _ t => t⟩
    obtain ⟨k, hk, hm⟩ := ih
    refine ⟨k, hk, fun j hj h' => hm j hj ?_⟩
    have : j ≠ n+1 := by intro e; exact h (e ▸ hj)
    omega

noncomputable def energy (S : Lines α) (X : List α) : Nat :=
  Classical.choose (largest (Pack S X) (.empty _) X.length)

theorem optimum (S : Lines α) (X : List α) : Pack S X (energy S X) :=
  (Classical.choose_spec (largest (Pack S X) (.empty _) X.length)).1

theorem Pack.le (e : Pack S X k) : k ≤ energy S X :=
  (Classical.choose_spec (largest (Pack S X) (.empty _) X.length)).2 k e e.bound

theorem add (S : Lines α) (X Y : List α) :
    energy S X + energy S Y ≤ energy S (X++Y) :=
  (Pack.join (optimum S X) (optimum S Y)).le

theorem mono (S : Lines α) (e : X <:+: Y) : energy S X ≤ energy S Y := by
  obtain ⟨L,R,rfl⟩ := e
  have := add S L X
  have := add S (L++X) R
  omega

theorem read_le (r : S.read p X) : X.length < (energy S X + 21)*p := by
  apply Nat.lt_of_not_ge
  intro h
  have e : Pack S X (energy S X+1) := .piece r h
  exact Nat.not_succ_le_self _ e.le

theorem Thin.zero (h : Thin S i X) (hi : i ≤ 20) : energy S X = 0 := by
  suffices aux : ∀ {W : List α} {k}, Pack S W k → Thin S i W → k = 0 from
    aux (optimum S X) h
  intro W k e
  induction e with
  | empty => exact fun _ => rfl
  | @piece W p k r l =>
    intro t
    have b := t r List.infix_rfl
    by_cases hk : k = 0
    · exact hk
    have := Nat.mul_lt_mul_of_pos_right (show i < k+20 by omega) (S.pos r)
    omega
  | join _ _ u v =>
    intro t
    rw [u (t.sub List.infix_append_left), v (t.sub List.infix_append_right)]

def Cut (S : Lines α) (c : Nat) (X Y : List α) : Prop :=
  c = 21 ∨ Thin S c X ∨ Thin S c Y

theorem Cut.sub {c} (h : Cut S c X Y) {A B} (l : A <:+: X) (r : B <:+: Y) :
    Cut S c A B := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl (h.sub l))
  · exact .inr (.inr (h.sub r))

private theorem cut_pack (e : Pack S Z k) {c} :
    ∀ X Y, Z = X ++ Y → Cut S c X Y → k ≤ energy S X + energy S Y + c := by
  induction e with
  | empty => intros; omega
  | @piece W p k r hl =>
    rintro X Y rfl h
    have a := S.sub r (List.infix_append_left (l₁ := X))
    have b := S.sub r (List.infix_append_right (l₂ := Y))
    have l := read_le a
    have t := read_le b
    rw [List.length_append] at hl
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_right p (show energy S X + energy S Y + c + 21 ≤ k+20 by omega)
    simp only [Nat.add_mul] at this l t hl
    rcases h with h|h|h
    · subst c; omega
    · have := h a List.infix_rfl; omega
    · have := h b List.infix_rfl; omega
  | @join A B u v ea eb ha hb =>
    intro X Y e h
    rcases List.append_eq_append_iff.mp e with ⟨T,rfl,t⟩|⟨T,t,rfl⟩
    · have := hb T Y t (h.sub List.infix_append_right List.infix_rfl)
      have := add S A T
      have := ea.le
      omega
    · have := ha X T t (h.sub List.infix_rfl List.infix_append_left)
      have := add S T B
      have := eb.le
      omega

theorem cut {c} (h : Cut S c X Y) : energy S (X++Y) ≤ energy S X + energy S Y + c :=
  cut_pack (optimum S (X++Y)) X Y rfl h

theorem Thin.left (h : Thin S i X) (hi : i ≤ 20) (Y) :
    energy S (X++Y) ≤ energy S Y+i := by
  have := cut (Y := Y) (S := S) (X := X) (c := i) (.inr (.inl h))
  rw [h.zero hi] at this
  omega

theorem Thin.right (h : Thin S i Y) (hi : i ≤ 20) (X) :
    energy S (X++Y) ≤ energy S X+i := by
  have := cut (Y := Y) (S := S) (X := X) (c := i) (.inr (.inr h))
  rw [h.zero hi] at this
  omega

/- A segment of length at least one period fixes both extensions. -/
theorem Periodic.reverse (h : Periodic p X) : Periodic p X.reverse := by
  intro j hj
  rw [List.length_reverse] at hj
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse hj]
  have e := h (X.length-1-(j+p)) (by omega)
  rw [show X.length-1-(j+p)+p = X.length-1-j by omega] at e
  exact e.symm

theorem Periodic.pref (h : Periodic p X) (t : Y <+: X) : Periodic p Y := by
  obtain ⟨Z,rfl⟩ := t
  intro j hj
  have e := h j (by rw [List.length_append]; omega)
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left hj] at e
  exact e

private theorem extension {V A B : List α} (hp : 0 < p) (hv : p ≤ V.length)
    (a : Periodic p (V++A)) (b : Periodic p (V++B)) (l : A.length ≤ B.length) :
    A <+: B := by
  have eq : ∀ j, j < (V++A).length → (V++A)[j]? = (V++B)[j]? := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      by_cases e : j < V.length
      · rw [List.getElem?_append_left e, List.getElem?_append_left e]
      have hj' : j < (V++B).length := by simp only [List.length_append] at *; omega
      have ha := a (j-p) (by omega)
      have hb := b (j-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ j)] at ha hb
      exact ha.symm.trans ((ih (j-p) (by omega) (by omega)).trans hb)
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp [l])
  intro j hj ht
  have e := eq (V.length+j) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at e
  rw [List.getElem_take]
  exact Option.some.inj e

/-- The common p letters after the left edge determine its suffix.
The last hypothesis follows by old IH 9 from the equivalence of the two edges. -/
private theorem left_edge {D V F L U R A : List α} (hp : 0 < p)
    (hw : L ++ U ++ R = D ++ V ++ F) (hv : p ≤ V.length)
    (hU : Periodic p U) (hA : Periodic p (A++V))
    (long : 21*p ≤ U.length)
    (thin : ∀ {T}, T <:+: U → T <:+: D → T.length ≤ 10*p)
    (limit : A <:+ D → D.length ≤ A.length) :
    D.length ≤ L.length + A.length := by
  apply Nat.le_of_not_gt
  intro bad
  rw [List.append_assoc, List.append_assoc] at hw
  rcases List.append_eq_append_iff.mp hw with ⟨E,d,e⟩ | ⟨E,d,_⟩
  · have len := congrArg List.length d
    rw [List.length_append] at len
    have de : E <:+ D := ⟨L,d.symm⟩
    rcases List.append_eq_append_iff.mp e with ⟨T,t,_⟩ | ⟨T,t,t'⟩
    · have h := thin List.infix_rfl ((show U <:+: E from ⟨[],T,t.symm⟩).trans de.isInfix)
      omega
    have he := thin (show E <:+: U from ⟨[],T,t.symm⟩) de.isInfix
    have lt := congrArg List.length t
    rw [List.length_append] at lt
    have same : V.take p = T.take p := by
      have e' := congrArg (List.take p) t'
      rw [List.take_append_of_le_length hv, List.take_append_of_le_length (by omega)] at e'
      exact e'
    have pe : Periodic p (E ++ V.take p) := by
      rw [same]
      exact hU.pref ⟨T.drop p,by rw [List.append_assoc, List.take_append_drop, ← t]⟩
    have pa : Periodic p (A ++ V.take p) :=
      hA.pref ⟨V.drop p,by rw [List.append_assoc, List.take_append_drop]⟩
    have pr := pa.reverse
    have qr := pe.reverse
    rw [List.reverse_append] at pr qr
    have suf : A <:+ E := List.reverse_prefix.mp
      (extension hp (by rw [List.length_reverse,List.length_take];omega) pr qr
        (by simp only [List.length_reverse];omega))
    have := limit (suf.trans de)
    omega
  · have len := congrArg List.length d
    rw [List.length_append] at len
    omega

/-- Any interval across three pieces splits into at most three subintervals.
Meeting both outside pieces forces inclusion of the entire middle. -/
private theorem splitThree {U A V B : List α} (h : U <:+: A++V++B) :
    ∃ l m r, U = l++m++r ∧ l <:+: A ∧ m <:+: V ∧ r <:+: B ∧
      (l=[] ∨ r=[] ∨ m=V) := by
  rw [List.append_assoc] at h
  rcases List.infix_append_iff.mp h with x|x|⟨l,t,rfl,hl,⟨s,ht⟩⟩
  · exact ⟨U,[],[],by simp,x,List.nil_infix,List.nil_infix,.inr (.inl rfl)⟩
  · rcases List.infix_append_iff.mp x with y|y|⟨m,r,rfl,z,w⟩
    · exact ⟨[],U,[],by simp,List.nil_infix,y,List.nil_infix,.inl rfl⟩
    · exact ⟨[],[],U,rfl,List.nil_infix,List.nil_infix,y,.inl rfl⟩
    · exact ⟨[],m,r,rfl,List.nil_infix,z.isInfix,w.isInfix,.inl rfl⟩
  · rcases List.append_eq_append_iff.mp ht with ⟨s',e,_⟩|⟨r,e,e'⟩
    · exact ⟨l,t,[],by simp,hl.isInfix,⟨[],s',e.symm⟩,List.nil_infix,.inr (.inl rfl)⟩
    · exact ⟨l,V,r,by rw [e,List.append_assoc],hl.isInfix,List.infix_rfl,
        ⟨[],s,e'.symm⟩,.inr (.inr rfl)⟩

private theorem same_period {U A V B : List α} {d} (hv : S.read p V)
    (ht : 11*p ≤ V.length) (l : Thin S 10 A) (r : Thin S 10 B)
    (sub : U <:+: A++V++B) (hu : S.read d U) (long : 21*d ≤ U.length) :
    d = p := by
  obtain ⟨L,M,R,rfl,a,b,c,h⟩ := splitThree sub
  have hd := S.sub hu (List.infix_append L M R)
  have hL := l (S.sub hu (List.infix_append_of_infix_left List.infix_append_left)) a
  have hR := r (S.sub hu List.infix_append_right) c
  apply S.overlap hd (S.sub hv b)
  rw [List.length_append,List.length_append] at long
  rcases h with h|h|h <;> subst_vars <;> (try simp only [List.length_nil] at long) <;> omega

def Window (S : Lines α) (W : List α) (p a b : Nat) : Prop :=
  ∀ {d L X R}, L++X++R = W → S.read d X → 21*d ≤ X.length →
    d = p ∧ a ≤ L.length ∧ b ≤ R.length

/-- Bounding the total contribution in a common window. -/
theorem Pack.in_window {W : List α} {a b} (e : Pack S X k) (win : Window S W p a b) :
    ∀ L R : List α, L++X++R = W →
    k = 0 ∨ (k+20)*p + max a L.length + max b R.length ≤ W.length := by
  induction e with
  | empty => exact fun _ _ _ => .inl rfl
  | @piece U d k r h =>
    intro L R eq
    by_cases hz : k=0
    · exact .inl hz
    have hl := Nat.mul_le_mul_right d (show 21 ≤ k+20 by omega)
    obtain ⟨rfl,ha,hb⟩ := win eq r (by omega)
    have m := congrArg List.length eq
    simp only [List.length_append] at m
    right; omega
  | @join U V i j _ _ ih jh =>
    intro L R eq
    have l := ih L (V++R) (by simpa only [List.append_assoc] using eq)
    have r := jh (L++U) R (by simpa only [List.append_assoc] using eq)
    have m := congrArg List.length eq
    simp only [List.length_append] at l r m
    rcases l with l|l <;> rcases r with r|r
    · omega
    · subst i; rw [Nat.zero_add]; right; omega
    · subst j; rw [Nat.add_zero]; right; omega
    · simp only [Nat.add_mul] at l r ⊢
      right; omega

/-- The alternatives of the subword lemma. The two one-way implications in
the first branch are the cancellation test from old IH 9. The other branch
admits any partition into two pieces each thin with parameter 20. -/
def Trim (S : Lines α) (X Y : List α) : Prop :=
  (∃ A V B D F, X=A++V++B ∧ Y=D++V++F ∧
   Thin S 10 A ∧ Thin S 10 B ∧ Thin S 10 D ∧ Thin S 10 F ∧
   (A <:+ D → D.length ≤ A.length) ∧ (B <+: F → F.length ≤ B.length)) ∨
  (Thin S 20 X ∧ ∃ L R, Y=L++R ∧ Thin S 20 L ∧ Thin S 20 R)

theorem Trim.bound (t : Trim S X Y) : energy S Y ≤ energy S X + 20 := by
  rcases t with ⟨A,V,B,D,F,rfl,rfl,_,_,d,f,_,_⟩|⟨_,L,R,rfl,l,r⟩
  · have := mono S (List.infix_append A V B)
    have := d.left (by decide) V
    have := f.right (by decide) (D++V)
    omega
  · have := l.left (by decide) R
    have := r.zero (by decide)
    omega

/-- No increase for an arbitrary segment of a periodic line. -/
theorem Trim.line_exact (t : Trim S X Y) (r : S.read p X) (lo : 31*p ≤ X.length) :
    (energy S Y + 20)*p ≤ X.length := by
  have hp := S.pos r
  rcases t with ⟨A,V,B,D,F,rfl,rfl,a,b,d,f,la,lb⟩|⟨x,_⟩
  · have rv := S.sub r (List.infix_append A V B)
    have ra := S.sub r List.infix_append_left
    have rb : S.read p (V++B) := S.sub r (by rw [List.append_assoc]; exact List.infix_append_right)
    rw [List.length_append, List.length_append] at lo ⊢
    have ha := a (S.sub ra List.infix_append_left) List.infix_rfl
    have hb := b (S.sub r List.infix_append_right) List.infix_rfl
    have hv : 11*p ≤ V.length := by omega
    let m := D.length-A.length
    let n := F.length-B.length
    have win : Window S (D++V++F) p m n := by
      intro u L U R e read long
      have eq := same_period rv hv d f ⟨L,R,e⟩ read long
      subst u
      refine ⟨rfl, ?_, ?_⟩
      · exact Nat.sub_le_iff_le_add.mpr
          (left_edge hp e (by omega) (S.per read) (S.per ra) long
            (fun hu ht => d (S.sub read hu) ht) la)
      · have er := congrArg List.reverse e
        simp only [List.reverse_append, ← List.append_assoc] at er
        have br := (S.per rb).reverse
        rw [List.reverse_append] at br
        have z := left_edge hp er (by rw [List.length_reverse]; omega)
          (S.per read).reverse br (by rw [List.length_reverse]; omega)
          (fun {T} hu ht => by
            have u' : T.reverse <:+: U := by simpa using hu.reverse
            have t' : T.reverse <:+: F := by simpa using ht.reverse
            simpa using f (S.sub read u') t')
          (fun h => by simpa using lb (List.reverse_suffix.mp h))
        simp only [List.length_reverse] at z
        unfold n
        omega
    have res := (optimum S (D++V++F)).in_window win [] [] (by simp)
    simp only [List.length_append,List.length_nil,m,n] at res
    rcases res with z|z
    · rw [z, Nat.zero_add]; omega
    · omega
  · have := x r List.infix_rfl
    omega

theorem Trim.line (t : Trim S X Y) (r : S.read p X) (lo : 31*p ≤ X.length)
    (hi : X.length ≤ q*p) : energy S Y + 20 ≤ q :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (t.line_exact r lo) hi) (S.pos r)

end Burnside253.Descent
