import SigmaWillowPaper
import SigmaMossListPaper

/-! One small common list of differences and one list of triples of minima for three marked inputs. -/

/-! Every rigid path used by the family theorem has at most seven changes of state modulo five. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}
open SigmaRigidPaths (Matches OnAny charts chart Nonlinear)
open SigmaMoss (shifts inner)
open scoped Classical

lemma cubic_line {z : Frame} (h : Nonlinear z) (c : SigmaTurning.Cubic (chart z)) :
    z.1.natDegree=1 := by
  have t := congrArg natDegree c.1
  rw [chart,natDegree_comp,(SigmaRigidPaths.inverse h.axis_degree).2.2,mul_one,natDegree_X] at t
  exact t

lemma rigid (l : 5≤ N) (v : Matches N k Z B A) : switches B A k≤7 := by
  have p := v.2.1.nonlinear
  rcases v.2.1.types with ⟨a,_⟩|⟨_,a⟩
  · exact (SigmaMoss.quad v a l).trans (by decide)
  apply along l v.1.run v.1.fits _ v.1.path.step
  · intro i hi
    rcases a i hi with b|b
    · exact .inl (cubic_line (p _ hi.le) b)
    exact .inr (cubic_line (p _ hi) b)
  intro i hi
  rcases p _ hi with ⟨e,f⟩|⟨e,f⟩
  · exact .inl ⟨e,by omega⟩
  exact .inr ⟨f,e.le⟩

#print axioms cubic_line
#print axioms rigid
end
end SigmaWillow

/-! Three marked inputs and eight changes of residue give an actual signed hit throughout the quintic box. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}
open SigmaRigidPaths (Matches OnAny charts chart Nonlinear)
open SigmaMoss (shifts inner)
open scoped Classical

theorem signed (m n : ℕ) (h₀ : 1≤ m) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),
      C.card^60≤ N → (∀ Y∈C,SigmaAtlas.Bidegree n Y) →
      ∃ E : Finset (ℤ × ℤ),E.card^48≤ N^47 ∧
      ∀ B A,Run N (m+4) B A → B 1%3=2 → B 2%3=2 →
        (∀ i≤2,OnAny C (B i) (A i)) →
        8≤ shifts B A 2 m →
        ∃ i≤2,((B (i+1):ℤ)-B i,(A (i+1):ℤ)-A i)∈E := by
  filter_upwards [SigmaRigidPaths.family (m+2) 5 n (by omega) (by decide),
    eventually_ge_atTop 5] with N w p
  intro C b z
  obtain ⟨_,J,_,_,t,_,_,f⟩ := w C b z
  obtain ⟨E,r,s⟩ := SigmaAtlas.exceptional J
  refine ⟨E,(Nat.pow_le_pow_left r _).trans t,?_⟩
  intro B A g v l a e
  obtain ⟨i,o,x⟩ := f B A g ⟨v,l⟩ a
  rcases x with x|⟨Z,_,y⟩
  · have t := g.row (i+1) (by omega)
    exact ⟨i,o,s _ _ _ _ x t.primeQ t.primeA (g.step i (by omega))⟩
  have u := inner (B:=B) (A:=A) (k:=m) (L:=m+2) o (by omega)
  have c := u.trans (rigid p y)
  omega

#print axioms signed
end
end SigmaWillow

/-! A transition changes the state precisely when neither of the two simple linear factors vanishes modulo five. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}
open SigmaRigidPaths (Matches OnAny charts chart Nonlinear)
open SigmaMoss (shifts inner)
open scoped Classical

def mobile (q a : ℕ) : Prop := (q+1)%5≠0 ∧ (q+a)%5≠0

lemma move_iff (r : Run N k B A) (y : i< k) :
    SigmaMoss.stateAt B A i%5≠SigmaMoss.stateAt B A (i+1)%5 ↔ mobile (B i) (A i) := by
  have e := r.step i y
  have h : SigmaMoss.stateAt B A (i+1)=SigmaMoss.stateAt B A i+(B i+1)*(B i+A i) := by
    unfold SigmaMoss.stateAt
    apply Nat.add_right_cancel (m:=1)
    rw [e]
    ring
  rw [h,←not_iff_not,not_not,mobile,not_and_or,not_not,not_not]
  rw [Nat.add_mod,Nat.mul_mod]
  generalize SigmaMoss.stateAt B A i=s
  generalize B i+1=v
  generalize B i+A i=w
  have t : ∀ a b c : ℕ,a<5 → b<5 → c<5 →
      (a=(a+b*c%5)%5 ↔ b=0 ∨ c=0) := by
    intro a b c ha hb hc
    interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
  exact t _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

#print axioms move_iff
end
end SigmaWillow

/-! Eight disjoint intervals force a run with constant observed state when there are at most seven changes. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}
open SigmaRigidPaths (Matches OnAny charts chart Nonlinear)
open SigmaMoss (shifts inner)
open scoped Classical

lemma quiet (m : ℕ) (h : shifts B A 2 (8*m)<8) :
    ∃ b<8,∀ j< m,SigmaMoss.stateAt B A (2+(b*m+j))%5=
      SigmaMoss.stateAt B A (2+(b*m+j+1))%5 := by
  by_contra! w
  choose! z f g using w
  let V := (range (8*m)).filter fun j =>
    SigmaMoss.stateAt B A (2+j)%5≠SigmaMoss.stateAt B A (2+(j+1))%5
  have e : V.card<8 := h
  have l (b) (t : b<8) : b*m+z b < (b+1)*m := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_lt_add_left (f b t) _
  apply (not_le.mpr e)
  rw [←card_range 8]
  apply card_le_card_of_injOn (fun b => b*m+z b)
  · intro b hb
    have n := mem_range.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr
      ((l b n).trans_le (Nat.mul_le_mul_right m n)),g b n⟩
  intro b hb c hc hc'
  dsimp only at hc'
  rcases lt_trichotomy b c with r|r|r
  · have p := (l b (mem_range.mp hb)).trans_le (Nat.mul_le_mul_right m r)
    omega
  · exact r
  have p := (l c (mem_range.mp hc)).trans_le (Nat.mul_le_mul_right m r)
  omega

lemma uniform_state {i : ℕ} (e : ∀ j< m,SigmaMoss.stateAt B A (i+j)%5=
    SigmaMoss.stateAt B A (i+(j+1))%5) (l : j≤ m) :
    observed B A (i+j)=observed B A i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have t := (SigmaMoss.cast_diff _ _).mpr (e j l)
    unfold SigmaMoss.stateAt at t
    push_cast at t
    exact t.symm.trans (ih (by omega))

#print axioms quiet
#print axioms uniform_state
end
end SigmaWillow

/-! At a fixed state there are at most two possible residue pairs for stationary edges. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}
open SigmaRigidPaths (Matches OnAny charts chart Nonlinear)
open SigmaMoss (shifts inner)
open scoped Classical

def isPair (v q a : K) :=
  (q= -1 ∧ a=v) ∨ (q^3= -v ∧ a= -q)

lemma pair_unique : ∀ x y : K,x^3=y^3 → x=y := by decide

lemma pair_at (v : K) (e : observed B A i=v) (h : ¬mobile (B i) (A i)) :
    isPair v (B i) (A i) := by
  unfold observed at e
  unfold mobile at h
  push Not at h
  by_cases g : (B i+1)%5=0
  · have l : (B i:K)+1=0 := by
      simpa using (ZMod.natCast_eq_zero_iff (B i+1) 5).mpr (Nat.dvd_of_mod_eq_zero g)
    have z := eq_neg_of_add_eq_zero_left l
    exact .inl ⟨z,by simpa [z] using e⟩
  have l : (B i:K)+(A i:K)=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (B i+A i) 5).mpr (Nat.dvd_of_mod_eq_zero (h g))
  have z := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans l)
  exact .inr ⟨by rw [←e,z];ring,z⟩

def plateau (B A : ℕ → ℕ) (i m : ℕ) :=
  ∃ v : K,v≠0 ∧ (∀ j≤ m,observed B A (i+j)=v) ∧
    ∀ j< m,isPair v (B (i+j)) (A (i+j))

lemma plateau_of_few (p : 5≤ N) (r : Run N (8*m+4) B A)
    (e : shifts B A 2 (8*m)<8) :
    ∃ b<8,plateau B A (2+b*m) m := by
  obtain ⟨b,l,h⟩ := quiet m e
  simp only [←Nat.add_assoc] at h
  have y (j) (hj : j≤ m) : 2+b*m+j<8*m+4 := by
    have a := Nat.mul_le_mul_right m l
    rw [Nat.succ_mul] at a
    omega
  have a := r.row (2+b*m) (by have := y 0 (by omega);omega)
  have n : observed B A (2+b*m)≠0 := by
    have v := prime _ a.primeQ (p.trans_lt a.lowQ)
    have w := prime _ a.primeA (p.trans_lt a.lowA)
    simpa only [observed,Int.cast_natCast] using mul_ne_zero w (pow_ne_zero 2 v)
  have t (j) (hj : j≤ m) : observed B A (2+b*m+j)=observed B A (2+b*m) :=
    uniform_state (by simpa only [←Nat.add_assoc] using h) hj
  refine ⟨b,l,_,n,t,?_⟩
  intro j hj
  apply pair_at _ (t j hj.le)
  intro o
  exact (move_iff r (y j hj.le)).mpr o (h j hj)

#print axioms pair_unique
#print axioms pair_at
#print axioms plateau_of_few
end
end SigmaWillow

/-! Three marked inputs either give an early listed difference or force a long interval on at most two fixed residue pairs. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}
open SigmaRigidPaths (Matches OnAny charts chart Nonlinear)
open SigmaMoss (shifts inner)
open scoped Classical

theorem hit_or_plateau (m n : ℕ) (h₀ : 1≤ m) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),
      C.card^60≤ N → (∀ Y∈C,SigmaAtlas.Bidegree n Y) →
      ∃ E : Finset (ℤ × ℤ),E.card^48≤ N^47 ∧
      ∀ B A,Run N (8*m+4) B A → B 1%3=2 → B 2%3=2 →
        (∀ i≤2,OnAny C (B i) (A i)) →
        (∃ i≤2,((B (i+1):ℤ)-B i,(A (i+1):ℤ)-A i)∈E) ∨
        ∃ b<8,plateau B A (2+b*m) m := by
  filter_upwards [signed (8*m) n (by omega),eventually_ge_atTop 5] with N w p
  intro C b z
  obtain ⟨E,e,h⟩ := w C b z
  refine ⟨E,e,?_⟩
  intro B A r v l a
  rcases lt_or_ge (shifts B A 2 (8*m)) 8 with u|u
  · exact .inr (plateau_of_few p r u)
  exact .inl (h B A r v l a u)

#print axioms hit_or_plateau
end
end SigmaWillow

/-! A listed input pair predicts the three consecutive minima without enlarging the list. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}
open SigmaRigidPaths (Matches OnAny charts chart Nonlinear)
open SigmaMoss (shifts inner)
open scoped Classical

def successor (z : ℕ × ℕ) : ℕ × ℕ :=
  if h : ∃ y : ℕ × ℕ,y.1.Prime ∧ y.2*y.1^2+1=(z.2+1)*(z.1^2+z.1+1)
    then h.choose else (0,0)

lemma predict (r : Run N k B A) (h : i< k) :
    successor (B i,A i)=(B (i+1),A (i+1)) := by
  unfold successor
  have p := r.row (i+1) h
  split
  · rename_i v
    obtain ⟨l,s⟩ := SigmaAtlas.unique_pair p.primeQ p.primeA v.choose_spec.1
      (Nat.add_right_cancel (v.choose_spec.2.trans (r.step _ h).symm))
    exact Prod.ext l s
  · rename_i v
    exact (v ⟨(B (i+1),A (i+1)),p.primeQ,r.step _ h⟩).elim

def threeMin (B A : ℕ → ℕ) (i : ℕ) :=
  (min (B i) (A i),min (B (i+1)) (A (i+1)),min (B (i+2)) (A (i+2)))

def decode (z : ℕ × ℕ) :=
  (min z.1 z.2,min (successor z).1 (successor z).2,
    min (successor (successor z)).1 (successor (successor z)).2)

lemma triple_mem {J : Finset (ℕ × ℕ)} (r : Run N k B A) (l : i+2≤ k) (s : (B i,A i)∈J) :
    threeMin B A i∈J.image decode := by
  refine mem_image.mpr ⟨_,s,?_⟩
  rw [decode,predict r (show i< k by omega),predict r (show i+1< k by omega)]
  rfl

#print axioms predict
#print axioms triple_mem
end
end SigmaWillow

/-! The same alternative for triples of minima, plus a single observation with a small list of exceptional minima. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}
open SigmaRigidPaths (Matches OnAny charts chart Nonlinear)
open SigmaMoss (shifts inner)
open scoped Classical

theorem minima (m n : ℕ) (h₀ : 1≤ m) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),
      C.card^60≤ N → (∀ Y∈C,SigmaAtlas.Bidegree n Y) →
      ∃ V : Finset ℕ,∃ T : Finset (ℕ × ℕ × ℕ),V.card≤ C.card*(2*n) ∧ T.card^48≤ N^47 ∧
      (∀ B A,Run N (8*m+2) B A → OnAny C (B 0) (A 0) →
        min (B 0) (A 0)∈V ∨ threeMin B A 0∈T ∨ switches B A (8*m+2)≤7) ∧
      ∀ B A,Run N (8*m+4) B A → B 1%3=2 → B 2%3=2 →
        (∀ i≤2,OnAny C (B i) (A i)) →
        (∃ i≤2,threeMin B A i∈T) ∨ ∃ b<8,plateau B A (2+b*m) m := by
  filter_upwards [SigmaRigidPaths.family (8*m+2) 5 n (by omega) (by decide),
    eventually_ge_atTop 5] with N w p
  intro C b z
  obtain ⟨V,J,_,v,t,_,s,f⟩ := w C b z
  refine ⟨V,J.image decode,v,(Nat.pow_le_pow_left card_image_le _).trans t,?_,?_⟩
  · intro B A g x
    rcases s B A g x with e|e|⟨Z,_,e⟩
    · exact .inr (.inl (triple_mem g (by omega) e))
    · exact .inl e
    exact .inr (.inr (rigid p e))
  intro B A g y l a
  obtain ⟨i,o,x⟩ := f B A g ⟨y,l⟩ a
  rcases x with x|⟨Z,_,e⟩
  · exact .inl ⟨i,o,triple_mem g (by omega) x⟩
  have u := inner (B:=B) (A:=A) (k:=8*m) (L:=8*m+2) o (by omega)
  exact .inr (plateau_of_few p g (Nat.lt_succ_of_le (u.trans (rigid p e))))

#print axioms minima
end
end SigmaWillow
