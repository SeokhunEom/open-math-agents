import Mathlib

/-! On a coordinate hyperplane where the product is minus one, both factors
are constant. Two such constants agree whenever the coordinates differ. -/

namespace SigmaRhodonite
noncomputable section

open MvPolynomial
variable {I K : Type} [DecidableEq I] [Field K]
variable {i j : I} {a b : K} {Y R : MvPolynomial I K}

def cut (i : I) (a : K) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval (fun j => if j = i then C a else X j)

@[simp] lemma cut_C (i : I) (a b : K) : cut i a (C b) = C b :=
  aeval_C _ _

@[simp] lemma cut_self (i : I) (a : K) : cut i a (X i) = C a := by
  simp [cut]

lemma cut_other (a : K) (h : j ≠ i) : cut i a (X j) = X j := by
  simp [cut,h]

lemma commute (h : i ≠ j) (a b : K) (P : MvPolynomial I K) :
    cut i a (cut j b P) = cut j b (cut i a P) := by
  have e : (cut i a).comp (cut j b) = (cut j b).comp (cut i a) := by
    ext k
    rcases eq_or_ne k i with rfl|v
    · simp [cut_other _ h]
    rcases eq_or_ne k j with rfl|w
    · simp [cut_other _ h.symm]
    simp [cut_other _ v,cut_other _ w]
  exact AlgHom.congr_fun e P

lemma linear_dvd (i : I) (a : K) (P : MvPolynomial I K) :
    X i - C a ∣ P - cut i a P := by
  induction P using MvPolynomial.induction_on with
  | C x => simp
  | add P Q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P j hp =>
    have u : X i - C a ∣ X j - cut i a (X j) := by
      rcases eq_or_ne j i with rfl|h
      · rw [cut_self]
      rw [cut_other _ h,sub_self]
      exact dvd_zero _
    rw [map_mul,show P * X j - cut i a P * cut i a (X j) =
      (P - cut i a P)*X j + cut i a P*(X j - cut i a (X j)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right u _)

lemma constant (r : R ∣ Y) (h : cut i a Y + 1 = 0) :
    ∃ b : K, b ≠ 0 ∧ cut i a R = C b := by
  have w := map_dvd (cut i a) r
  rw [show cut i a Y = -1 from eq_neg_of_add_eq_zero_left h] at w
  have z : IsUnit (cut i a R) := isUnit_of_dvd_one (by simpa using w)
  obtain ⟨b,u,e⟩ := isUnit_iff_eq_C_of_isReduced.mp z
  exact ⟨b,u.ne_zero,e⟩

lemma agree {c d : K} (h : i ≠ j) (p : cut i a R = C c) (q : cut j b R = C d) :
    c = d := by
  have e := commute h a b R
  rw [p,q,cut_C,cut_C] at e
  exact C_injective _ _ e.symm

#print axioms cut
#print axioms cut_C
#print axioms cut_self
#print axioms cut_other
#print axioms commute
#print axioms linear_dvd
#print axioms constant
#print axioms agree

end
end SigmaRhodonite

/-! Vanishing on all roots of the one-variable factors gives divisibility by their product. -/

namespace SigmaRhodonite
noncomputable section

open MvPolynomial
variable {I K : Type} [DecidableEq I] [Field K]
variable {i j : I} {a b : K} {Y R : MvPolynomial I K}

lemma linear_product (i : I) (s : Multiset K) (p : s.Nodup)
    (h : ∀ t ∈ s, cut i t R = 0) :
    (s.map (fun t => X i - C t)).prod ∣ R := by
  induction s using Multiset.induction_on generalizing R with
  | empty => simp
  | cons a s ih =>
    obtain ⟨u,v⟩ := Multiset.nodup_cons.mp p
    have w := linear_dvd i a R
    rw [h a (Multiset.mem_cons_self ..),sub_zero] at w
    obtain ⟨Q,e⟩ := w
    rw [Multiset.map_cons,Multiset.prod_cons,e]
    refine mul_dvd_mul dvd_rfl (ih v ?_)
    intro b k
    have d : b ≠ a := by rintro rfl; exact u k
    have z := h b (Multiset.mem_cons_of_mem k)
    rw [e,map_mul,map_sub,cut_self,cut_C] at z
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (fun t => d (C_injective _ _ t)))

variable [CharZero K] [IsAlgClosed K]

lemma roots_product (i : I) (b : K) {n : ℕ} (v : b ≠ 0) (p : 0 < n)
    (h : ∀ t : K, t^n = b → cut i t R = 0) :
    X i ^ n - C b ∣ R := by
  let f : Polynomial K := Polynomial.X^n - Polynomial.C b
  have s : f.Separable := Polynomial.separable_X_pow_sub_C b (by exact_mod_cast p.ne') v
  have m : f.Monic := Polynomial.monic_X_pow_sub_C b p.ne'
  have e := congrArg (Polynomial.aeval (X i : MvPolynomial I K))
    ((IsAlgClosed.splits f).eq_prod_roots_of_monic m)
  rw [map_multiset_prod, Multiset.map_map] at e
  have w : X i ^ n - C b = (f.roots.map (fun t => X i - C t)).prod := by
    simpa only [f, map_sub, map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
      Function.comp_def, algebraMap_eq] using e
  rw [w]
  exact linear_product i _ (Polynomial.nodup_roots s) fun t k =>
    h t ((Polynomial.mem_nthRoots p).mp k)

lemma coord (i : I) (b : K) {n : ℕ} (v : b ≠ 0) (p : 0 < n)
    (h : ∀ t : K, b*t^n = 1 → cut i t R = 0) :
    C b * X i ^ n - 1 ∣ R := by
  have q := roots_product i b⁻¹ (inv_ne_zero v) p (fun t w => h t (by rw [w,mul_inv_cancel₀ v]))
  obtain ⟨Q,e⟩ := q
  refine ⟨C (b⁻¹) * Q,?_⟩
  rw [e,← mul_assoc,sub_mul _ 1 _,one_mul,mul_right_comm (C b),← map_mul,mul_inv_cancel₀ v,map_one,one_mul]

theorem coordinates (c : I → K) (n : I → ℕ) (u : ∀ j, c j ≠ 0)
    (p : ∀ j, 0 < n j) (s : Finset I) (h : ∀ j ∈ s, ∀ t : K, c j*t^(n j) = 1 → cut j t R = 0) :
    ∏ j ∈ s, (C (c j)*X j^(n j)-1) ∣ R := by
  induction s using Finset.induction_on generalizing R with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨Q,e⟩ := coord i _ (u i) (p i) (h i (Finset.mem_insert_self ..))
    rw [Finset.prod_insert hi,e]
    refine mul_dvd_mul dvd_rfl (ih ?_)
    intro j m t r
    have ij : i ≠ j := fun v => hi (v.symm ▸ m)
    have z := h j (Finset.mem_insert_of_mem m) t r
    rw [e,map_mul,map_sub,map_mul,map_pow,cut_C,cut_other _ ij,map_one] at z
    refine (mul_eq_zero.mp z).resolve_left ?_
    intro y
    have w := congrArg (eval (fun _ : I => (0:K))) y
    simp [zero_pow (p i).ne'] at w

#print axioms linear_product
#print axioms roots_product
#print axioms coord
#print axioms coordinates

end
end SigmaRhodonite

/-! Over an algebraically closed field, different branches of the same factor
meet a branch of any other factor, so their constants must agree. -/

namespace SigmaRhodonite
noncomputable section

open MvPolynomial
variable {I K : Type} [DecidableEq I] [Field K]
variable {i j : I} {a b : K} {Y R : MvPolynomial I K}

variable [Fintype I]

def block (c : I → K) (n : I → ℕ) : MvPolynomial I K :=
  ∏ i, (C (c i)*X i^(n i)-1)

variable {c : I → K} {n : I → ℕ}

lemma vanish (g : block c n ∣ Y+1) (h : c i*a^(n i) = 1) :
    cut i a Y + 1 = 0 := by
  have m : C (c i)*X i^(n i)-1 ∣ Y+1 :=
    (Finset.dvd_prod_of_mem (fun j => C (c j)*X j^(n j)-1) (Finset.mem_univ i)).trans g
  have w := map_dvd (cut i a) m
  rw [map_sub,map_mul,map_pow,cut_self,cut_C,map_one,← map_pow,← map_mul,h,map_one,
    sub_self,map_add,map_one,zero_dvd_iff] at w
  exact w

variable [IsAlgClosed K]

omit [DecidableEq I] [Fintype I] in
lemma branch (u : ∀ i, c i ≠ 0) (p : ∀ i, 0 < n i) (i : I) :
    ∃ t : K, c i*t^(n i) = 1 := by
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq (c i)⁻¹ (p i)
  exact ⟨t,by rw [e,mul_inv_cancel₀ (u i)]⟩

variable [Nontrivial I]

theorem common (u : ∀ i, c i ≠ 0) (p : ∀ i, 0 < n i)
    (g : block c n ∣ Y+1) (r : R ∣ Y) :
    ∃ d : K, d ≠ 0 ∧ ∀ i, ∀ t : K, c i*t^(n i) = 1 → cut i t R = C d := by
  let i := Classical.arbitrary I
  obtain ⟨a,t⟩ := branch u p i
  obtain ⟨d,k,f⟩ := constant r (vanish g t)
  refine ⟨d,k,?_⟩
  intro j b y
  obtain ⟨v,_,w⟩ := constant r (vanish g y)
  rw [w]
  apply congrArg C
  rcases eq_or_ne j i with rfl|e
  · obtain ⟨l,m⟩ := exists_ne i
    obtain ⟨b',e⟩ := branch u p l
    obtain ⟨_,_,z⟩ := constant r (vanish g e)
    exact (agree m.symm w z).trans (agree m z f)
  exact agree e w f

theorem closed [CharZero K] (u : ∀ i, c i ≠ 0) (p : ∀ i, 0 < n i)
    (g : block c n ∣ Y+1) (r : R ∣ Y) :
    ∃ d : K, d ≠ 0 ∧ block c n ∣ R - C d := by
  obtain ⟨d,k,f⟩ := common u p g r
  refine ⟨d,k,coordinates c n u p Finset.univ ?_⟩
  intro j _ b t
  rw [map_sub,cut_C,f j b t,sub_self]

#print axioms block
#print axioms vanish
#print axioms branch
#print axioms common
#print axioms closed

end
end SigmaRhodonite

/-! A scalar congruence over a field extension descends by applying a linear
retraction to every coefficient of the quotient. -/

namespace SigmaRhodonite
noncomputable section

open MvPolynomial
variable {I K : Type} [DecidableEq I] [Field K]
variable {i j : I} {a b : K} {Y R : MvPolynomial I K}

variable {L : Type} [Field L] [Algebra K L]

theorem descend {d : L} (g : map (algebraMap K L) Y ∣ map (algebraMap K L) R - C d) :
    ∃ a : K, Y ∣ R - C a := by
  obtain ⟨Q,t⟩ := g
  obtain ⟨φ,h⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have j (a : K) : φ (algebraMap K L a) = a := LinearMap.congr_fun h a
  have z (a : K) (b : L) : φ (algebraMap K L a * b) = a * φ b := by
    rw [← Algebra.smul_def, map_smul,smul_eq_mul]
  let P : MvPolynomial I K := AddMonoidAlgebra.map φ.toAddMonoidHom Q
  have k (x) : P.coeff x = φ (Q.coeff x) := rfl
  refine ⟨φ d,P,?_⟩
  apply MvPolynomial.ext
  intro x
  have e := congrArg (fun f : MvPolynomial I L => φ (f.coeff x)) t
  have u : φ (if 0 = x then d else 0) = if 0 = x then φ d else 0 := by
    split <;> simp
  simpa only [coeff_sub,coeff_C,coeff_map,coeff_mul,k,map_sub,map_sum,z,j,u] using e

variable [Fintype I]

omit [DecidableEq I] in
lemma map_block (c : I → K) (n : I → ℕ) :
    map (algebraMap K L) (block c n) = block (fun i => algebraMap K L (c i)) n := by
  simp only [block,map_prod,map_sub,map_mul,map_C,map_pow,map_X,map_one]

#print axioms descend
#print axioms map_block

end
end SigmaRhodonite

/-! A common specialization for every divisor of a polynomial congruent to minus one
along at least two coordinate directions. -/

namespace SigmaRhodonite
noncomputable section

open MvPolynomial
variable {I K : Type} [DecidableEq I] [Field K]
variable {i j : I} {a b : K} {Y R : MvPolynomial I K}

variable [Fintype I] [Nontrivial I] [CharZero K] {c : I → K} {n : I → ℕ}

theorem specialize (u : ∀ i, c i ≠ 0) (p : ∀ i, 0 < n i)
    (g : block c n ∣ Y+1) (r : R ∣ Y) :
    ∃ a : K, a ≠ 0 ∧ block c n ∣ R - C a := by
  let L := AlgebraicClosure K
  let f := algebraMap K L
  have t := map_dvd (map f) g
  rw [map_add,map_one] at t
  have v : ∀ i, f (c i) ≠ 0 := fun i => (map_ne_zero_iff f f.injective).mpr (u i)
  have z := map_dvd (map f) r
  have q := t
  rw [map_block] at t
  obtain ⟨d,_,w⟩ := closed v p t z
  rw [← map_block] at w
  obtain ⟨a,s⟩ := descend w
  refine ⟨a,?_,s⟩
  intro k
  rw [k,map_zero,sub_zero] at s
  have j := dvd_sub q (map_dvd (map f) (s.trans r))
  rw [add_sub_cancel_left,map_block] at j
  let i := Classical.arbitrary I
  obtain ⟨b,h⟩ := branch v p i
  have e := vanish (Y:=0) (by rw [zero_add]; exact j) h
  rw [map_zero,zero_add] at e
  exact one_ne_zero e

variable [NormalizationMonoid (MvPolynomial I K)]

omit [DecidableEq I] [Fintype I] [Nontrivial I] [CharZero K] in
theorem radical_nonconstant (h : ∀ a : K, Y ≠ C a) (b : K) :
    UniqueFactorizationMonoid.radical Y ≠ C b := by
  intro e
  have v : b ≠ 0 := by
    intro t
    rw [t,map_zero] at e
    exact UniqueFactorizationMonoid.radical_ne_zero e
  have o : IsUnit (UniqueFactorizationMonoid.radical Y) := by
    rw [e]
    exact (isUnit_iff_ne_zero.mpr v).map C
  have q := UniqueFactorizationMonoid.radical_of_isUnit o
  rw [UniqueFactorizationMonoid.radical_radical,
    UniqueFactorizationMonoid.radical_eq_one_iff] at q
  rcases q with t|t
  · exact h 0 (by rw [map_zero,t])
  obtain ⟨a,_,t⟩ := isUnit_iff_eq_C_of_isReduced.mp t
  exact h a t

theorem radical (u : ∀ i, c i ≠ 0) (p : ∀ i, 0 < n i)
    (g : block c n ∣ Y+1) (h : ∀ a : K, Y ≠ C a) :
    ∃ a : K, a ≠ 0 ∧ block c n ∣ UniqueFactorizationMonoid.radical Y - C a ∧
      UniqueFactorizationMonoid.radical Y ≠ C a := by
  obtain ⟨a,v,t⟩ := specialize u p g UniqueFactorizationMonoid.radical_dvd_self
  exact ⟨a,v,t,radical_nonconstant h a⟩

#print axioms specialize
#print axioms radical_nonconstant
#print axioms radical

end
end SigmaRhodonite

/-! A polynomial ideal without nonzero constants has a common nonconstant prime
factor. Cancel the leading terms with a polynomial of least positive degree. -/

namespace SigmaChrysocolla
noncomputable section

open Polynomial
variable {R : Type} [CommRing R] [IsDomain R]
variable {J : Ideal R[X]} {m q f : R[X]}

lemma divides (v : m ∈ J) (w : m ≠ 0) (k : ∀ x ∈ J, x ≠ 0 → m.natDegree ≤ x.natDegree)
    (p : Prime q) (d : 0 < q.natDegree) (h : q ∣ m) : ∀ x ∈ J, q ∣ x := by
  classical
  intro f hf
  by_contra g
  have e : ∃ n, ∃ x ∈ J, ¬ q ∣ x ∧ x.natDegree = n := ⟨_,f,hf,g,rfl⟩
  obtain ⟨x,i,a,b⟩ := Nat.find_spec e
  have j := k x i (by rintro rfl; exact a (dvd_zero _))
  have z := natDegree_cancelLeads_lt_of_natDegree_le_natDegree j
    (d.trans_le ((natDegree_le_of_dvd h w).trans j))
  have r : m.cancelLeads x ∈ J := J.sub_mem (J.mul_mem_left _ i) (J.mul_mem_left _ v)
  have l : q ∣ m.cancelLeads x := by
    by_contra t
    exact z.not_ge (b.trans_le (Nat.find_min' e ⟨_,r,t,rfl⟩))
  rw [cancelLeads,Nat.sub_eq_zero_of_le j,pow_zero,mul_one] at l
  have u : q ∣ C m.leadingCoeff * x :=
    (dvd_sub_left (dvd_mul_of_dvd_right h _)).mp l
  have y := natDegree_le_of_dvd ((p.dvd_or_dvd u).resolve_right a)
    (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr w))
  rw [natDegree_C] at y
  exact d.not_ge y

variable [UniqueFactorizationMonoid R[X]]

lemma nonconstant_prime (r : 0 < f.natDegree) : ∃ z : R[X], Prime z ∧ 0 < z.natDegree ∧ z ∣ f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at r
  | h₂ x h => rw [natDegree_eq_zero_of_isUnit h] at r; omega
  | h₃ x p v h ih =>
    rcases Nat.eq_zero_or_pos p.natDegree with t|t
    · rw [natDegree_mul h.ne_zero v,t,zero_add] at r
      obtain ⟨q,z,k,j⟩ := ih r
      exact ⟨q,z,k,dvd_mul_of_dvd_right j _⟩
    exact ⟨p,h,t,dvd_mul_right ..⟩

lemma alternative (k : f ∈ J) (v : f ≠ 0) :
    (∃ c : R, c ≠ 0 ∧ C c ∈ J) ∨
    (∃ z : R[X], Prime z ∧ 0 < z.natDegree ∧ ∀ x ∈ J, z ∣ x) := by
  classical
  have e : ∃ n, ∃ x ∈ J, x ≠ 0 ∧ x.natDegree = n := ⟨_,f,k,v,rfl⟩
  obtain ⟨x,i,a,b⟩ := Nat.find_spec e
  rcases Nat.eq_zero_or_pos x.natDegree with t|t
  · have j := eq_C_of_natDegree_eq_zero t
    exact .inl ⟨x.coeff 0,fun r => a (by rw [j,r,map_zero]),j ▸ i⟩
  obtain ⟨q,p,d,h⟩ := nonconstant_prime t
  exact .inr ⟨q,p,d,divides i a (fun x u j => b.trans_le (Nat.find_min' e ⟨x,u,j,rfl⟩)) p d h⟩

#print axioms divides
#print axioms nonconstant_prime
#print axioms alternative

end
end SigmaChrysocolla

/-! In characteristic zero a squarefree polynomial has no nonconstant common
prime factor with its Euler derivative unless it is divisible by X. -/

namespace SigmaChrysocolla
noncomputable section

open Polynomial
variable {R : Type} [CommRing R] [IsDomain R]
variable {J : Ideal R[X]} {m q f : R[X]}

variable [CharZero R]

lemma obstruct (s : Squarefree f) (u : ¬ X ∣ f) (p : Prime q)
    (d : 0 < q.natDegree) (v : q ∣ f) (w : q ∣ X * derivative f) : False := by
  have a : ¬ q ∣ X := fun z => u ((p.associated_of_dvd prime_X z).symm.dvd.trans v)
  have b := (p.dvd_or_dvd w).resolve_left a
  obtain ⟨g,e⟩ := v
  have c : ¬ q ∣ g := fun j => p.not_isUnit (s q (by rw [e]; exact mul_dvd_mul dvd_rfl j))
  rw [e,derivative_mul] at b
  have l : q ∣ derivative q * g := (dvd_add_left (dvd_mul_right ..)).mp b
  have k := (p.dvd_or_dvd l).resolve_right c
  exact (natDegree_derivative_lt d.ne').not_ge
    (natDegree_le_of_dvd k (derivative_ne_zero.mpr d.ne'))

variable [UniqueFactorizationMonoid R[X]]

theorem eliminate_single (s : Squarefree f) (u : ¬ X ∣ f)
    (v : f ∈ J) (w : X * derivative f ∈ J) : ∃ a : R, a ≠ 0 ∧ C a ∈ J := by
  rcases alternative v s.ne_zero with t|⟨_,p,d,l⟩
  · exact t
  exact (obstruct s u p d (l _ v) (l _ w)).elim

#print axioms obstruct
#print axioms eliminate_single

end
end SigmaChrysocolla

/-! View the selected coordinate as a univariate indeterminate over the remaining
coordinates. This carries its partial derivative to the ordinary derivative. -/

namespace SigmaChrysocolla
noncomputable section

open MvPolynomial
variable {I K : Type} [DecidableEq I] [Field K]
variable {S Y : MvPolynomial I K} {i j : I}

def view (K : Type) [Field K] (i : I) :
    MvPolynomial I K ≃ₐ[K] Polynomial (MvPolynomial {j : I // j ≠ i} K) :=
  (renameEquiv K (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft K _)

@[simp] lemma view_C (i : I) (c : K) : view K i (C c) = Polynomial.C (C c) := by
  simp [view]

@[simp] lemma view_self (i : I) : view K i (X i) = Polynomial.X := by
  simp [view,Equiv.optionSubtypeNe_symm_apply]

lemma view_other (h : j ≠ i) :
    view K i (X j) = Polynomial.C (X ⟨j,h⟩) := by
  simp [view,Equiv.optionSubtypeNe_symm_apply,h]

theorem read_deriv (i : I) (S : MvPolynomial I K) :
    view K i (pderiv i S) = Polynomial.derivative (view K i S) := by
  induction S using MvPolynomial.induction_on with
  | C a => simp
  | add f g u v => rw [map_add,map_add,u,v,map_add,map_add]
  | mul_X f j u =>
    rw [pderiv_mul,map_add,map_mul,map_mul,u,map_mul,Polynomial.derivative_mul]
    rcases eq_or_ne j i with rfl|h
    · simp
    rw [pderiv_X_of_ne h,map_zero,view_other h,Polynomial.derivative_C]

lemma degree (i : I) (S : MvPolynomial I K) :
    S.degreeOf i = (view K i S).natDegree := degreeOf_eq_natDegree i S

theorem no_coordinate (i : I) (a : MvPolynomial {j : I // j ≠ i} K) :
    i ∉ ((view K i).symm (Polynomial.C a)).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero,degree,AlgEquiv.apply_symm_apply,Polynomial.natDegree_C]
  exact not_not.mpr rfl

lemma square (s : Squarefree S) (i : I) : Squarefree (view K i S) := by
  intro q h
  have d := map_dvd (view K i).symm h
  rw [map_mul,AlgEquiv.symm_apply_apply] at d
  have v := (s _ d).map (view K i)
  rwa [AlgEquiv.apply_symm_apply] at v

#print axioms view
#print axioms view_C
#print axioms view_self
#print axioms view_other
#print axioms read_deriv
#print axioms degree
#print axioms no_coordinate
#print axioms square

end
end SigmaChrysocolla

/-! Eliminate each coordinate separately from the ideal generated by a squarefree
polynomial and all of its logarithmic partial derivatives. -/

namespace SigmaChrysocolla
noncomputable section

open MvPolynomial
variable {I K : Type} [DecidableEq I] [Field K]
variable {S Y : MvPolynomial I K} {i j : I}

def euler (S : MvPolynomial I K) : Ideal (MvPolynomial I K) :=
  Ideal.span ({S} ∪ Set.range (fun j => X j * pderiv j S))

section
variable [CharZero K]

theorem eliminate_of {J : Ideal (MvPolynomial I K)} (s : Squarefree S) (u : ¬ X i ∣ S)
    (v : S ∈ J) (w : X i * pderiv i S ∈ J) :
    ∃ r : MvPolynomial I K, r ≠ 0 ∧ i ∉ r.vars ∧ r ∈ J := by
  let E := view K i
  let A := J.comap E.symm.toRingHom
  have h : ¬ Polynomial.X ∣ E S := by
    intro b
    apply u
    rw [← view_self i] at b
    have k := map_dvd E.symm b
    change E.symm (E (X i)) ∣ E.symm (E S) at k
    rwa [AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply] at k
  have m : E S ∈ A := by
    change E.symm (E S) ∈ J
    rwa [AlgEquiv.symm_apply_apply]
  have t : Polynomial.X * Polynomial.derivative (E S) ∈ A := by
    change E.symm (Polynomial.X * Polynomial.derivative (view K i S)) ∈ J
    rw [← read_deriv, ← view_self i, ← map_mul]
    exact (E.symm_apply_apply _).symm ▸ w
  obtain ⟨a,b,c⟩ := eliminate_single (square s i) h m t
  exact ⟨E.symm (Polynomial.C a), (map_ne_zero_iff E.symm E.symm.injective).mpr
    (Polynomial.C_ne_zero.mpr b),no_coordinate i a,c⟩

theorem eliminate (s : Squarefree S) (u : ∀ i, ¬ X i ∣ S) (i : I) :
    ∃ r : MvPolynomial I K, r ≠ 0 ∧ i ∉ r.vars ∧ r ∈ euler S :=
  eliminate_of s (u i) (Ideal.subset_span (.inl rfl)) (Ideal.subset_span (.inr ⟨i,rfl⟩))

end

open SigmaRhodonite (block cut cut_self cut_other cut_C)
variable [Fintype I] [Nontrivial I] {c : I → K} {n : I → ℕ}

theorem avoids (u : ∀ i, c i ≠ 0) (p : ∀ i, 0 < n i)
    (g : block c n ∣ Y+1) (i : I) : ¬ X i ∣ Y := by
  obtain ⟨j,t⟩ := exists_ne i
  intro b
  have v := map_dvd (cut i 0) b
  rw [cut_self,map_zero,zero_dvd_iff] at v
  have d : C (c j)*X j^(n j)-1 ∣ Y+1 :=
    (Finset.dvd_prod_of_mem (fun k => C (c k)*X k^(n k)-1) (Finset.mem_univ j)).trans g
  have f := map_dvd (cut i 0) d
  rw [map_sub,map_mul,map_pow,cut_other _ t,cut_C,map_one,map_add,v,zero_add,map_one] at f
  obtain ⟨a,_,w⟩ := isUnit_iff_eq_C_of_isReduced.mp (isUnit_of_dvd_one f)
  have z := congrArg (eval (fun _ : I => (0:K))) w
  have l := congrArg (eval (fun _ : I => (1:K))) w
  simp only [map_sub,map_mul,map_pow,map_one,eval_C,eval_X,zero_pow (p j).ne',mul_zero] at z
  simp only [map_sub,map_mul,map_pow,map_one,eval_C,eval_X,one_pow,mul_one] at l
  exact u j (sub_left_inj.mp (l.trans z.symm))

variable [NormalizationMonoid (MvPolynomial I K)]
open UniqueFactorizationMonoid (squarefree_radical radical_dvd_self)

theorem radical_avoids (u : ∀ i, c i ≠ 0) (p : ∀ i, 0 < n i)
    (g : block c n ∣ Y+1) (i : I) : ¬ X i ∣ UniqueFactorizationMonoid.radical Y :=
  fun v => avoids u p g i (v.trans radical_dvd_self)

theorem radical [CharZero K] (u : ∀ i, c i ≠ 0) (p : ∀ i, 0 < n i)
    (g : block c n ∣ Y+1) (i : I) :
    ∃ r : MvPolynomial I K, r ≠ 0 ∧ i ∉ r.vars ∧ r ∈ euler (UniqueFactorizationMonoid.radical Y) :=
  eliminate squarefree_radical (radical_avoids u p g) i

#print axioms euler
#print axioms eliminate_of
#print axioms eliminate
#print axioms avoids
#print axioms radical_avoids
#print axioms radical

end
end SigmaChrysocolla

/-! In characteristic zero an ideal stable under all Euler derivatives contains
each monomial of any member. -/

namespace SigmaSpodumene
noncomputable section

open MvPolynomial
variable {I K : Type} [Field K] {S : MvPolynomial I K}
variable {J : Ideal (MvPolynomial I K)} {d : I →₀ ℕ}

lemma euler_coeff (i : I) (P : MvPolynomial I K) (m : I →₀ ℕ) :
    (X i * pderiv i P).coeff m = (m i : K) * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [X_mul_pderiv_monomial,coeff_smul,nsmul_eq_mul,coeff_monomial]
    split
    · subst n; rfl
    · rw [mul_zero,mul_zero]
  | add P Q p q =>
    simp [mul_add,p,q]

lemma one_term (s : S ∈ J) (m : d ∈ S.support)
    (u : ∀ z ∈ S.support, z = d) : monomial d (1:K) ∈ J := by
  rw [eq_monomial_of_support_subset_singleton u] at s
  have t := J.mul_mem_left (C ((S.coeff d)⁻¹)) s
  rwa [C_mul_monomial,inv_mul_cancel₀ (mem_support_iff.mp m)] at t

variable [CharZero K]

lemma isolate (h : ∀ i, ∀ P ∈ J, X i * pderiv i P ∈ J) (F : Finset (I →₀ ℕ))
    (s : S ∈ J) (m : d ∈ S.support) (r : S.support ⊆ F) : monomial d (1:K) ∈ J := by
  classical
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    by_cases z : ∀ j ∈ S.support, j = d
    · exact one_term s m z
    push Not at z
    obtain ⟨e,k,a⟩ := z
    have l : ∃ i, d i ≠ e i := by
      by_contra! p
      exact a (Finsupp.ext fun i => (p i).symm)
    obtain ⟨i,y⟩ := l
    let P := X i * pderiv i S - C (e i:K)*S
    have j : P ∈ J := J.sub_mem (h i S s) (J.mul_mem_left _ s)
    have v (t : I →₀ ℕ) : P.coeff t = ((t i:K)-(e i:K))*S.coeff t := by
      unfold P
      rw [coeff_sub,euler_coeff,coeff_C_mul,sub_mul]
    refine ih (F.erase e) (Finset.erase_ssubset (r k)) j ?_ ?_
    · rw [mem_support_iff,v]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast y)) (mem_support_iff.mp m)
    intro t w
    rw [mem_support_iff,v] at w
    refine Finset.mem_erase.mpr ⟨?_,r (mem_support_iff.mpr (right_ne_zero_of_mul w))⟩
    rintro rfl
    exact w (by rw [sub_self,zero_mul])

theorem term (h : ∀ i, ∀ P ∈ J, X i * pderiv i P ∈ J)
    (s : S ∈ J) (m : d ∈ S.support) : monomial d (1:K) ∈ J :=
  isolate h S.support s m (Finset.Subset.refl _)

#print axioms euler_coeff
#print axioms one_term
#print axioms isolate
#print axioms term

end
end SigmaSpodumene

/-! A coordinate absent from some monomial gives a pure product of the remaining
coordinates after evaluation. -/

namespace SigmaSpodumene
noncomputable section

open MvPolynomial
variable {I K : Type} [Field K] {S : MvPolynomial I K}
variable {J : Ideal (MvPolynomial I K)} {d : I →₀ ℕ}

variable {i : I}

lemma absent (a : ¬ X i ∣ S) : ∃ d ∈ S.support, d i = 0 := by
  by_contra! p
  apply a
  rw [S.as_sum]
  exact Finset.dvd_sum fun d m => X_dvd_monomial.mpr (.inr (p d m))

theorem omit_coord [CharZero K] (h : ∀ j, ∀ P ∈ J, X j * pderiv j P ∈ J)
    (s : S ∈ J) (a : ¬ X i ∣ S) : ∃ d : I →₀ ℕ, d i = 0 ∧ monomial d (1:K) ∈ J := by
  obtain ⟨d,m,v⟩ := absent a
  exact ⟨d,v,term h s m⟩

variable {R : Type} [CommSemiring R]

lemma eval₂_one (f : K →+* R) (g : I → R) (d : I →₀ ℕ) :
    eval₂ f g (monomial d 1) = ∏ j ∈ d.support, g j ^ d j := by
  rw [eval₂_monomial,map_one,one_mul]
  rfl

lemma aeval_one (K : Type) [Field K] [Algebra K R] (g : I → R) (d : I →₀ ℕ) :
    aeval g (monomial d (1:K)) = ∏ j ∈ d.support, g j ^ d j := by
  rw [aeval_monomial,map_one,one_mul]
  rfl

variable [Fintype I]

lemma eval₂_univ (f : K →+* R) (g : I → R) (d : I →₀ ℕ) :
    eval₂ f g (monomial d 1) = ∏ j, g j ^ d j := by
  rw [eval₂_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

lemma aeval_univ (K : Type) [Field K] [Algebra K R] (g : I → R) (d : I →₀ ℕ) :
    aeval g (monomial d (1:K)) = ∏ j, g j ^ d j := by
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

lemma aeval_erase [DecidableEq I] (K : Type) [Field K] [Algebra K R] (g : I → R)
    (a : d i = 0) : aeval g (monomial d (1:K)) = ∏ j ∈ Finset.univ.erase i, g j ^ d j := by
  rw [aeval_univ,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),a,pow_zero,one_mul]

#print axioms absent
#print axioms omit_coord
#print axioms eval₂_one
#print axioms aeval_one
#print axioms eval₂_univ
#print axioms aeval_univ
#print axioms aeval_erase

end
end SigmaSpodumene
