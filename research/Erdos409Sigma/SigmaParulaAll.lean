import Mathlib

/-! Exact degrees of spike chains, affine rigidity and a uniform timing theorem conditional on a square test over number fields. -/

/- Rational relations between the parameters at two successive spikes, and their functoriality. -/

namespace SigmaParula
noncomputable section


variable {K E : Type*} [Field K] [Field E]

def num (z : K) := z^4-2*z^3-4*z^2+2*z-13
def den (z : K) := z^4-2*z^3-z^2+2*z-4

inductive Chain : ℕ → K → Prop where
  | last : Chain 0 13
  | step {n : ℕ} {r s : K} (h : Chain n r) (t : ℕ) (z : K)
      (axis : 4*z^2=4^t*r*(z^2+3)) (input : s * den z=4*num z) : Chain (n+1) s

variable {r : K} {n : ℕ}

theorem Chain.map (h : Chain n r) (f : K →+* E) : Chain n (f r) := by
  induction h with
  | last => simpa [map_ofNat] using (Chain.last (K:=E))
  | step h t z a b ih =>
    exact .step ih t (f z) (by simpa [map_ofNat] using congrArg f a)
      (by simpa [num,den,map_ofNat] using congrArg f b)

#print axioms Chain.map

end
end SigmaParula

/- Small rational integers in the algebraic closure of the 13-adic numbers. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

lemma unit_nat (n : ℕ) (h : Nat.Coprime 13 n) : ‖(n:A)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[13] A),PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.mpr h

lemma two : ‖(2:A)‖=1 := by simpa using unit_nat 2 (by decide)
lemma three : ‖(3:A)‖=1 := by simpa using unit_nat 3 (by decide)
lemma four : ‖(4:A)‖=1 := by simpa using unit_nat 4 (by decide)
lemma thirteen : ‖(13:A)‖=(13:ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends 13 ((13:ℕ):ℚ_[13])
  rw [map_natCast,Padic.norm_p] at h
  simpa using h

lemma top (h : ‖x‖<‖y‖) : ‖x+y‖=‖y‖ :=
  (norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)

lemma stay {a : ℝ} (e : ‖x‖< a) (f : ‖y‖< a) : ‖x-y‖< a := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans_lt (max_lt e (by rwa [norm_neg]))

#print axioms unit_nat
#print axioms two
#print axioms three
#print axioms four
#print axioms thirteen
#print axioms top
#print axioms stay

end
end SigmaParula

/- Solving the norm of the quadratic pullback. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

lemma axis_order (r : ‖x‖<1) (a : 4*z^2=4^t*x*(z^2+3)) : ‖z‖^2=‖x‖ := by
  have i : (4-4^t*x)*z^2=4^t*x*3 := by linear_combination a
  have k : ‖(4:A)^t*x‖=‖x‖ := by rw [norm_mul,norm_pow,four,one_pow,one_mul]
  have f : ‖4-(4:A)^t*x‖=1 := by
    rw [sub_eq_neg_add,top (by rw [norm_neg,k,four];exact r),four]
  have l := congrArg (fun u : A => ‖u‖) i
  rw [norm_mul,norm_mul ((4:A)^t*x),f,k,three,norm_pow,mul_one,one_mul] at l
  exact l

lemma small_power (e : 0< ‖z‖) (f : ‖z‖<1) (l : 1< n) : ‖z^n‖<‖z‖ := by
  rw [norm_pow]
  simpa using pow_lt_pow_right_of_lt_one₀ e f l

lemma upper_poly (e : 0< ‖z‖) (f : ‖z‖<1) {k : A} (h : ‖k‖≤1) :
    ‖z^4-2*z^3-k*z^2‖ < ‖z‖ := by
  apply stay (stay (small_power e f (by decide)) _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt (small_power e f (by decide))
  rw [norm_mul,two,one_mul]
  exact small_power e f (by decide)

#print axioms axis_order
#print axioms small_power
#print axioms upper_poly

end
end SigmaParula

/- The rational map preserves the norm between the terminal radius and one. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

lemma num_order (e : (13:ℝ)⁻¹ < ‖z‖) (f : ‖z‖<1) : ‖num z‖=‖z‖ := by
  have k : 0< ‖z‖ := lt_trans (by norm_num) e
  have h := upper_poly k f four.le
  have i : ‖z^4-2*z^3-4*z^2+2*z‖=‖z‖ := by
    rw [top (by rw [norm_mul,two,one_mul];exact h),norm_mul,two,one_mul]
  unfold num
  rw [sub_eq_neg_add,top (by rw [norm_neg,thirteen,i];exact e),i]

lemma den_order (e : 0< ‖z‖) (f : ‖z‖<1) : ‖den z‖=1 := by
  have h := upper_poly e f (show ‖(1:A)‖≤1 by simp)
  rw [one_mul] at h
  have i : ‖z^4-2*z^3-z^2+2*z‖=‖z‖ := by
    rw [top (by rw [norm_mul,two,one_mul];exact h),norm_mul,two,one_mul]
  unfold den
  rw [sub_eq_add_neg,top (by rw [i,norm_neg,four];exact f),norm_neg,four]

lemma input_order (e : (13:ℝ)⁻¹ < ‖z‖) (f : ‖z‖<1)
    (i : y*den z=4*num z) : ‖y‖=‖z‖ := by
  have k : 0< ‖z‖ := lt_trans (by norm_num) e
  have j := congrArg (fun u : A => ‖u‖) i
  rwa [norm_mul,norm_mul,four,one_mul,num_order e f,den_order k f,mul_one] at j

#print axioms num_order
#print axioms den_order
#print axioms input_order

end
end SigmaParula

/- The exact power of the first norm for a chain with n intermediate transitions. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

theorem Chain.norm (h : Chain n x) :
    ‖x‖^(2^n)=(13:ℝ)⁻¹ ∧ (13:ℝ)⁻¹≤‖x‖ ∧ ‖x‖<1 := by
  induction h with
  | last =>
    rw [thirteen]
    norm_num
  | @step n r s h t z a i ih =>
    obtain ⟨k,p,q⟩ := ih
    have e := axis_order q a
    have g : (13:ℝ)⁻¹<‖z‖ := by
      nlinarith only [e,p,norm_nonneg z]
    have f : ‖z‖<1 := by nlinarith only [e,q]
    rw [input_order g f i,pow_succ',pow_mul,e]
    exact ⟨k,g.le,f⟩

theorem Chain.size {K : Type*} [Field K] {r : K} (h : Chain n r) (f : K →+* A) :
    ‖f r‖^(2^n)=(13:ℝ)⁻¹ := (h.map f).norm.1

#print axioms Chain.norm
#print axioms Chain.size

end
end SigmaParula

/- Distinct powers below the ramification denominator remain distinct in norm after scaling by elements of discrete valuation. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

lemma scale_power (h : ‖x‖^n=(13:ℝ)⁻¹) (k : ℤ) (a : ‖y‖=(13:ℝ)^k) (i : ℕ) :
    ‖y*x^i‖^n = (13:ℝ)^(k*(n:ℤ)-(i:ℤ)) := by
  rw [norm_mul,norm_pow,a,mul_pow,pow_right_comm ‖x‖ i n,h,
    zpow_sub₀ (by norm_num : (13:ℝ)≠0),zpow_mul,zpow_natCast,zpow_natCast,inv_pow,div_eq_mul_inv]

lemma mod_exponent {i j : Fin n} {k l : ℤ}
    (f : k*(n:ℤ)-(i.val:ℤ)=l*(n:ℤ)-(j.val:ℤ)) : i=j := by
  have g : (i.val:ℤ) % (n:ℤ) = (j.val:ℤ) % (n:ℤ) := by
    have a : (i.val:ℤ)+l*(n:ℤ)=(j.val:ℤ)+k*(n:ℤ) := by omega
    simpa only [Int.add_mul_emod_self_right] using congrArg (fun q => q % (n:ℤ)) a
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at g
  exact Fin.ext (by omega)

lemma separate (h : ‖x‖^n=(13:ℝ)⁻¹) {i j : Fin n} {k l : ℤ}
    (a : ‖y‖=(13:ℝ)^k) (b : ‖z‖=(13:ℝ)^l) (u : ‖y*x^i.val‖=‖z*x^j.val‖) : i=j := by
  apply mod_exponent (k:=k) (l:=l)
  apply zpow_right_injective₀ (by norm_num : (0:ℝ)<13) (by norm_num)
  exact (scale_power h k a i).symm.trans ((congrArg (·^n) u).trans (scale_power h l b j))

#print axioms scale_power
#print axioms mod_exponent
#print axioms separate

end
end SigmaParula

/- An ultrametric sum with a unique dominant summand cannot vanish. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

open Finset

lemma short {ι : Type*} {f : ι → A} {b : ℝ} (t : Finset ι) (p : 0< b)
    (h : ∀ j∈t, ‖f j‖< b) : ‖∑ j∈t, f j‖< b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa
  | @insert i t l ih =>
    rw [sum_insert l]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h i (mem_insert_self ..))
      (ih fun j e => h j (mem_insert_of_mem e)))

lemma unique {ι : Type*} [Fintype ι] {f : ι → A}
    (u : ∀ i j, f i≠0 → f j≠0 → ‖f i‖=‖f j‖ → i=j)
    (h : ∑ i, f i=0) (i : ι) : f i=0 := by
  classical
  by_contra v
  obtain ⟨k,m,a⟩ := exists_max_image univ (fun x => ‖f x‖) ⟨i,mem_univ _⟩
  have p : 0< ‖f k‖ := (norm_pos_iff.mpr v).trans_le (a i (mem_univ _))
  have d : ‖∑ j∈univ.erase k,f j‖<‖f k‖ := by
    apply short _ p
    intro j hj
    obtain ⟨b,r⟩ := mem_erase.mp hj
    refine (a j r).lt_of_ne fun e => b (u j k ?_ (norm_pos_iff.mp p) e)
    exact norm_pos_iff.mp (e.symm ▸ p)
  have l := top d
  rw [sum_erase_add _ f m,h,norm_zero] at l
  exact p.ne l

theorem independent {R K : Type*} [Field R] [Field K] [Algebra R K]
    (f : K →+* A) (a : ∀ q : R, q≠0 → ∃ k : ℤ, ‖f (algebraMap R K q)‖=(13:ℝ)^k)
    {r : K} (h : ‖f r‖^n=(13:ℝ)⁻¹) :
    LinearIndependent R (fun i : Fin n => r^i.val) := by
  have s : r ≠ 0 := by
    intro d
    rw [d,map_zero,norm_zero] at h
    cases n <;> norm_num at h
  rw [Fintype.linearIndependent_iff]
  intro g e i
  simp only [Algebra.smul_def] at e
  have w := congrArg f e
  rw [map_sum,map_zero] at w
  have l := unique (f:=fun j : Fin n => f (algebraMap R K (g j)*r^j.val)) (by
    intro j k b c m
    obtain ⟨u,x⟩ := a (g j) (by intro t; simp [t] at b)
    obtain ⟨v,y⟩ := a (g k) (by intro t; simp [t] at c)
    simp only [map_mul,map_pow] at m
    exact separate h x y m) w i
  simpa [s] using l

#print axioms short
#print axioms unique
#print axioms independent

end
end SigmaParula

/- Every further spike doubles the minimum rational degree. In particular no rational field supports two. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

variable {K : Type*} [Field K] [CharZero K] {r : K}

lemma rat (f : K →+* A) (q : ℚ) (a : q≠0) :
    ∃ k : ℤ, ‖f (algebraMap ℚ K q)‖=(13:ℝ)^k := by
  have d : (q:ℚ_[13])≠0 := by exact_mod_cast a
  obtain ⟨k,h⟩ := Padic.padicNormE.image d
  refine ⟨-k,?_⟩
  have e : f (algebraMap ℚ K q)=algebraMap ℚ_[13] A q := by simp
  rw [e,PadicAlgCl.norm_extends,h]
  push_cast
  rfl

theorem Chain.independent_rat (g : Chain n r) (f : K →+* A) :
    LinearIndependent ℚ (fun i : Fin (2^n) => r^i.val) :=
  independent f (rat f) (g.size f)

theorem Chain.degree [FiniteDimensional ℚ K] (g : Chain n r) :
    2^n ≤ Module.finrank ℚ K := by
  let f : K →ₐ[ℚ] A := IsAlgClosed.lift
  simpa using (g.independent_rat f.toRingHom).fintype_card_le_finrank

theorem rational {r : ℚ} (g : Chain n r) : n=0 ∧ r=13 := by
  have k : 2^n≤ (1:ℕ) := by simpa using g.degree
  cases n with
  | zero =>
    cases g
    exact ⟨rfl,rfl⟩
  | succ n =>
    rw [pow_succ] at k
    have : 0 < 2^n := by positivity
    omega

#print axioms rat
#print axioms Chain.independent_rat
#print axioms Chain.degree
#print axioms rational

end
end SigmaParula

/- The equation on consecutive values is at most quadratic over the field of the later value. -/

namespace SigmaParula
noncomputable section
open IntermediateField Polynomial Module
variable {K : Type*} [Field K] [CharZero K]
variable {r s z : K} {n t : ℕ} {E F : IntermediateField ℚ K}

lemma sq_formula (a : 4*z^2=4^t*r*(z^2+3)) :
    z^2=(4^t*r*3)/(4-4^t*r) := by
  have b : (4:K)-4^t*r≠0 := by
    intro e
    rw [←sub_eq_zero.mp e] at a
    have : (12:K)=0 := by linear_combination -a
    norm_num at this
  rw [eq_div_iff b]
  linear_combination a

lemma den_ne (a : 4*z^2=4^t*r*(z^2+3)) (b : s*den z=4*num z) : den z≠0 := by
  intro e
  rw [e,mul_zero] at b
  have y : z^2+3=0 := by
    unfold num at b
    unfold den at e
    linear_combination b/12 + e/3
  rw [y,mul_zero] at a
  have : (12:K)=0 := by linear_combination 4*y - a
  norm_num at this

lemma num_mem (e : z∈E) : num z∈E := by
  unfold num
  exact sub_mem (add_mem (sub_mem (sub_mem (pow_mem e 4)
    (mul_mem (by norm_num) (pow_mem e 3))) (mul_mem (by norm_num) (pow_mem e 2)))
    (mul_mem (by norm_num) e)) (by norm_num)

lemma den_mem (e : z∈E) : den z∈E := by
  unfold den
  exact sub_mem (add_mem (sub_mem (sub_mem (pow_mem e 4)
    (mul_mem (by norm_num) (pow_mem e 3))) (pow_mem e 2))
    (mul_mem (by norm_num) e)) (by norm_num)

#print axioms sq_formula
#print axioms den_ne
#print axioms num_mem
#print axioms den_mem

end
end SigmaParula

/- Adjoining one auxiliary parameter increases the degree by at most a factor of two. -/

namespace SigmaParula
noncomputable section
open IntermediateField Polynomial Module
variable {K : Type*} [Field K] [CharZero K]
variable {r s z : K} {n t : ℕ} {E F : IntermediateField ℚ K}

lemma pair_degree (e : z^2∈E) :
    FiniteDimensional E E⟮z⟯ ∧ finrank E E⟮z⟯ ≤ 2 := by
  let c : E := ⟨z^2,e⟩
  have a : (aeval z) (X^2-C c)=0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have b := monic_X_pow_sub_C c (by decide : (2:ℕ)≠0)
  have i : IsIntegral E z := ⟨_,b,a⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional i,?_⟩
  rw [IntermediateField.adjoin.finrank i]
  exact (natDegree_le_natDegree (minpoly.min E z b a)).trans natDegree_X_pow_sub_C.le

lemma double_rank (B C : Type*) [Field B] [Field C] [Algebra ℚ B]
    [Algebra B C] [Algebra ℚ C] [IsScalarTower ℚ B C] (b : finrank B C ≤ 2) :
    finrank ℚ C ≤ finrank ℚ B * 2 := by
  rw [←finrank_mul_finrank ℚ B C]
  exact Nat.mul_le_mul_left _ b

lemma extend [FiniteDimensional ℚ E] (e : z^2∈E) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧
      finrank ℚ F ≤ finrank ℚ E * 2 ∧ E ≤ F ∧ z∈F := by
  obtain ⟨u,v⟩ := pair_degree e
  let T := E⟮z⟯
  have p : FiniteDimensional ℚ T := Module.Finite.trans E T
  refine ⟨T.restrictScalars ℚ,p,?_,?_,mem_adjoin_simple_self E z⟩
  · change finrank ℚ T ≤ finrank ℚ E * 2
    exact double_rank E T v
  intro y h
  exact T.algebraMap_mem (⟨y,h⟩:E)

#print axioms double_rank
#print axioms pair_degree
#print axioms extend

end
end SigmaParula

/- Realization over an intermediate field, retaining the full chain over that field. -/

namespace SigmaParula
noncomputable section
open IntermediateField Polynomial Module
variable {K : Type*} [Field K] [CharZero K]
variable {r s z : K} {n t : ℕ} {E F : IntermediateField ℚ K}

def Inside (E : IntermediateField ℚ K) (n : ℕ) (r : K) :=
  ∃ x : E, (x:K)=r ∧ Chain n x

lemma Inside.up (q : Inside E n r) (u : E ≤ F) : Inside F n r := by
  obtain ⟨x,a,b⟩ := q
  exact ⟨inclusion u x,a,b.map (inclusion u).toRingHom⟩

lemma Inside.mem (q : Inside E n r) : r∈E := by
  obtain ⟨x,rfl,_⟩ := q
  exact x.property

lemma auxiliary (a : 4*z^2=4^t*r*(z^2+3)) (e : r∈E) : z^2∈E := by
  rw [sq_formula a]
  exact div_mem (mul_mem (mul_mem (pow_mem (by norm_num) t) e) (by norm_num))
    (sub_mem (by norm_num) (mul_mem (pow_mem (by norm_num) t) e))

lemma Inside.next (q : Inside E n r) (a : 4*z^2=4^t*r*(z^2+3))
    (b : s*den z=4*num z) (e : z∈E) : Inside E (n+1) s := by
  obtain ⟨x,h,p⟩ := q
  have y : s∈E := by
    rw [(eq_div_iff (den_ne a b)).mpr b]
    exact div_mem (mul_mem (by norm_num) (num_mem e)) (den_mem e)
  refine ⟨⟨s,y⟩,rfl,.step p t ⟨z,e⟩ ?_ ?_⟩
  · apply E.val.injective
    simp only [map_mul,map_pow,map_add,map_ofNat]
    rw [← h] at a
    exact a
  apply E.val.injective
  simp only [den,num,map_mul,map_pow,map_add,map_sub,map_ofNat]
  exact b

#print axioms Inside.up
#print axioms Inside.mem
#print axioms auxiliary
#print axioms Inside.next

end
end SigmaParula

/- Realize the chain by a tower of quadratic equations in the original ambient field. -/

namespace SigmaParula
noncomputable section
open IntermediateField Polynomial Module
variable {K : Type*} [Field K] [CharZero K]
variable {r s z : K} {n t : ℕ} {E F : IntermediateField ℚ K}

def Small (E : IntermediateField ℚ K) (n : ℕ) (r : K) : Prop :=
  FiniteDimensional ℚ E ∧ finrank ℚ E ≤ 2^n ∧ Inside E n r

lemma Small.step (h : Small E n r) (a : 4*z^2=4^t*r*(z^2+3)) (b : s*den z=4*num z) :
    ∃ F : IntermediateField ℚ K, Small F (n+1) s ∧ E≤ F ∧ z∈F := by
  obtain ⟨i,l,j⟩ := h
  obtain ⟨F,d,v,e,f⟩ := extend (auxiliary a j.mem)
  refine ⟨F,⟨d,?_,(j.up e).next a b f⟩,e,f⟩
  rw [pow_succ]
  exact v.trans (Nat.mul_le_mul_right 2 l)

theorem Chain.small (g : Chain n r) : ∃ E : IntermediateField ℚ K, Small E n r := by
  induction g with
  | last =>
    refine ⟨⊥,inferInstance,by rw [IntermediateField.finrank_bot,pow_zero],13,?_,.last⟩
    exact map_ofNat (⊥ : IntermediateField ℚ K).val 13
  | step h t z a b ih =>
    obtain ⟨E,q⟩ := ih
    obtain ⟨F,f,_,_⟩ := q.step a b
    exact ⟨F,f⟩

#print axioms Small.step
#print axioms Chain.small

end
end SigmaParula

/- The field generated by the first parameter already contains a realization and has the exact degree. -/

namespace SigmaParula
noncomputable section
open IntermediateField Polynomial Module
variable {K : Type*} [Field K] [CharZero K]
variable {r s z : K} {n t : ℕ} {E F : IntermediateField ℚ K}
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem Chain.free (q : Chain n r) :
    LinearIndependent ℚ (fun i : Fin (2^n) => r^i.val) := by
  obtain ⟨E,u,_,x,rfl,w⟩ := q.small
  have a := w.independent_rat (IsAlgClosed.lift (R:=ℚ) (S:=E) (M:=PadicAlgCl 13)).toRingHom
  have b := a.map' E.val.toLinearMap (LinearMap.ker_eq_bot.mpr E.val.injective)
  have e : (fun i : Fin (2^n) => (x:K)^i.val) =
      E.val.toLinearMap ∘ (fun i : Fin (2^n) => x^i.val) :=
    funext fun i => (map_pow E.val x i.val).symm
  rw [e]
  exact b

lemma Chain.lower (q : Chain n r) [FiniteDimensional ℚ F] (d : r∈F) :
    2^n ≤ finrank ℚ F := by
  have j : LinearIndependent ℚ (fun i : Fin (2^n) => (⟨r,d⟩:F)^i.val) := by
    apply LinearIndependent.of_comp F.val.toLinearMap
    have e : F.val.toLinearMap ∘ (fun i : Fin (2^n) => (⟨r,d⟩:F)^i.val) =
        (fun i : Fin (2^n) => r^i.val) :=
      funext fun i => map_pow F.val (⟨r,d⟩:F) i.val
    rw [e]
    exact q.free
  simpa using j.fintype_card_le_finrank

lemma Small.primitive (w : Small E n r) : ℚ⟮r⟯=E := by
  obtain ⟨u,l,h⟩ := w
  have a : ℚ⟮r⟯≤ E := adjoin_simple_le_iff.mpr h.mem
  have p : FiniteDimensional ℚ ℚ⟮r⟯ :=
    FiniteDimensional.of_injective (inclusion a).toLinearMap (inclusion_injective a)
  obtain ⟨x,rfl,j⟩ := h
  have y := j.map E.val.toRingHom
  exact eq_of_le_of_finrank_le a (l.trans (y.lower (mem_adjoin_simple_self ℚ _)))

theorem Chain.exact_degree (q : Chain n r) :
    FiniteDimensional ℚ ℚ⟮r⟯ ∧ finrank ℚ ℚ⟮r⟯ = 2^n ∧ Inside ℚ⟮r⟯ n r := by
  obtain ⟨E,w⟩ := q.small
  rw [w.primitive]
  obtain ⟨u,l,h⟩ := w
  exact ⟨u,le_antisymm l (q.lower h.mem),h⟩

#print axioms Chain.free
#print axioms Chain.lower
#print axioms Small.primitive
#print axioms Chain.exact_degree

end
end SigmaParula

/- Recover the next parameter and the separating auxiliary root in every field containing the initial parameter. -/

namespace SigmaParula
noncomputable section
open IntermediateField Polynomial Module
variable {K : Type*} [Field K] [CharZero K]
variable {r s z : K} {n t : ℕ} {E F : IntermediateField ℚ K}

theorem recover (q : Chain n r) (a : 4*z^2=4^t*r*(z^2+3))
    (b : s*den z=4*num z) (j : s∈F) : r∈F ∧ z∈F := by
  obtain ⟨E,u⟩ := q.small
  obtain ⟨T,w,d,k⟩ := u.step a b
  have e : T≤ F := w.primitive ▸ adjoin_simple_le_iff.mpr j
  exact ⟨e (d u.2.2.mem),e k⟩

theorem Chain.descend (q : Chain n r) (a : r∈E) : Chain n (⟨r,a⟩:E) := by
  obtain ⟨x,b,c⟩ := q.exact_degree.2.2.up (adjoin_simple_le_iff.mpr a)
  rwa [← show x=(⟨r,a⟩:E) from Subtype.ext b]

theorem Chain.unique_length {m : ℕ} (q : Chain n r) (h : Chain m r) : n=m :=
  (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
    (q.exact_degree.2.1.symm.trans h.exact_degree.2.1)

theorem Chain.at_rat (q : Chain n r) {a : ℚ} (j : r=(a:K)) : n=0 ∧ a=13 := by
  have f : r∈ (⊥ : IntermediateField ℚ K) := by
    rw [j]
    exact (⊥ : IntermediateField ℚ K).algebraMap_mem a
  have t : 2^n≤(1:ℕ) := (q.lower f).trans IntermediateField.finrank_bot.le
  have m : n=0 := Nat.eq_zero_of_not_pos fun d =>
    (pow_right_strictMono₀ (by decide : (1:ℕ)<2) d).not_ge (by simpa using t)
  subst n
  cases q
  exact ⟨rfl,by exact_mod_cast j.symm⟩

#print axioms recover
#print axioms Chain.descend
#print axioms Chain.unique_length
#print axioms Chain.at_rat

end
end SigmaParula

/- Rational coordinates in the field generated by a square root of negative three. -/

namespace SigmaParula
noncomputable section
open IntermediateField Polynomial Module
variable {K : Type*} [Field K] [CharZero K]
variable {r s z : K} {n t : ℕ} {E F : IntermediateField ℚ K}

lemma coordinates (q : z^2+3=0) (h : s∈ℚ⟮z⟯) :
    ∃ a b : ℚ, s=(a:K)+(b:K)*z := by
  induction h using IntermediateField.adjoin_induction with
  | mem t e =>
    obtain rfl : t=z := e
    exact ⟨0,1,by simp⟩
  | algebraMap a => exact ⟨a,0,by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,b,rfl⟩ := i
    obtain ⟨c,d,rfl⟩ := j
    exact ⟨a+c,b+d,by push_cast;ring⟩
  | mul _ _ _ _ i j =>
    obtain ⟨a,b,rfl⟩ := i
    obtain ⟨c,d,rfl⟩ := j
    refine ⟨a*c-3*b*d,b*c+a*d,?_⟩
    push_cast
    linear_combination (b:K)*d*q
  | inv _ _ i =>
    obtain ⟨a,b,rfl⟩ := i
    by_cases v : a^2+3*b^2=0
    · have e : a=0 := by nlinarith
      have l : b=0 := by nlinarith
      exact ⟨0,0,by simp [e,l]⟩
    refine ⟨a/(a^2+3*b^2),-b/(a^2+3*b^2),?_⟩
    have n : (a:K)^2+3*b^2≠0 := by exact_mod_cast v
    have m : ((a:K)+b*z)*(a-b*z)=(a:K)^2+3*b^2 := by
      linear_combination -(b:K)^2*q
    push_cast
    rw [div_mul_eq_mul_div,←add_div,neg_mul,←sub_eq_add_neg]
    apply inv_eq_of_mul_eq_one_right
    rw [←mul_div_assoc,m,div_self n]

lemma simple_finite (q : z^2+3=0) : FiniteDimensional ℚ ℚ⟮z⟯ := by
  have a : IsIntegral ℚ z := by
    refine ⟨X^2-C (-3),monic_X_pow_sub_C _ (by decide),?_⟩
    simpa using q
  exact IntermediateField.adjoin.finiteDimensional a

#print axioms coordinates
#print axioms simple_finite

end
end SigmaParula

/- The norm group of the quadratic field at thirteen is discrete with integral exponents. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

lemma discrete_rat {a : ℚ} (h : a≠0) : ∃ i:ℤ, ‖(a:A)‖=(13:ℝ)^i := by
  simpa using rat (RingHom.id A) a h

lemma discrete_pair {a b : ℚ} (q : z^2+3=0) (u : (a:A)+b*z≠0) :
    ∃ i:ℤ, ‖(a:A)+b*z‖=(13:ℝ)^i := by
  have m : ‖z‖=1 := by
    have k := congrArg (fun b : A => ‖b‖) (eq_neg_of_add_eq_zero_left q)
    rw [norm_pow,norm_neg,three] at k
    nlinarith [norm_nonneg z]
  by_cases e : ‖(a:A)‖ = ‖(a:A)+b*z‖
  · rw [←e]
    exact discrete_rat (by
      intro l
      have d := norm_pos_iff.mpr u
      rw [←e,l] at d
      simp at d)
  have y : b≠0 := by intro w; simp [w] at e
  rcases lt_or_gt_of_ne e with l|l
  · have k : ‖(a:A)+b*z‖=‖(b:A)*z‖ := by
      have v := (norm_add_le_max (a:A) (b*z))
      have : ‖(a:A)‖<‖(b:A)*z‖ := (lt_max_iff.mp (l.trans_le v)).resolve_left (lt_irrefl _)
      exact top this
    rw [k,norm_mul,m,mul_one]
    exact discrete_rat y
  have p : ‖(a:A)-b*z‖=‖(a:A)‖ := by
    rw [show (a:A)-b*z= -((a:A)+b*z)+2*a by ring,
      top (by rw [norm_neg,norm_mul,two,one_mul];exact l),norm_mul,two,one_mul]
  have h : a≠0 := by
    intro b₀
    rw [b₀,Rat.cast_zero,norm_zero] at l
    exact (norm_nonneg _).not_gt l
  obtain ⟨i,k⟩ := discrete_rat h
  obtain ⟨j,r⟩ := discrete_rat (by positivity : a^2+3*b^2≠0)
  have b₀ : ((a^2+3*b^2:ℚ):A)=(a+b*z)*(a-b*z) := by
    push_cast
    linear_combination (b:A)^2*q
  rw [b₀,norm_mul,p,k] at r
  refine ⟨j-i,?_⟩
  rw [zpow_sub₀ (by norm_num : (13:ℝ)≠0)]
  exact (eq_div_iff (by positivity)).mpr r

#print axioms discrete_rat
#print axioms discrete_pair

end
end SigmaParula

/- The exit quadratic forces a nonintegral 13-adic order even for a single spike. -/

namespace SigmaParula
noncomputable section
open IsUltrametricDist
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "A" => PadicAlgCl 13
variable {x y z : A} {n t : ℕ}

lemma exit_size (h : Chain n x) (e : (y-1)^2+4^t*x*y=0) :
    ‖y-1‖^(2^(n+1))=(13:ℝ)⁻¹ := by
  obtain ⟨a,l,u⟩ := h.norm
  have i := congrArg (fun b : A => ‖b‖) (eq_neg_of_add_eq_zero_left e)
  rw [norm_pow,norm_neg,norm_mul,norm_mul,norm_pow,four,one_pow,one_mul] at i
  have d : ‖y‖=1 := by
    rcases lt_trichotomy ‖y‖ 1 with k|k|k
    · rw [sub_eq_add_neg,top (by rw [norm_neg,norm_one];exact k),norm_neg,norm_one] at i
      nlinarith [norm_nonneg x]
    · exact k
    rw [sub_eq_neg_add,top (by rw [norm_neg,norm_one];exact k)] at i
    nlinarith
  rw [pow_succ',pow_mul,i,d,mul_one,a]

lemma exclude_discrete (h : Chain n x) (e : (y-1)^2+4^t*x*y=0)
    (p : ∃ i:ℤ, ‖y-1‖=(13:ℝ)^i) : False := by
  have g := exit_size h e
  obtain ⟨i,k⟩ := p
  have b : i*(2^(n+1):ℕ) = (-1:ℤ) := by
    apply zpow_right_injective₀ (by norm_num : (0:ℝ)<13) (by norm_num)
    dsimp only
    rw [zpow_mul,zpow_natCast,←k,g,zpow_neg_one]
  rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,←mul_assoc] at b
  omega

lemma no_exit (h : Chain n x) (q : z^2+3=0) {a b : ℚ}
    (c : y=(a:A)+b*z) (e : (y-1)^2+4^t*x*y=0) : False := by
  have k := exit_size h e
  have r : y-1=(↑(a-1:ℚ):A)+b*z := by rw [c];push_cast;ring
  rw [r] at k
  have n₀ : (↑(a-1:ℚ):A)+b*z≠0 := by
    intro l
    rw [l,norm_zero,zero_pow (by positivity : 2^(n+1)≠(0:ℕ))] at k
    norm_num at k
  exact exclude_discrete h e (by rw [r];exact discrete_pair q n₀)

#print axioms exit_size
#print axioms exclude_discrete
#print axioms no_exit

end
end SigmaParula

/- The equation for entry into the first spike has no solution in the field generated by a square root of negative three. -/

namespace SigmaParula
noncomputable section
open IntermediateField Polynomial Module
variable {K : Type*} [Field K] [CharZero K]
variable {r s z : K} {n t : ℕ} {E F : IntermediateField ℚ K}
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

lemma enter_mem (a : s∈E) (e : (s-1)^2+4^t*r*s=0) : r∈E := by
  have p : s≠0 := by intro d; rw [d] at e; norm_num at e
  have h : r= -(s-1)^2/(4^t*s) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero t (by norm_num : (4:K)≠0)) p)]
    linear_combination e
  rw [h]
  exact div_mem (neg_mem (pow_mem (sub_mem a (one_mem E)) _))
    (mul_mem (pow_mem (by norm_num) _) a)

theorem Chain.excludes (h : Chain n r) (q : z^2+3=0)
    (e : (s-1)^2+4^t*r*s=0) : s∉ℚ⟮z⟯ := by
  intro d
  have f := enter_mem d e
  let B := ℚ⟮z⟯
  have : FiniteDimensional ℚ B := simple_finite q
  let ρ : B →+* PadicAlgCl 13 := (IsAlgClosed.lift (R:=ℚ) (S:=B) (M:=PadicAlgCl 13)).toRingHom
  let w : B := ⟨z,mem_adjoin_simple_self ℚ z⟩
  let x : B := ⟨s,d⟩
  let y : B := ⟨r,f⟩
  have q₀ : w^2+3=0 := by
    apply B.val.injective
    simp only [map_pow,map_add,map_ofNat,map_zero]
    exact q
  have e₀ : (x-1)^2+4^t*y*x=0 := by
    apply B.val.injective
    simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_one,map_zero]
    exact e
  obtain ⟨a,b,i⟩ := coordinates q d
  have j : x=(a:B)+b*w := by
    apply B.val.injective
    simp only [map_ratCast,map_mul,map_add]
    exact i
  apply no_exit (y:=ρ x) (t:=t) ((h.descend f).map ρ) (z:=ρ w) (a:=a) (b:=b)
  · simpa [map_ofNat] using congrArg ρ q₀
  · simpa using congrArg ρ j
  simpa [map_ofNat] using congrArg ρ e₀

#print axioms enter_mem
#print axioms Chain.excludes

end
end SigmaParula

/- Affine high-order transitions. Every product of n linear factors has sixth power (-27)^n. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

def Branch (a : K) := a^2-3*a+3=0

inductive Run (u : K) : ℕ → K → Prop where
  | nil : Run u 0 u
  | cons {m : ℕ} {v : K} (a : K) (h : Branch a)
      (r : Run u m v) : Run u (m+1) (-1-a*v)

lemma Branch.nz (h : Branch a) : a≠0 := by
  rintro rfl
  norm_num [Branch] at h

omit [CharZero K] in
lemma Branch.six (h : Branch a) : (-a)^6 = -27 := by
  unfold Branch at h
  linear_combination (a^4+3*a^3+6*a^2+9*a+9)*h

omit [CharZero K] in
lemma Branch.choice (h : Branch a) (q : Branch b) : b=a ∨ b=3-a := by
  unfold Branch at h q
  have s : (b-a)*(b-(3-a))=0 := by linear_combination q-h
  simpa [sub_eq_zero] using s

lemma Branch.ne (h : Branch a) : a ≠ 3-a := by
  intro q
  unfold Branch at h
  have e : (3:K)=0 := by linear_combination 4*h - (2*a-3)*q
  norm_num at e

omit [CharZero K] in
lemma Branch.root (h : Branch a) : (2*a-3)^2+3=0 := by
  unfold Branch at h
  linear_combination 4*h

lemma Branch.mem (h : Branch a) (q : z^2+3=0) : a∈ℚ⟮z⟯ := by
  have v : Branch ((3-z)/2) := by unfold Branch;linear_combination q/4
  have n : (3-z)/2∈ℚ⟮z⟯ :=
    div_mem (sub_mem (by norm_num) (mem_adjoin_simple_self ℚ z)) (by norm_num)
  rcases v.choice h with e|e
  · exact e ▸ n
  rw [e]
  exact sub_mem (by norm_num) n

#print axioms Branch.nz
#print axioms Branch.six
#print axioms Branch.choice
#print axioms Branch.ne
#print axioms Branch.root
#print axioms Branch.mem

end
end SigmaParula

/- Over the Eisenstein field the length of a run with two fixed endpoints is unique unless both endpoints lie in that field. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

theorem Run.affine (h : Run u n x) (p : z^2+3=0) :
    ∃ a b : K, a∈ℚ⟮z⟯ ∧ b∈ℚ⟮z⟯ ∧ x=a+b*u ∧ b^6=(-27)^n := by
  induction h with
  | nil => exact ⟨0,1,zero_mem _,one_mem _,by ring,by ring⟩
  | cons c q _ ih =>
    obtain ⟨a,b,j,k,rfl,e⟩ := ih
    exact ⟨-1-c*a,-c*b,sub_mem (neg_mem (one_mem _)) (mul_mem (q.mem p) j),
      mul_mem (neg_mem (q.mem p)) k,by ring,by rw [mul_pow,q.six,e,pow_succ']⟩

lemma same_power (a : (-27:K)^n=(-27)^m) : n=m := by
  have e : (-27:ℤ)^n=(-27)^m := by exact_mod_cast a
  have i := congrArg Int.natAbs e
  simp only [Int.natAbs_pow] at i
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<(-27:ℤ).natAbs)).injective i

theorem Run.repeat (h : Run u n x) (j : Run u m x) (p : z^2+3=0) (v : n≠m) :
    u∈ℚ⟮z⟯ := by
  obtain ⟨a,b,i,k,e,d⟩ := h.affine p
  obtain ⟨c,f,l,t,r,s⟩ := j.affine p
  have g : b-f ≠0 := sub_ne_zero.mpr (fun b₀ =>
    v (same_power (d.symm.trans ((congrArg (·^6) b₀).trans s))))
  have y : u=(c-a)/(b-f) := by
    rw [eq_div_iff g]
    linear_combination r-e
  rw [y]
  exact div_mem (sub_mem l i) (sub_mem k t)

#print axioms Run.affine
#print axioms same_power
#print axioms Run.repeat

end
end SigmaParula

/- Only two lengths can lead to a fixed regular exit followed by a specified chain of spikes. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

lemma recover_exit (p : z^2+3=0) (q : Branch a) (e : u*(1+a*s) = -1)
    (d : u∈ℚ⟮z⟯) : s∈ℚ⟮z⟯ := by
  have f : u≠0 := by intro g;rw [g] at e;norm_num at e
  have i : s=(-1-u)/(u*a) := by
    rw [eq_div_iff (mul_ne_zero f q.nz)]
    linear_combination e
  rw [i]
  exact div_mem (sub_mem (neg_mem (one_mem _)) d) (mul_mem d (q.mem p))

def Exit (s x : K) (n : ℕ) := ∃ a u : K, Branch a ∧ u*(1+a*s)= -1 ∧ Run u n x

theorem one_length (h : Chain j r) (p : (s-1)^2+4^t*r*s=0)
    (q : Branch a) (e : u*(1+a*s)= -1) (f : y*(1+a*s)= -1)
    (i : Run u n x) (l : Run y m x) : n=m := by
  have a₀ : 1+a*s≠0 := by intro d;rw [d] at e;norm_num at e
  have b : u=y := mul_right_cancel₀ a₀ (e.trans f.symm)
  subst y
  by_contra g
  exact h.excludes q.root p (recover_exit q.root q e (i.repeat l q.root g))

theorem two_lengths {t' : ℕ} (h : Chain j r) (p : (s-1)^2+4^t*r*s=0)
    (i : Exit s x n) (f : Exit s x m) (g : Exit s x t') : n=m ∨ n=t' ∨ m=t' := by
  obtain ⟨a,u,q,e,w⟩ := i
  obtain ⟨b,y,v,i,k⟩ := f
  obtain ⟨c,d,o,l,a₀⟩ := g
  rcases q.choice v with b₀|b₀
  · subst b
    exact .inl (one_length h p q e i w k)
  rcases q.choice o with c₀|c₀
  · subst c
    exact .inr (.inl (one_length h p q e l w a₀))
  rw [c₀.trans b₀.symm] at l
  exact .inr (.inr (one_length h p v i l k a₀))

#print axioms recover_exit
#print axioms one_length
#print axioms two_lengths

end
end SigmaParula

/- Record integral coordinates of an affine run ending at minus one. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

def Code (a x : K) := ∃ c d : ℤ, x=(c:K)+(d:K)*a ∧ c%3=2

omit [CharZero K] in
lemma Code.left {c d : ℤ} (q : Branch a) (h : x=(c:K)+(d:K)*a) :
    -1-a*x=((-1+3*d:ℤ):K)+((-c-3*d:ℤ):K)*a := by
  unfold Branch at q
  rw [h]
  push_cast
  linear_combination -(d:K)*q

omit [CharZero K] in
lemma Code.right {c d : ℤ} (q : Branch a) (h : x=(c:K)+(d:K)*a) :
    -1-(3-a)*x=((-1-3*c-3*d:ℤ):K)+(c:K)*a := by
  unfold Branch at q
  rw [h]
  push_cast
  linear_combination (d:K)*q

omit [CharZero K] in
theorem Run.code (w : Run (-1) n x) (q : Branch a) : Code a x := by
  induction w with
  | nil => exact ⟨-1,0,by simp,by decide⟩
  | cons c p _ ih =>
    obtain ⟨u,v,h,_⟩ := ih
    rcases q.choice p with k|k
    · rw [k]
      exact ⟨_,_,Code.left q h,by omega⟩
    rw [k]
    exact ⟨_,_,Code.right q h,by omega⟩

lemma coordinate (q : Branch a) {c d f g : ℤ}
    (e : (c:K)+(d:K)*a=(f:K)+(g:K)*a) : d=g := by
  let h := c-f
  let l := d-g
  have w : (h:K)+(l:K)*a=0 := by
    unfold h l
    push_cast
    linear_combination e
  unfold Branch at q
  have b : (2*(h:K)+3*l)^2+3*l^2=0 := by
    linear_combination 4*((h:K)+3*l-l*a)*w + 4*(l:K)^2*q
  have v : (2*h+3*l)^2+3*l^2=0 := by exact_mod_cast b
  have u : l=0 := by nlinarith [sq_nonneg (2*h+3*l)]
  exact sub_eq_zero.mp u

#print axioms Code.left
#print axioms Code.right
#print axioms Run.code
#print axioms coordinate

end
end SigmaParula

/- The coefficient modulo three detects the first branch, so a run ending at minus one has unique length. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

lemma no_return (w : Run (-1) n x) (q : Branch a) : -1-a*x≠ -1 := by
  obtain ⟨u,v,d,h⟩ := w.code q
  intro e
  have k : -1=(↑(-1:ℤ):K)+((0:ℤ):K)*a := by simp
  have f := coordinate q (((Code.left q d).symm.trans e).trans k)
  omega

lemma same_branch (w : Run (-1) n x) (l : Run (-1) m y)
    (q : Branch a) (p : Branch b) (e : -1-a*x= -1-b*y) : x=y := by
  rcases q.choice p with v|v
  · rw [v] at e
    exact mul_left_cancel₀ q.nz (sub_right_inj.mp e)
  obtain ⟨u,d,i,g⟩ := w.code q
  obtain ⟨j,k,t,s⟩ := l.code q
  rw [v] at e
  have f := coordinate q (((Code.left q i).symm.trans e).trans (Code.right q t))
  omega

theorem Run.rigidity (w : Run (-1) n x) (l : Run (-1) m y) (e : x=y) : n=m := by
  induction w generalizing m y with
  | nil =>
    cases l with
    | nil => rfl
    | cons a p i => exact (no_return i p e.symm).elim
  | cons a q i ih =>
    cases l with
    | nil => exact (no_return i q e).elim
    | cons b p j =>
      exact congrArg (·+1) (ih j (same_branch i j q p e))

#print axioms no_return
#print axioms same_branch
#print axioms Run.rigidity

end
end SigmaParula

/- Each intervening gap, and also the first gap, reduces to a square test at a power of four. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

def FinitePowers (B : Type*) [Field B] : Prop :=
  ∀ a b : B, a≠0 → b≠0 → {t : ℕ | ∃ y : B, 1-a*4^t=b*y^2}.Finite

lemma Chain.nonzero (g : Chain n r) : r≠0 := by
  intro h
  have := (g.at_rat (a:=0) (by simpa using h)).2
  norm_num at this

lemma fourth (K : Type*) [Field K] (t : ℕ) : ((2:K)^t)^2=4^t := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem axis_gaps (h : FinitePowers K) (q : r≠0) :
    {t : ℕ | ∃ z : K, 4*z^2=4^t*r*(z^2+3)}.Finite := by
  have p : (4:K)≠0 := by norm_num
  refine (h (r/4) (3*r/4) (div_ne_zero q p)
    (div_ne_zero (mul_ne_zero (by norm_num) q) p)).subset ?_
  rintro t ⟨z,e⟩
  have b : z≠0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add] at e
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero t p) q) (by norm_num) e.symm
  refine ⟨2^t/z,?_⟩
  rw [div_pow,fourth]
  field_simp
  linear_combination e

theorem entry_gaps (h : FinitePowers K) (q : r≠0) :
    {t : ℕ | ∃ s : K, (s-1)^2+4^t*r*s=0}.Finite := by
  have p : (4:K)≠0 := by norm_num
  refine (h (r/4) (-1/(4*r)) (div_ne_zero q p)
    (div_ne_zero (by norm_num) (mul_ne_zero p q))).subset ?_
  rintro t ⟨s,e⟩
  refine ⟨(2*s+4^t*r-2)/2^t,?_⟩
  rw [div_pow,fourth]
  field_simp
  linear_combination 4*e

#print axioms Chain.nonzero
#print axioms fourth
#print axioms axis_gaps
#print axioms entry_gaps

end
end SigmaParula

/- Finiteness of each fibre in the spike and entry relations. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

theorem finite_bind {A B : Type*} {p : A → Prop} {q : A → B → Prop}
    (f : {a | p a}.Finite) (g : ∀ a, p a → {b | q a b}.Finite) :
    {b | ∃ a, p a ∧ q a b}.Finite := by
  refine (f.biUnion (t:=fun a => {b | q a b}) g).subset ?_
  rintro b ⟨a,h,d⟩
  exact Set.mem_biUnion h d

theorem small_set {B : Type*} {p : B → Prop}
    (e : ∀ x y z, p x → p y → p z → x=y ∨ x=z ∨ y=z) : {x | p x}.Finite := by
  by_cases h : {x | p x}.Subsingleton
  · exact h.finite
  obtain ⟨x,hx,y,hy,d⟩ := Set.not_subsingleton_iff.mp h
  refine ((Set.finite_insert (a:=x)).mpr (Set.finite_singleton y)).subset ?_
  intro z hz
  rcases (e x y z hx hy hz).resolve_left d with f|f
  · exact .inl f.symm
  exact .inr f.symm

theorem axes (r : K) (t : ℕ) : {z : K | 4*z^2=4^t*r*(z^2+3)}.Finite := by
  apply small_set
  intro x y z a b c
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_formula a).trans (sq_formula b).symm) with k|k
  · exact .inl k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_formula a).trans (sq_formula c).symm) with l|l
  · exact .inr (.inl l)
  exact .inr (.inr (neg_injective (k.symm.trans l)))

omit [CharZero K] in
lemma entry_pair (a : (x-1)^2+4^t*r*x=0) (b : (y-1)^2+4^t*r*y=0)
    (h : x≠y) : x+y+4^t*r-2=0 := by
  apply (mul_eq_zero.mp (show (x-y)*(x+y+4^t*r-2)=0 by linear_combination a-b)).resolve_left
  exact sub_ne_zero.mpr h

omit [CharZero K] in
theorem entries (r : K) (t : ℕ) : {s : K | (s-1)^2+4^t*r*s=0}.Finite := by
  apply small_set
  intro x y z a b c
  by_cases d : x=y
  · exact .inl d
  by_cases e : x=z
  · exact .inr (.inl e)
  right;right
  linear_combination (entry_pair a b d) - (entry_pair a c e)

#print axioms finite_bind
#print axioms small_set
#print axioms axes
#print axioms entry_pair
#print axioms entries

end
end SigmaParula

/- Elapsed distance between the first and last spike, retaining the neutral gaps. Descent preserves every gap. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

inductive Timed : ℕ → K → ℕ → Prop where
  | last : Timed 0 13 0
  | step {j d : ℕ} {r s : K} (q : Timed j r d) (t : ℕ) (z : K)
      (axis : 4*z^2=4^t*r*(z^2+3)) (input : s*den z=4*num z) :
      Timed (j+1) s (d+t+2)

omit [CharZero K] in
theorem Timed.chain (h : Timed n r m) : Chain n r := by
  induction h with
  | last => exact .last
  | step _ t z a b ih => exact .step ih t z a b

theorem Timed.descend {F : IntermediateField ℚ K} (h : Timed n r m) (p : r∈F) :
    Timed n (⟨r,p⟩ : F) m := by
  induction h with
  | last =>
    rw [show (⟨13,p⟩ : F) = 13 from F.val.injective (map_ofNat F.val 13).symm]
    exact .last
  | @step j d r s q t z a b ih =>
    obtain ⟨e,f⟩ := recover q.chain a b p
    refine .step (ih e) t (⟨z,f⟩:F) ?_ ?_
    · apply F.val.injective
      simp only [map_ofNat,map_add,map_mul,map_pow]
      exact a
    apply F.val.injective
    simp only [num,den,map_ofNat,map_add,map_sub,map_mul,map_pow]
    exact b

omit [CharZero K] in
lemma predecessor {d : ℕ} (h : Timed (n+1) s d) :
    ∃ y : K × ℕ, Timed n y.1 y.2 ∧ ∃ t : ℕ, ∃ z : K,
      4*z^2=4^t*y.1*(z^2+3) ∧ s*den z=4*num z ∧ d=y.2+t+2 := by
  cases h with
  | @step j l r v q t z a b => exact ⟨(r,l),q,t,z,a,b,rfl⟩

#print axioms Timed.chain
#print axioms Timed.descend
#print axioms predecessor

end
end SigmaParula

/- Simultaneous finiteness of initial parameters and elapsed times over a fixed number field, assuming the power test. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

theorem after (h : FinitePowers K) (q : r≠0) (d : ℕ) :
    {p : K × ℕ | ∃ t : ℕ, ∃ z : K,
      4*z^2=4^t*r*(z^2+3) ∧ p.1*den z=4*num z ∧ p.2=d+t+2}.Finite := by
  let g := fun t (p : K × ℕ) => ∃ z : K,
    4*z^2=4^t*r*(z^2+3) ∧ p.1*den z=4*num z ∧ p.2=d+t+2
  have f : ∀ t, {p | g t p}.Finite := by
    intro t
    refine finite_bind (axes r t) ?_
    intro z a
    apply Set.Subsingleton.finite
    rintro p ⟨b,c⟩ p' ⟨b',c'⟩
    exact Prod.ext (mul_right_cancel₀ (den_ne a b) (b.trans b'.symm)) (c.trans c'.symm)
  refine (finite_bind (q:=g) (axis_gaps h q) (fun t _ => f t)).subset ?_
  rintro p ⟨t,z,a,b,c⟩
  exact ⟨t,⟨z,a⟩,z,a,b,c⟩

theorem timed_finite (h : FinitePowers K) (n : ℕ) :
    {p : K × ℕ | Timed n p.1 p.2}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton ((13:K),0)).subset ?_
    rintro ⟨r,d⟩ a
    change Timed 0 r d at a
    cases a
    rfl
  | succ n ih =>
    refine (finite_bind (q:=fun y (p : K × ℕ) => ∃ t : ℕ, ∃ z : K,
      4*z^2=4^t*y.1*(z^2+3) ∧ p.1*den z=4*num z ∧ p.2=y.2+t+2)
      ih (fun y a => after h a.chain.nonzero y.2)).subset ?_
    exact fun _ a => predecessor a

theorem spectrum [FiniteDimensional ℚ K] (h : FinitePowers K) :
    {p : K × ℕ | ∃ n, Timed n p.1 p.2}.Finite := by
  refine (finite_bind (q:=fun n (p : K × ℕ) => Timed n p.1 p.2)
    (Set.finite_Iic (Module.finrank ℚ K)) (fun n _ => timed_finite h n)).subset ?_
  rintro p ⟨n,q⟩
  exact ⟨n,(Nat.lt_two_pow_self (n:=n)).le.trans q.chain.degree,q⟩

#print axioms after
#print axioms timed_finite
#print axioms spectrum

end
end SigmaParula

/- Prefixes starting at a regular exit or along the low part of a path. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

def Regular (s : K) (d : ℕ) := ∃ p : K × ℕ, (∃ n, Timed n p.1 p.2) ∧
  ∃ t : ℕ, (s-1)^2+4^t*p.1*s=0 ∧ d=p.2+t+1

def Low (x : K) (d : ℕ) := ∃ p : K × ℕ, (∃ n, Timed n p.1 p.2) ∧
  ∃ t : ℕ, x=4^t*p.1 ∧ d=p.2+t

theorem entry_times (h : FinitePowers K) (q : r≠0) (d : ℕ) :
    {p : K × ℕ | ∃ t : ℕ, (p.1-1)^2+4^t*r*p.1=0 ∧ p.2=d+t+1}.Finite := by
  let g := fun t (p : K × ℕ) => (p.1-1)^2+4^t*r*p.1=0 ∧ p.2=d+t+1
  have f : ∀ t, {p | g t p}.Finite := by
    intro t
    refine ((entries r t).image (fun s => (s,d+t+1))).subset ?_
    rintro ⟨s,l⟩ ⟨a,b⟩
    exact ⟨s,a,Prod.ext rfl b.symm⟩
  refine (finite_bind (q:=g) (entry_gaps h q) (fun t _ => f t)).subset ?_
  rintro p ⟨t,a,b⟩
  exact ⟨t,⟨p.1,a⟩,a,b⟩

theorem regular_finite [FiniteDimensional ℚ K] (h : FinitePowers K) :
    {p : K × ℕ | Regular p.1 p.2}.Finite := by
  unfold Regular
  refine finite_bind (spectrum h) ?_
  rintro p ⟨n,q⟩
  exact entry_times h q.chain.nonzero p.2

lemma gap_eq (q : r≠0) (a : x=4^t*r) (b : x=4^j*r) : t=j := by
  have e := mul_right_cancel₀ q (a.symm.trans b)
  apply (pow_right_strictMono₀ (by decide : (1:ℕ)<4)).injective
  exact_mod_cast e

theorem low_finite [FiniteDimensional ℚ K] (h : FinitePowers K) (x : K) :
    {d | Low x d}.Finite := by
  unfold Low
  refine finite_bind (spectrum h) ?_
  rintro p ⟨n,q⟩
  apply Set.Subsingleton.finite
  rintro d ⟨t,a,rfl⟩ e ⟨j,b,rfl⟩
  rw [gap_eq q.chain.nonzero a b]

#print axioms entry_times
#print axioms regular_finite
#print axioms gap_eq
#print axioms low_finite

end
end SigmaParula

/- Descent of both kinds of prefix, including their times, and membership in the initial field along an affine run. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}
variable {E : IntermediateField ℚ K}

theorem Regular.descend (g : Regular s m) (v : s∈E) : Regular (⟨s,v⟩:E) m := by
  obtain ⟨⟨r,d⟩,⟨n,q⟩,t,a,b⟩ := g
  have e : r∈E := enter_mem v a
  refine ⟨(⟨r,e⟩,d),⟨n,q.descend e⟩,t,?_,b⟩
  apply E.val.injective
  simp only [map_ofNat,map_pow,map_one,map_zero,map_sub,map_add,map_mul]
  exact a

theorem Low.descend (g : Low x m) (v : x∈E) : Low (⟨x,v⟩:E) m := by
  obtain ⟨⟨r,d⟩,⟨n,q⟩,t,a,b⟩ := g
  have p : (4:K)^t ≠0 := pow_ne_zero t (by norm_num)
  have e : r∈E := by
    rw [show r=x/4^t from (eq_div_iff p).mpr ((mul_comm _ _).trans a.symm)]
    exact div_mem v (pow_mem (by norm_num) _)
  refine ⟨(⟨r,e⟩,d),⟨n,q.descend e⟩,t,?_,b⟩
  apply E.val.injective
  simp only [map_ofNat,map_mul,map_pow]
  exact a

theorem Exit.mem (l : Exit s x n) (p : z^2+3=0) (c : z∈E) (v : x∈E) : s∈E := by
  have f : ℚ⟮z⟯ ≤ E := adjoin_simple_le_iff.mpr c
  obtain ⟨a,u,q,e,w⟩ := l
  obtain ⟨b,d,h,k,j,r⟩ := w.affine p
  have g : d≠0 := by
    intro i
    rw [i,zero_pow (by decide : 6≠0)] at r
    exact pow_ne_zero n (show (-27:K)≠0 by norm_num) r.symm
  have y : u=(x-b)/d := by
    rw [eq_div_iff g]
    linear_combination -j
  have t : u∈E := y ▸ div_mem (sub_mem v (f h)) (f k)
  have o : u≠0 := by intro i;rw [i] at e;norm_num at e
  rw [show s=(-1-u)/(u*a) by
    rw [eq_div_iff (mul_ne_zero o q.nz)]
    linear_combination e]
  exact div_mem (sub_mem (neg_mem (one_mem _)) t) (mul_mem t (f (q.mem p)))

#print axioms Regular.descend
#print axioms Low.descend
#print axioms Exit.mem

end
end SigmaParula

/- Initial values of all terminating prefixes are algebraic, without any finite-dimensionality assumption on the ambient field. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

theorem Chain.alg (q : Chain n r) : r∈algebraicClosure ℚ K := by
  have : FiniteDimensional ℚ ℚ⟮r⟯ := q.exact_degree.1
  exact le_algebraicClosure ℚ K ℚ⟮r⟯ (mem_adjoin_simple_self ℚ r)

theorem Low.alg (q : Low x m) : x∈algebraicClosure ℚ K := by
  obtain ⟨p,⟨n,c⟩,t,rfl,_⟩ := q
  exact mul_mem (pow_mem (by norm_num) _) c.chain.alg

theorem Regular.alg (q : Regular s m) : s∈algebraicClosure ℚ K := by
  obtain ⟨p,⟨n,c⟩,t,h,_⟩ := q
  have a : 4^t*p.1 ∈ algebraicClosure ℚ K := mul_mem (pow_mem (by norm_num) _) c.chain.alg
  have i : (2*s+4^t*p.1-2)^2=(4^t*p.1)^2-4*(4^t*p.1) := by linear_combination 4*h
  have b : 2*s+4^t*p.1-2 ∈ algebraicClosure ℚ K := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (by decide : 0<2)
    rw [i]
    exact mem_algebraicClosure_iff.mp (sub_mem (pow_mem a _) (mul_mem (by norm_num) a))
  rw [show s=((2*s+4^t*p.1-2)+2-4^t*p.1)/2 by ring]
  exact div_mem (sub_mem (add_mem b (by norm_num)) a) (by norm_num)

lemma root_alg (h : z^2+3=0) : ℚ⟮z⟯ ≤ algebraicClosure ℚ K := by
  have : FiniteDimensional ℚ ℚ⟮z⟯ := simple_finite h
  exact le_algebraicClosure ℚ K ℚ⟮z⟯

theorem Exit.alg (l : Exit s x n) (e : s∈algebraicClosure ℚ K) :
    x∈algebraicClosure ℚ K := by
  obtain ⟨a,u,q,h,w⟩ := l
  have c := root_alg q.root
  have k : 1+a*s≠0 := by intro f;rw [f] at h;norm_num at h
  have j : u∈algebraicClosure ℚ K := by
    rw [(eq_div_iff k).mpr h]
    exact div_mem (neg_mem (one_mem _)) (add_mem (one_mem _) (mul_mem (c (q.mem q.root)) e))
  obtain ⟨d,f,i,b,rfl,_⟩ := w.affine q.root
  exact add_mem (c i) (mul_mem (c b) j)

#print axioms Chain.alg
#print axioms Low.alg
#print axioms Regular.alg
#print axioms root_alg
#print axioms Exit.alg

end
end SigmaParula

/- The regular part of a high prefix lies in a fixed field chosen from the starting value and one square root of negative three. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}
variable {E : IntermediateField ℚ K}

def High (x : K) (d : ℕ) := ∃ s : K, ∃ k n : ℕ, Regular s k ∧ Exit s x n ∧ d=k+n+1

def Within (K : Type*) [Field K] [CharZero K] :=
  ∀ E : IntermediateField ℚ K, FiniteDimensional ℚ E → FinitePowers E

theorem Regular.lengths (g : Regular s j) (x : K) :
    {n | Exit s x n}.Finite := by
  obtain ⟨y,⟨m,w⟩,t,h,_⟩ := g
  exact small_set fun _ _ _ a b c => two_lengths w.chain h a b c

theorem High.field (g : High x m) :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ ∀ s n, Exit s x n → s∈E := by
  obtain ⟨s,k,n,l,w,_⟩ := g
  have e := (mem_algebraicClosure_iff.mp (w.alg l.alg)).isIntegral
  obtain ⟨a,u,q,_⟩ := w
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional e
  have h : (2*a-3)^2 ∈ ℚ⟮x⟯ := by
    rw [eq_neg_of_add_eq_zero_left q.root]
    exact neg_mem (by norm_num)
  obtain ⟨E,f,_,p,d⟩ := extend h
  exact ⟨E,f,fun _ _ v => v.mem q.root d (p (mem_adjoin_simple_self ℚ x))⟩

theorem restricted_regular [FiniteDimensional ℚ E] (p : FinitePowers E) :
    {v : K × ℕ | Regular v.1 v.2 ∧ v.1∈E}.Finite := by
  refine ((regular_finite p).image (fun w => ((w.1:K),w.2))).subset ?_
  rintro ⟨s,d⟩ ⟨g,i⟩
  exact ⟨(⟨s,i⟩,d),g.descend i,rfl⟩

theorem high_finite (h : Within K) (x : K) : {d | High x d}.Finite := by
  by_cases g : ∃ m, High x m
  · obtain ⟨m,w⟩ := g
    obtain ⟨F,l,c⟩ := w.field
    let v := fun p : K × ℕ => fun d : ℕ => ∃ n, Exit p.1 x n ∧ d=p.2+n+1
    have b : ∀ p : K × ℕ, Regular p.1 p.2 ∧ p.1∈F → {d | v p d}.Finite := by
      intro p d
      refine ((d.1.lengths x).image (fun n => p.2+n+1)).subset ?_
      rintro i ⟨n,t,e⟩
      exact ⟨n,t,e.symm⟩
    refine (finite_bind (q:=v) (restricted_regular (h F l)) b).subset ?_
    rintro d ⟨s,k,n,r,z,j⟩
    exact ⟨(s,k),⟨r,c s n z⟩,n,z,j⟩
  exact Set.finite_empty.subset fun n e => (g ⟨n,e⟩).elim

#print axioms Regular.lengths
#print axioms High.field
#print axioms restricted_regular
#print axioms high_finite

end
end SigmaParula

/- A common finiteness statement for all four starting conditions, for a fixed but arbitrary initial value. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

def Window (x : K) (n : ℕ) : Prop :=
  High x n ∨ Regular x n ∨ Low x n ∨ Run (-1) n x

theorem low_times (p : Within K) (x : K) : {n | Low x n}.Finite := by
  by_cases a : ∃ n, Low x n
  · obtain ⟨n,b⟩ := a
    have i := (mem_algebraicClosure_iff.mp b.alg).isIntegral
    have f : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional i
    have e := mem_adjoin_simple_self ℚ x
    exact (low_finite (p ℚ⟮x⟯ f) (⟨x,e⟩:ℚ⟮x⟯)).subset (fun _ q => Low.descend q e)
  exact Set.finite_empty.subset fun n e => (a ⟨n,e⟩).elim

theorem regular_times (p : Within K) (x : K) : {n | Regular x n}.Finite := by
  by_cases a : ∃ n, Regular x n
  · obtain ⟨n,b⟩ := a
    have i := (mem_algebraicClosure_iff.mp b.alg).isIntegral
    have f : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional i
    exact ((restricted_regular (p ℚ⟮x⟯ f)).image Prod.snd).subset
      fun d q => ⟨(x,d),⟨q,mem_adjoin_simple_self ℚ x⟩,rfl⟩
  exact Set.finite_empty.subset fun n e => (a ⟨n,e⟩).elim

theorem window_finite (p : Within K) (x : K) : {n | Window x n}.Finite := by
  have f : {n | Run (-1) n x}.Subsingleton :=
    fun _ h _ j => Run.rigidity h j rfl
  exact (high_finite p x).union ((regular_times p x).union ((low_times p x).union f.finite))

#print axioms low_times
#print axioms regular_times
#print axioms window_finite

end
end SigmaParula

/- Functoriality of elapsed time under embeddings of fields. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K L : Type*} [Field K] [Field L]
variable {x y z a b c r s u : K} {n m t j : ℕ}

theorem Timed.map (q : Timed n r m) (f : K →+* L) : Timed n (f r) m := by
  induction q with
  | last => simpa [map_ofNat] using (Timed.last (K:=L))
  | step _ t z a b ih =>
    exact .step ih t (f z) (by simpa [map_ofNat] using congrArg f a)
      (by simpa [num,den,map_ofNat] using congrArg f b)

theorem Regular.map (q : Regular s m) (f : K →+* L) : Regular (f s) m := by
  obtain ⟨p,⟨n,c⟩,t,h,w⟩ := q
  exact ⟨(f p.1,p.2),⟨n,c.map f⟩,t,by simpa [map_ofNat] using congrArg f h,w⟩

theorem Low.map (q : Low x m) (f : K →+* L) : Low (f x) m := by
  obtain ⟨p,⟨n,c⟩,t,h,w⟩ := q
  exact ⟨(f p.1,p.2),⟨n,c.map f⟩,t,by simpa [map_ofNat] using congrArg f h,w⟩

theorem Run.map (q : Run u n x) (f : K →+* L) : Run (f u) n (f x) := by
  induction q with
  | nil => exact .nil
  | cons a e w ih =>
    unfold Branch at e
    rw [map_sub,map_neg,map_one,map_mul]
    exact .cons (f a) (by simpa [Branch,map_ofNat] using congrArg f e) ih

theorem Exit.map (q : Exit s x m) (f : K →+* L) : Exit (f s) (f x) m := by
  obtain ⟨a,u,c,e,w⟩ := q
  unfold Branch at c
  exact ⟨f a,f u,by simpa [Branch,map_ofNat] using congrArg f c,
    by simpa using congrArg f e,w.map f⟩

theorem Window.map (q : Window x m) (f : K →+* L) : Window (f x) m := by
  rcases q with ⟨s,k,n,g,e,i⟩|g|g|g
  · exact .inl ⟨f s,k,n,g.map f,e.map f,i⟩
  · exact .inr (.inl (g.map f))
  · exact .inr (.inr (.inl (g.map f)))
  exact .inr (.inr (.inr (by simpa using g.map f)))

#print axioms Timed.map
#print axioms Regular.map
#print axioms Low.map
#print axioms Run.map
#print axioms Exit.map
#print axioms Window.map

end
end SigmaParula

/- The full window, including its affine choices, descends to the relative algebraic closure. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

local notation "B" => algebraicClosure ℚ K

theorem Branch.restrict (g : Branch a) : ∃ b : B, (B).val b=a ∧ Branch b := by
  refine ⟨⟨a,root_alg g.root (g.mem g.root)⟩,rfl,?_⟩
  unfold Branch
  apply (B).val.injective
  simp only [map_pow,map_ofNat,map_add,map_sub,map_mul,map_zero]
  exact g

theorem Run.restrict (q : Run u n x) (v : B) (e : (B).val v=u) :
    ∃ y : B, (B).val y=x ∧ Run v n y := by
  induction q with
  | nil => exact ⟨v,e,.nil⟩
  | cons a h _ ih =>
    obtain ⟨b,i,c⟩ := h.restrict
    obtain ⟨y,t,w⟩ := ih
    exact ⟨-1-b*y,by rw [map_sub,map_neg,map_one,map_mul,i,t],.cons b c w⟩

theorem Exit.restrict (q : Exit s x n) (v : B) (e : (B).val v=s) :
    ∃ y : B, (B).val y=x ∧ Exit v y n := by
  obtain ⟨a,u,p,c,g⟩ := q
  obtain ⟨b,f,d⟩ := p.restrict
  have i : 1+a*s≠0 := by intro j;rw [j] at c;norm_num at c
  let w : B := -1/(1+b*v)
  have t : (B).val w=u := by
    unfold w
    rw [map_div₀,map_neg,map_one,map_add,map_mul,f,e]
    exact ((eq_div_iff i).mpr c).symm
  obtain ⟨y,r,l⟩ := g.restrict w t
  refine ⟨y,r,b,w,d,?_,l⟩
  apply (B).val.injective
  rw [map_mul,map_add,map_mul,map_neg,map_one]
  rw [← t,← f,← e] at c
  exact c

theorem Window.restrict (q : Window x n) : ∃ y : B, (B).val y=x ∧ Window y n := by
  rcases q with ⟨s,k,j,g,e,i⟩|g|g|g
  · let v : B := ⟨s,g.alg⟩
    obtain ⟨y,t,w⟩ := e.restrict v rfl
    exact ⟨y,t,.inl ⟨v,k,j,g.descend g.alg,w,i⟩⟩
  · exact ⟨⟨x,g.alg⟩,rfl,.inr (.inl (g.descend g.alg))⟩
  · exact ⟨⟨x,g.alg⟩,rfl,.inr (.inr (.inl (g.descend g.alg)))⟩
  obtain ⟨y,t,w⟩ := g.restrict (-1) (by rw [map_neg,map_one])
  exact ⟨y,t,.inr (.inr (.inr w))⟩

#print axioms Branch.restrict
#print axioms Run.restrict
#print axioms Exit.restrict
#print axioms Window.restrict

end
end SigmaParula

/- For a fixed nonzero rational polynomial the time bound for every root is independent of the ambient characteristic-zero field. -/

namespace SigmaParula
noncomputable section
open IntermediateField
variable {K : Type*} [Field K] [CharZero K]
variable {x y z a b c r s u : K} {n m t j : ℕ}

abbrev Base := AlgebraicClosure ℚ

theorem roots_finite {P : Polynomial ℚ} (p : P≠0) :
    {x : K | Polynomial.aeval x P=0}.Finite := by
  classical
  refine (P.aroots K).toFinset.finite_toSet.subset ?_
  intro x e
  exact Multiset.mem_toFinset.mpr (Polynomial.mem_aroots'.mpr ⟨Polynomial.map_ne_zero p,e⟩)

theorem Window.transfer (g : Window x n) {P : Polynomial ℚ} (p : Polynomial.aeval x P=0) :
    ∃ y : Base, Polynomial.aeval y P=0 ∧ Window y n := by
  obtain ⟨u,rfl,e⟩ := g.restrict
  let w := algebraicClosure ℚ K
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := algebraicClosure.isAlgebraic ℚ K
  let f : (algebraicClosure ℚ K) →ₐ[ℚ] Base := IsAlgClosed.lift
  have z : Polynomial.aeval u P=0 := by
    apply w.val.injective
    rw [Polynomial.aeval_algHom_apply] at p
    exact p.trans (map_zero _).symm
  exact ⟨f u,by rw [Polynomial.aeval_algHom_apply,z,map_zero],e.map f.toRingHom⟩

theorem uniform (h : Within Base) {P : Polynomial ℚ} (p : P≠0) :
    ∃ M : ℕ, ∀ (F : Type*) [Field F] [CharZero F] (x : F) (n : ℕ),
      Polynomial.aeval x P=0 → Window x n → n≤ M := by
  obtain ⟨M,v⟩ := (finite_bind (q:=fun x : Base => fun n => Window x n)
    (roots_finite p) (fun x _ => window_finite h x)).exists_le
  exact ⟨M,fun _ _ _ _ n a b => v n (b.transfer a)⟩

#print axioms roots_finite
#print axioms Window.transfer
#print axioms uniform

end
end SigmaParula
