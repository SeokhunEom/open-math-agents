import Mathlib

/-! Differentiation, trace approximation and separation of coprime factors on a curve. -/

/-! Vanishing of every positive power sum in characteristic zero detects a zero tuple. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
open Finset
variable {R ι : Type} [CommRing R] [IsDomain R] [CharZero R] [Fintype ι]

omit [IsDomain R] [CharZero R] in
lemma extend (f : ι → R) (h : ∀ n : ℕ,(∑ i,f i^(n+1))=0)
    (s : Finset R) (n : ℕ) :
    (∑ i,f i^(n+1)*∏ z∈s,(f i-z))=0 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [h]
  | @insert a s k ih =>
    simp only [prod_insert k]
    have e (i : ι) : f i^(n+1)*((f i-a)*∏ z∈s,(f i-z))=
        f i^(n+1+1)*(∏ z∈s,(f i-z))-a*(f i^(n+1)*∏ z∈s,(f i-z)) := by
      rw [pow_succ _ (n+1)]
      ring
    simp only [e,sum_sub_distrib,←mul_sum,ih,mul_zero,sub_zero]

lemma moments (f : ι → R) (h : ∀ n : ℕ,(∑ i,f i^(n+1))=0)
    (i : ι) : f i=0 := by
  let s := (univ.image f).erase (f i)
  let t := univ.filter (fun j => f j=f i)
  have a : 0< t.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩
  have v : ∏ z∈s,(f i-z)≠0 := prod_ne_zero_iff.mpr fun z hz =>
    sub_ne_zero.mpr (ne_of_mem_erase hz).symm
  have e := extend f h s 0
  have b : (∑ j∈t, f i^((0:ℕ)+1)*∏ z∈s,(f i-z))=0 := by
    refine Eq.trans ?_ e
    refine Eq.trans (sum_congr (s₂:=t) rfl
      (g:=fun j => f j^((0:ℕ)+1)*∏ z∈s,(f j-z)) ?_) ?_
    · intro j hj
      rw [(mem_filter.mp hj).2]
    apply sum_subset (subset_univ t)
    intro j hj m
    have y : f j∈s := mem_erase.mpr ⟨fun z => m (mem_filter.mpr ⟨hj,z⟩),mem_image_of_mem f hj⟩
    rw [prod_eq_zero y (sub_self _),mul_zero]
  rw [sum_const,nsmul_eq_mul,zero_add,pow_one] at b
  exact (mul_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (Nat.cast_ne_zero.mpr a.ne'))).resolve_right v

#print axioms extend
#print axioms moments
end
end SigmaLarch

/-! Integral conjugates whose positive power sums lie in a prime all vanish there. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
open Finset
variable {B E ι : Type} [CommRing B] [Algebra ℚ B] [Field E] [Algebra B E] [Fintype ι]

lemma reduce (P : Ideal B) [P.IsPrime] (j : Function.Injective (algebraMap B E)) {x : B}
    (f : ι → E) (i : ι) (e : f i=algebraMap B E x)
    (g : ∀ j,IsIntegral B (f j))
    (t : ∀ n : ℕ,∃ b∈P,(∑ a,f a^(n+1))=algebraMap B E b) : x∈P := by
  let C := integralClosure B E
  let v : ι → C := fun a => ⟨f a,g a⟩
  have w : RingHom.ker (algebraMap B C)≤ P := by
    intro z k
    have r : algebraMap B C z=0 := k
    have m : algebraMap B E z=0 := congrArg Subtype.val r
    rw [show z=0 from j (m.trans (map_zero _).symm)]
    exact zero_mem _
  obtain ⟨Q,_,u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P w
  let κ := Ideal.Quotient.mk Q
  let _ : Algebra ℚ (C ⧸ Q) := (κ.comp ((algebraMap B C).comp (algebraMap ℚ B))).toAlgebra
  let _ : CharZero (C ⧸ Q) := charZero_of_injective_ringHom
    (algebraMap ℚ (C ⧸ Q)).injective
  have a : ∀ n : ℕ,(∑ j,κ (v j)^(n+1))=0 := by
    intro n
    obtain ⟨b,h,r⟩ := t n
    have d : (∑ j,v j^(n+1))=algebraMap B C b := by
      apply Subtype.ext
      change C.val (∑ j,v j^(n+1))=_
      rw [map_sum]
      simp only [map_pow]
      exact r
    simp only [←map_pow,←map_sum,d]
    have u' : Ideal.under B Q=P := u
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.mem_under _ _).mp (by rw [u']; exact h))
  have z := moments (fun j => κ (v j)) a i
  change κ (v i)=0 at z
  rw [show v i=algebraMap B C x from Subtype.ext e] at z
  rw [←u,Ideal.mem_under]
  exact Ideal.Quotient.eq_zero_iff_mem.mp z

#print axioms reduce
end
end SigmaLarch

/-! Clear one base factor in the trace of every positive power of a dual element. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
open Finset
variable {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra A K] [Algebra A L] [Algebra K L] [Algebra B L]
  [IsScalarTower A K L] [IsScalarTower A B L]
variable {p : A} {x b : B} {z : L}
local notation "ι" => algebraMap B L
local notation "ρ" => algebraMap A B
local notation "ι₀" => algebraMap A K

def Dual (A B K : Type) [CommRing A] [CommRing B] [Field K]
    [Algebra A K] [Algebra B L] [Algebra K L] (z : L) :=
  ∀ t : B,∃ r : A,Algebra.trace K L (z*algebraMap B L t)=algebraMap A K r

lemma moment (h : Dual A B K z) (e : ι x=ι (ρ p)*z*ι b) (n : ℕ) :
    ∃ r : A,Algebra.trace K L (ι x^(n+1))=ι₀ (p*r) := by
  obtain ⟨r,g⟩ := h (b*x^n)
  have u : ι x^(n+1)=(ι₀ p) • (z*ι (b*x^n)) := by
    rw [Algebra.smul_def,map_mul,map_pow,
      ← IsScalarTower.algebraMap_apply A K L,IsScalarTower.algebraMap_apply A B L,
      pow_succ',←mul_assoc,←mul_assoc,e.symm]
  exact ⟨r,by rw [u,map_smul,g,map_mul,smul_eq_mul]⟩

#print axioms Dual
#print axioms moment
end
end SigmaLarch

/-! At a prime over p a denominator-cleared element pzb must be in the prime. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
open Finset
variable {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra A K] [Algebra A L] [Algebra K L] [Algebra B L]
  [IsScalarTower A K L] [IsScalarTower A B L]
variable {p : A} {x b : B} {z : L}
local notation "ι" => algebraMap B L
local notation "ρ" => algebraMap A B
local notation "ι₀" => algebraMap A K

lemma radical [Algebra ℚ B] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (i : Function.Injective (algebraMap B L)) (u : IsIntegral A (ι x))
    (P : Ideal B) [P.IsPrime] (e : ρ p∈P)
    (h : Dual A B K z) (j : ι x=ι (ρ p)*z*ι b) : x∈P := by
  let E := AlgebraicClosure L
  have g (c : A) : algebraMap A E c=algebraMap B E (ρ c) := by
    rw [IsScalarTower.algebraMap_apply A K E,IsScalarTower.algebraMap_apply B L E,
      ←IsScalarTower.algebraMap_apply A B L,IsScalarTower.algebraMap_apply A K L,
      IsScalarTower.algebraMap_apply K L E]
  refine reduce P ((algebraMap L E).injective.comp i)
    (fun σ : L →ₐ[K] E => σ (ι x)) (IsScalarTower.toAlgHom K L E) rfl
    (fun σ => (u.map σ).tower_top) ?_
  intro n
  obtain ⟨r,a⟩ := moment h j n
  refine ⟨ρ (p*r),by rw [map_mul];exact Ideal.mul_mem_right _ _ e,?_⟩
  rw [←g,IsScalarTower.algebraMap_apply A K E,←a,trace_eq_sum_embeddings]
  simp only [map_pow]

#print axioms radical
end
end SigmaLarch

/-! Compare two orders locally, then clear a denominator outside the prime ideal. -/

namespace SigmaLarch
noncomputable section
open scoped Classical nonZeroDivisors
open IsDiscreteValuationRing
variable {B L : Type} [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
variable {P : Ideal B} [P.IsPrime] {x y t r c : B} {v : L}
local notation "O" => Localization.AtPrime P
local notation "ρ" => algebraMap B O
local notation "ι" => algebraMap B L

lemma clear (h : ρ x∣ρ y) : ∃ s∉P,∃ t : B,y*s=x*t := by
  obtain ⟨z,f⟩ := h
  obtain ⟨⟨t,s⟩,e⟩ := IsLocalization.surj P.primeCompl z
  refine ⟨s,s.property,t,?_⟩
  apply IsLocalization.injective O P.primeCompl_le_nonZeroDivisors
  change z*ρ s=ρ t at e
  rw [map_mul,map_mul,f,mul_assoc,e]

lemma compare {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (x y : R) : x∣y ∨ y∣x := by
  by_cases a : x=0
  · rw [a];exact .inr (dvd_zero _)
  by_cases b : y=0
  · rw [b];exact .inl (dvd_zero _)
  obtain ⟨π,p⟩ := exists_irreducible R
  obtain ⟨m,g⟩ := associated_pow_irreducible a p
  obtain ⟨n,h⟩ := associated_pow_irreducible b p
  rcases le_total m n with v|v
  · exact .inl (g.dvd.trans ((pow_dvd_pow _ v).trans h.symm.dvd))
  exact .inr (h.dvd.trans ((pow_dvd_pow _ v).trans g.symm.dvd))

#print axioms clear
#print axioms compare
end
end SigmaLarch

/-! If every integral multiple is in the prime, the fraction vanishes in the local ring. -/

namespace SigmaLarch
noncomputable section
open scoped Classical nonZeroDivisors
open IsDiscreteValuationRing
variable {B L : Type} [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
variable {P : Ideal B} [P.IsPrime] {x y t r c : B} {v : L}
local notation "O" => Localization.AtPrime P
local notation "ρ" => algebraMap B O
local notation "ι" => algebraMap B L

lemma away [IsDiscreteValuationRing O] (h : ∀ x t : B,ι x=v*ι t → x∈P) :
    ∃ s∉P,∃ x∈P,ι x=v*ι s := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective B v
  have d : ι b≠0 := fun g => nonZeroDivisors.ne_zero hb
    (IsFractionRing.injective B L (g.trans (map_zero _).symm))
  rw [div_eq_iff d] at e
  rcases compare (ρ b) (ρ a) with g|g
  · obtain ⟨s,u,t,r⟩ := clear g
    have c : ι t=v*ι s := by
      apply mul_left_cancel₀ d
      rw [←map_mul,←r,map_mul,e]
      ring
    exact ⟨s,u,t,h _ _ c,c⟩
  obtain ⟨s,u,t,r⟩ := clear g
  apply (u (h s t ?_)).elim
  apply mul_left_cancel₀ d
  rw [←map_mul,r,map_mul,e]
  ring

#print axioms away
end
end SigmaLarch

/-! Choose an integral local parameter and extract its precise exponent in a nonzero element. -/

namespace SigmaLarch
noncomputable section
open scoped Classical nonZeroDivisors
open IsDiscreteValuationRing
variable {B L : Type} [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
variable {P : Ideal B} [P.IsPrime] {x y t r c : B} {v : L}
local notation "O" => Localization.AtPrime P
local notation "ρ" => algebraMap B O
local notation "ι" => algebraMap B L

lemma pick [IsDiscreteValuationRing O] : ∃ t : B,Irreducible (ρ t) := by
  obtain ⟨π,p⟩ := exists_irreducible O
  obtain ⟨⟨t,s⟩,e⟩ := IsLocalization.surj P.primeCompl π
  obtain ⟨u,k⟩ := IsLocalization.map_units O s
  have g : Associated π (ρ t) := ⟨u,by rw [k];exact e⟩
  exact ⟨t,g.irreducible p⟩

omit [IsDomain B] in
lemma outside (s : B) : s∉P ↔ IsUnit (ρ s) := by
  rw [←IsLocalization.AtPrime.to_map_mem_maximal_iff O P s,
    IsLocalRing.notMem_maximalIdeal]

lemma shape [IsDiscreteValuationRing O] (m : Irreducible (ρ t)) (h : x≠0) :
    ∃ n : ℕ,∃ c∉P,∃ b∉P,x*c=t^n*b := by
  have k : ρ x≠0 := fun w => h (IsLocalization.injective O P.primeCompl_le_nonZeroDivisors
    (w.trans (map_zero _).symm))
  obtain ⟨n,g⟩ := associated_pow_irreducible k m
  obtain ⟨u,e⟩ := g.symm
  obtain ⟨⟨b,c⟩,w⟩ := IsLocalization.surj P.primeCompl (u:O)
  change (u:O)*ρ c=ρ b at w
  refine ⟨n,c,c.property,b,(outside _).mpr ?_,?_⟩
  · rw [←w]
    exact u.isUnit.mul (IsLocalization.map_units O c)
  apply IsLocalization.injective O P.primeCompl_le_nonZeroDivisors
  rw [map_mul,map_mul,map_pow,←e,mul_assoc,w]

#print axioms pick
#print axioms outside
#print axioms shape
end
end SigmaLarch

/-! One local parameter clears the pole of a trace dual element above p. -/

namespace SigmaLarch
noncomputable section
open scoped Classical nonZeroDivisors
open IsDiscreteValuationRing
variable {B L : Type} [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
variable {P : Ideal B} [P.IsPrime] {x y t r c : B} {v : L}
local notation "O" => Localization.AtPrime P
local notation "ρ" => algebraMap B O
local notation "ι" => algebraMap B L

def Witness (P : Ideal B) (p : B) (z : L) :=
  ∃ t : B,t≠0 ∧ ∃ n : ℕ,∃ c∉P,∃ b∉P,p*c=t^n*b ∧
    ∃ d∉P,∃ w : B,ι p*z*ι d=ι t*ι w

lemma witness [IsDiscreteValuationRing O] {p : B} {z : L}
    (h : p≠0) (j : ∀ x t : B,ι x=ι p*z*ι t → x∈P) :
    Witness P p z := by
  obtain ⟨t,m⟩ := pick (P:=P)
  obtain ⟨n,c,u,b,k,e⟩ := shape m h
  obtain ⟨s,v,x,hx,l⟩ := away j
  have g := (IsLocalization.AtPrime.to_map_mem_maximal_iff O P x).mpr hx
  rw [(irreducible_iff_uniformizer _).mp m,Ideal.mem_span_singleton] at g
  obtain ⟨a,o,w,f⟩ := clear g
  refine ⟨t,fun q => m.ne_zero (by rw [q,map_zero]),n,c,u,b,k,e,s*a,
    (Ideal.IsPrime.mul_notMem inferInstance v o),w,?_⟩
  rw [map_mul,←mul_assoc,←l,←map_mul,f,map_mul]

#print axioms Witness
#print axioms witness
end
end SigmaLarch

/-! The local parameter cancels after logarithmic differentiation and multiplication by a trace dual element. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
variable {L : Type} [Field L] [Algebra ℚ L]
variable {a b c d p t w z : L} {n : ℕ} (D : Derivation ℚ L L)

lemma power (n : ℕ) (t : L) : t*D (t^n)=n*t^n*D t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
    linear_combination t*ih

lemma logarithmic (e : p*c=t^n*b) :
    t*b*(c*D p+p*D c)=p*c*(t*D b+n*b*D t) := by
  have h := congrArg D e
  rw [D.leibniz,D.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  rw [add_comm (c*D p),h,e]
  linear_combination b^2*power D n t

lemma scaled (e : p*c=t^n*b) (g : p*z*d=t*w) (m : t≠0) :
    d*b*c*(D p*z)= (n*w*b*c)*D t+(t*w*c)*D b-(t*w*b)*D c := by
  apply mul_left_cancel₀ m
  linear_combination z*d*logarithmic D e+(c*(t*D b+n*b*D t)-t*b*D c)*g

#print axioms power
#print axioms logarithmic
#print axioms scaled
end
end SigmaLarch

/-! Every finite place admits a multiplier outside its prime clearing the differential. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
variable {B L : Type} [CommRing B] [Field L] [Algebra B L] [Algebra ℚ L]
variable {p r : B} {P : Ideal B} [P.IsPrime] {z : L}
variable {S : Submodule B L} {D : Derivation ℚ L L}
local notation "ι" => algebraMap B L

lemma Witness.enough [IsFractionRing B L] (g : Witness P p z)
    (h : ∀ b : B,D (ι b)∈S) :
    ∃ c∉P,ι c*(D (ι p)*z)∈S := by
  obtain ⟨t,t₀,n,c,u,b,k,e,d,w,y,f⟩ := g
  have m : ι t≠0 := fun l => t₀ (IsFractionRing.injective B L (l.trans (map_zero _).symm))
  have v : ι p*ι c=ι t^n*ι b := by rw [←map_pow,←map_mul,←map_mul,e]
  have i : P.IsPrime := inferInstance
  refine ⟨d*b*c,i.mul_notMem (i.mul_notMem w k) u,?_⟩
  rw [map_mul,map_mul,scaled D v f m]
  have a := S.smul_mem ((n:B)*y*b*c) (h t)
  have l := S.smul_mem (t*y*c) (h b)
  have j := S.smul_mem (t*y*b) (h c)
  simpa only [Algebra.smul_def,map_mul,map_natCast] using S.sub_mem (S.add_mem a l) j

#print axioms Witness.enough
end
end SigmaLarch

/-! An element in the localized module at every maximal ideal belongs to the module. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
variable {B L : Type} [CommRing B] [Field L] [Algebra B L]
variable {p r : B} {P : Ideal B} [P.IsPrime] {z : L}
variable {S : Submodule B L}
local notation "ι" => algebraMap B L

lemma local_global
    (g : ∀ P : Ideal B,P.IsMaximal → ∃ c∉P,ι c*z∈S) : z∈S := by
  let J : Ideal B := S.comap (LinearMap.toSpanSingleton B L z)
  by_contra n
  have h : J≠⊤ := by
    apply (Ideal.ne_top_iff_one _).mpr
    intro h
    exact n (by simpa only [J,Submodule.mem_comap,LinearMap.toSpanSingleton_apply,
      one_smul] using h)
  obtain ⟨P,k,w⟩ := Ideal.exists_le_maximal J h
  obtain ⟨a,d,t⟩ := g P k
  exact d (w (show a∈J by
    simpa only [J,Submodule.mem_comap,LinearMap.toSpanSingleton_apply,Algebra.smul_def] using t))

#print axioms local_global
end
end SigmaLarch

/-! The span of regular derivatives contains every trace dual element over a smooth base. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
open Finset
variable {A B K L : Type} [CommRing A] [CommRing B] [IsDedekindDomain B] [Field K] [Field L]
  [Algebra A B] [Algebra A K] [Algebra A L] [Algebra K L] [Algebra B L]
  [IsScalarTower A K L] [IsScalarTower A B L]
variable [Algebra ℚ B] [Algebra ℚ L] [IsFractionRing B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {p : A} {x b : B} {z : L}
local notation "ι" => algebraMap B L
local notation "ρ" => algebraMap A B
local notation "ι₀" => algebraMap A K

theorem dual_mem (h : Dual A B K z) (u : ∀ b : B,IsIntegral A (ι b))
    {D : Derivation ℚ L L} (g : ∀ P : Ideal B,P.IsMaximal →
      ∃ p : A,ρ p∈P ∧ ∃ r∉P,D (ι (ρ p))=ι r)
    {S : Submodule B L} (m : ∀ b : B,D (ι b)∈S) : z∈S := by
  apply local_global
  intro P k
  obtain ⟨p,e,r,v,d⟩ := g P k
  have q : ρ p≠0 := by
    intro w
    rw [w,map_zero,map_zero] at d
    have f : r=0 := IsFractionRing.injective B L (d.symm.trans (map_zero _).symm)
    exact v (f.symm ▸ zero_mem P)
  have n : P≠⊥ := fun a => q (by simpa only [a,Submodule.mem_bot] using e)
  let _ := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B n
    (Localization.AtPrime P)
  have l := witness (P:=P) (z:=z) q fun x _ j =>
    radical (IsFractionRing.injective B L) (u x) P e h j
  obtain ⟨c,o,t⟩ := l.enough m
  refine ⟨c*r,k.isPrime.mul_notMem o v,?_⟩
  rw [map_mul,mul_assoc,←d]
  exact t

#print axioms dual_mem
end
end SigmaLarch

/-! Every finite point on the characteristic zero line admits a local equation with unit derivative. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
open Polynomial
variable {F B K L : Type} [Field F] [CharZero F] [CommRing B] [Algebra F[X] B]

lemma simple (I : Ideal F[X]) (h : I.IsMaximal) :
    ∃ p∈I,derivative p∉I := by
  have g : I≠⊥ := by
    rintro rfl
    exact Polynomial.not_isField F (Ring.isField_iff_maximal_bot.mpr h)
  have w : ∃ p : F[X],p∈I ∧ p≠0 := by
    by_contra! e
    exact g (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot _).mpr (e x hx))
  obtain ⟨p,⟨k,n⟩,v⟩ := exists_minimalFor_of_wellFoundedLT
    (fun p => p∈I ∧ p≠(0:F[X])) natDegree w
  have d : derivative p≠0 := by
    intro e
    have r := eq_C_of_derivative_eq_zero e
    have a : p.coeff 0≠0 := fun s => n (by rw [r,s,map_zero])
    exact h.ne_top (I.eq_top_of_isUnit_mem k (r.symm ▸ (isUnit_iff_ne_zero.mpr a).map C))
  have f := natDegree_derivative_lt (mt derivative_eq_zero.mpr d)
  exact ⟨p,k,fun y => f.not_ge (v ⟨y,d⟩ f.le)⟩

#print axioms simple
end
end SigmaLarch

/-! Over a polynomial base, the trace dual lies in the span of the derivatives of integral elements. -/

namespace SigmaLarch
noncomputable section
open scoped Classical
open Polynomial
variable {F B K L : Type} [Field F] [CharZero F] [CommRing B] [Algebra F[X] B]
variable [Field K] [Field L] [Algebra F[X] K] [Algebra F[X] L]
  [Algebra K L] [Algebra B L] [IsScalarTower F[X] K L] [IsScalarTower F[X] B L]
  [IsDedekindDomain B] [Algebra.IsIntegral F[X] B] [Algebra ℚ B] [Algebra ℚ L]
  [IsFractionRing B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {z : L} {D : Derivation ℚ L L} {S : Submodule B L}

theorem different (h : Dual F[X] B K z)
    (q : ∀ f : F[X],D (algebraMap F[X] L f)=algebraMap F[X] L (derivative f))
    (m : ∀ b : B,D (algebraMap B L b)∈S) : z∈S := by
  apply dual_mem h _ _ m
  · intro b
    exact (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom F[X] B L)
  intro P i
  obtain ⟨p,e,v⟩ := simple _ (Ideal.IsMaximal.under F[X] P)
  refine ⟨p,e,algebraMap F[X] B (derivative p),v,?_⟩
  rw [←IsScalarTower.algebraMap_apply F[X] B L,q,←IsScalarTower.algebraMap_apply F[X] B L]

#print axioms different
end
end SigmaLarch

/-! An integral shear of the primal vectors gives an opposite shear of the trace coordinates. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
variable {b z : ι → L} {t : ι → K}
local notation "T" => Algebra.trace K L
local notation "ι₀" => algebraMap K L

def Reads (K : Type) [Field K] [Algebra K L] (b z : ι → L) :=
  ∀ x : L, (∑ i, Algebra.trace K L (z i*x) • b i)=x

def adjust (z : ι → L) (t : ι → K) (j : ι) := fun i => z i+t i • z j

omit [Fintype ι] in
lemma adjust_apply (j i : ι) (x : L) :
    T (adjust z t j i*x)=T (z i*x)+t i*T (z j*x) := by
  rw [adjust,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]

lemma replace (g : Reads K b z) {j : ι} {y : L} (h : t j=0)
    (e : y=b j-∑ i,t i • b i) : Reads K (Function.update b j y) (adjust z t j) := by
  intro x
  have a (i : ι) :
      T (adjust z t j i*x) • Function.update b j y i =
        T (z i*x) • b i+T (z j*x) • (t i • b i) -
          if i=j then T (z j*x) • (∑ k,t k • b k) else 0 := by
    rw [adjust_apply]
    by_cases k : i=j
    · subst i
      simp [h,e,smul_sub]
    simp only [Function.update_of_ne k,k,↓reduceIte,sub_zero,add_smul,smul_smul,
      mul_comm (t i)]
  simp only [a,sum_sub_distrib,sum_add_distrib,←Finset.smul_sum,sum_ite_eq',
    mem_univ,ite_true,add_sub_cancel_right]
  exact g x

#print axioms Reads
#print axioms adjust_apply
#print axioms replace
end
end SigmaLinden

/-! The same integral scalars preserve the trace dual under every change of coordinates. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
variable {b z : ι → L} {t : ι → K}
local notation "T" => Algebra.trace K L
local notation "ι₀" => algebraMap K L
variable {R : Subring K} {B : Subring L} {ν : Valuation L ℝ≥0}
variable {r c : ℝ≥0} {x y : L}

def Allowed (R : Subring K) (B : Subring L) (z : L) :=
  ∀ y∈B,T (z*y)∈R

structure Budget (R : Subring K) (B : Subring L) (ν : Valuation L ℝ≥0) (r : ℝ≥0) : Prop where
  base : ∀ x∈R,ι₀ x∈B
  rate : 1< r
  divide : ∀ x : K,∃ c∈R,ν (ι₀ (x-c))*r≤1
  test : ∀ z,Allowed R B z → z≠0 → 1<ν z*r
  unit : ∃ x : L,T x=1 ∧ ν x=1

def Live (R : Subring K) (B : Subring L) (b z : ι → L) :=
  Reads K b z ∧ (∀ i,b i∈B) ∧ (∀ i,Allowed R B (z i))

lemma shift (w : Live R B b z) (j : ι) (e : ∀ i,t i∈R) (i : ι) :
    Allowed R B (adjust z t j i) := by
  intro v k
  rw [adjust_apply]
  exact R.add_mem (w.2.2 i v k) (R.mul_mem (e i) (w.2.2 j v k))

#print axioms Allowed
#print axioms Budget
#print axioms Live
#print axioms shift
end
end SigmaLinden

/-! Polynomial truncation of the trace coordinates gives a uniform approximation. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
variable {b z : ι → L} {t : ι → K}
local notation "T" => Algebra.trace K L
local notation "ι₀" => algebraMap K L
variable {R : Subring K} {B : Subring L} {ν : Valuation L ℝ≥0}
variable {r c : ℝ≥0} {x y : L}

lemma Budget.bound (a : Budget R B ν r) {x : K} (v : ν y< c*r)
    (h : ν (ι₀ x)*r≤1)  : ν (x • y)< c := by
  have f := zero_lt_one.trans a.rate
  rw [Algebra.smul_def,map_mul]
  apply lt_of_mul_lt_mul_right _ f.le
  rw [mul_right_comm]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h) v

lemma Budget.approx (a : Budget R B ν r) (g : Live R B b z)
    (u : ∀ i,ν (b i)< c*r) (p : 0< c)
    (x : L) (w : ∀ i,ν (ι₀ (T (z i*x)-t i))*r≤1) :
    ν (x-∑ i,t i • b i)< c := by
  have e : x-∑ i,t i • b i=∑ i,(T (z i*x)-t i) • b i := by
    simp only [sub_smul,sum_sub_distrib,g.1 x]
  rw [e]
  exact ν.map_sum_lt p.ne' fun i _ => a.bound (u i) (w i)

lemma Budget.into (a : Budget R B ν r) (g : Live R B b z)
    (w : ∀ i,t i∈R) : (∑ i,t i • b i)∈B := by
  apply B.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact B.mul_mem (a.base _ (w i)) (g.2.1 i)

#print axioms Budget.bound
#print axioms Budget.approx
#print axioms Budget.into
end
end SigmaLinden

/-! A bounded trace dual gives a short linear combination with a prescribed unit coefficient. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
variable {b z : ι → L} {t : ι → K}
local notation "T" => Algebra.trace K L
local notation "ι₀" => algebraMap K L
variable {R : Subring K} {B : Subring L} {ν : Valuation L ℝ≥0}
variable {r c : ℝ≥0} {x y : L}

lemma Budget.choose_one (a : Budget R B ν r) (g : Live R B b z)
    (u : ∀ i,ν (b i)< c*r) (p : r≤ c)
    (j : ι) (n : z j≠0) :
    ∃ t : ι → K,(∀ i,t i∈R) ∧ t j=1 ∧ ν (∑ i,t i • b i)< c := by
  obtain ⟨v,e,h⟩ := a.unit
  let x := v/z j
  have q : 0< c := (zero_lt_one.trans a.rate).trans_le p
  have l : ν x< c := by
    have w := a.test _ (g.2.2 j) n
    have b : 0<ν (z j) := pos_of_ne_zero ((map_ne_zero _).mpr n)
    unfold x
    rw [map_div₀,h]
    exact (div_lt_iff₀ b).mpr (w.trans_le (by rw [mul_comm];exact mul_le_mul_of_nonneg_right p zero_le))
  choose f ht k using fun i => a.divide (T (z i*x))
  let t := Function.update f j 1
  have t₀ : t j=1 := Function.update_self ..
  have w : ∀ i,ν (ι₀ (T (z i*x)-t i))*r≤1 := by
    intro m
    by_cases d : m=j
    · subst m
      rw [t₀,show z j*x=v from mul_div_cancel₀ _ n,e,sub_self,map_zero,map_zero,zero_mul]
      exact zero_le_one
    rw [show t m=f m from Function.update_of_ne d _ _]
    exact k m
  have o := ν.map_sub_lt l (a.approx g u q x w)
  rw [sub_sub_cancel] at o
  refine ⟨t,?_,t₀,o⟩
  intro m
  by_cases d : m=j
  · rw [d,t₀];exact R.one_mem
  rw [show t m=f m from Function.update_of_ne d _ _]
  exact ht m

#print axioms Budget.choose_one
end
end SigmaLinden

/-! Replace a high entry without disturbing the other vectors or the integral trace condition. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
variable {b z : ι → L} {t : ι → K}
local notation "T" => Algebra.trace K L
local notation "ι₀" => algebraMap K L
variable {R : Subring K} {B : Subring L} {ν : Valuation L ℝ≥0}
variable {r c : ℝ≥0} {x y : L}

lemma Budget.change (a : Budget R B ν r) (g : Live R B b z)
    (j : ι) (h : ∀ i,t i∈R) (v : t j=1) :
    ∃ y : ι → L,Live R B (Function.update b j (∑ i,t i • b i)) y := by
  let u : ι → K := fun i => (if i=j then 1 else 0) - t i
  have l : ∀ i,u i∈R := by
    intro i
    apply R.sub_mem _ (h i)
    split
    · exact R.one_mem
    exact R.zero_mem
  refine ⟨adjust z u j,replace g.1 (by simp [u,v]) ?_,?_,shift g j l⟩
  · simp only [u,sub_smul,sum_sub_distrib,ite_smul,one_smul,zero_smul,sum_ite_eq',
      mem_univ,ite_true,sub_sub_cancel]
  intro i
  by_cases k : i=j
  · rw [k,Function.update_self];exact a.into g h
  rw [Function.update_of_ne k]
  exact g.2.1 i

lemma discard (g : Live R B b z) {j : ι} (e : z j=0) :
    Live R B (Function.update b j 0) z := by
  refine ⟨?_,?_,g.2.2⟩
  · intro x
    refine Eq.trans (sum_congr rfl ?_) (g.1 x)
    intro i _
    by_cases k : i=j
    · subst i;simp [e]
    rw [Function.update_of_ne k]
  intro i
  by_cases k : i=j
  · rw [k,Function.update_self];exact B.zero_mem
  rw [Function.update_of_ne k]
  exact g.2.1 i

#print axioms Budget.change
#print axioms discard
end
end SigmaLinden

/-! Lower all vectors by a single level, one coordinate at a time. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
variable {b z : ι → L} {t : ι → K}
local notation "T" => Algebra.trace K L
local notation "ι₀" => algebraMap K L
variable {R : Subring K} {B : Subring L} {ν : Valuation L ℝ≥0}
variable {r c : ℝ≥0} {x y : L}

lemma Budget.reduce (a : Budget R B ν r) (g : Live R B b z)
    (u : ∀ i,ν (b i)< c*r) (p : r≤ c) (s : Finset ι) :
    ∃ b' z' : ι → L,Live R B b' z' ∧
      (∀ i∈s,ν (b' i)< c) ∧ ∀ i∉s,b' i=b i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨b,z,g,by simp,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨f,y,h,e,w⟩ := ih
    have v : ∀ i,ν (f i)< c*r := by
      intro i
      by_cases k : i∈s
      · exact (e i k).trans_le (le_mul_of_one_le_right zero_le a.rate.le)
      rw [w i k]
      exact u i
    have l : ∃ d : L,∃ x : ι → L,Live R B (Function.update f j d) x ∧ ν d< c := by
      by_cases k : y j=0
      · exact ⟨0,y,discard h k,by rw [map_zero];exact (zero_lt_one.trans a.rate).trans_le p⟩
      obtain ⟨t,i,m,d⟩ := a.choose_one h v p j k
      obtain ⟨x,o⟩ := a.change h j i m
      exact ⟨_,x,o,d⟩
    obtain ⟨d,x,o,k⟩ := l
    refine ⟨_,x,o,?_,?_⟩
    · intro i b
      by_cases t : i=j
      · rwa [t,Function.update_self]
      rw [Function.update_of_ne t]
      exact e i ((mem_insert.mp b).resolve_left t)
    intro i b
    simp only [mem_insert,not_or] at b
    rw [Function.update_of_ne b.1,w i b.2]

#print axioms Budget.reduce
end
end SigmaLinden

/-! Truncating a whole system of trace coordinates yields an integral approximation with error below one. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]
variable {b z : ι → L} {t : ι → K}
local notation "T" => Algebra.trace K L
local notation "ι₀" => algebraMap K L
variable {R : Subring K} {B : Subring L} {ν : Valuation L ℝ≥0}
variable {r c : ℝ≥0} {x y : L}

theorem Budget.dense (a : Budget R B ν r) (g : Live R B b z)
    (x : L) : ∃ y∈B,ν (x-y)<1 := by
  obtain ⟨C,h⟩ := Finite.bddAbove_range fun i => ν (b i)
  obtain ⟨n,p⟩ := pow_unbounded_of_one_lt C a.rate
  have w : ∀ i,ν (b i)< r^(n+1) := fun i =>
    (lt_of_le_of_lt (h (Set.mem_range_self i)) p).trans_le
      (pow_le_pow_right₀ a.rate.le (Nat.le_succ _))
  clear h p
  induction n generalizing b z with
  | zero =>
    choose f e v using fun i => a.divide (T (z i*x))
    exact ⟨_,a.into g e,a.approx g (by simpa using w) zero_lt_one x v⟩
  | succ n ih =>
    rw [show r^(n+1+1)=r^(n+1)*r from pow_succ _ _] at w
    obtain ⟨b',z',k,v,_⟩ := a.reduce g w (le_self_pow₀ a.rate.le (Nat.succ_ne_zero n)) univ
    exact ih k (fun i => v i (mem_univ _))

#print axioms Budget.dense
end
end SigmaLinden

/-! The value at infinity of a polynomial is determined by its degree. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal nonZeroDivisors
open Polynomial Finset
variable {F K L : Type} [Field F] [Field K] [Field L]
variable {ν : Valuation L ℝ≥0} {φ : F[X] →+* L}

lemma power (h : 1<ν (φ X)) (c : ∀ t : F,t≠0 → ν (φ (C t))=1)
    {f : F[X]} (p : f≠0) : ν (φ f)=ν (φ X)^f.natDegree := by
  let d (i : ℕ) := C (f.coeff i)*X^i
  have a : ν (φ (d f.natDegree))=ν (φ X)^f.natDegree := by
    unfold d
    rw [map_mul,map_mul,coeff_natDegree,c _ (leadingCoeff_ne_zero.mpr p),map_pow,map_pow,one_mul]
  refine Eq.trans (ν.map_eq_of_sub_lt ?_) a
  rw [a]
  have e : f-d f.natDegree=∑ i∈range f.natDegree,d i := by
    rw [sub_eq_iff_eq_add,←sum_range_succ d]
    exact f.as_sum_range_C_mul_X_pow
  rw [←map_sub,e,map_sum]
  apply ν.map_sum_lt (pow_ne_zero _ (zero_lt_one.trans h).ne')
  intro i hi
  unfold d
  rw [map_mul,map_mul,map_pow,map_pow]
  apply lt_of_le_of_lt _ (pow_lt_pow_right₀ h (mem_range.mp hi))
  apply mul_le_of_le_one_left zero_le
  by_cases g : f.coeff i=0
  · simp [g]
  exact (c _ g).le

#print axioms power
end
end SigmaLinden

/-! Euclidean division computes a polynomial approximation to any fraction. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal nonZeroDivisors
open Polynomial Finset
variable {F K L : Type} [Field F] [Field K] [Field L]
variable {ν : Valuation L ℝ≥0} {φ : F[X] →+* L}

lemma part (h : 1<ν (φ X)) (c : ∀ t : F,t≠0 → ν (φ (C t))=1)
    (p q : F[X]) (z : q≠0) : ν (φ p/φ q-φ (p/q))*ν (φ X)≤1 := by
  have w : 0<ν (φ q) := by rw [power h c z]; exact pow_pos (zero_lt_one.trans h) _
  have a : φ p/φ q-φ (p/q)=φ (p%q)/φ q := by
    rw [div_sub' (show φ q ≠ 0 by intro e; simp [e] at w),←map_mul,←map_sub]
    rw [←eq_sub_of_add_eq (EuclideanDomain.mod_add_div p q)]
  rw [a,map_div₀,div_mul_eq_mul_div,div_le_iff₀ w,one_mul]
  by_cases e : p%q=0
  · simp [e]
  rw [power h c e,power h c z,←pow_succ]
  exact pow_le_pow_right₀ h.le (natDegree_lt_natDegree e (degree_mod_lt p z))

#print axioms part
end
end SigmaLinden

/-! Fractions in the base field admit approximation at the inverse scale of the parameter. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal nonZeroDivisors
open Polynomial
variable {F B K L : Type} [Field F] [CommRing B] [Algebra F[X] B]
variable [Field K] [Field L] [Algebra F[X] K] [Algebra F[X] L]
  [Algebra K L] [Algebra B L] [IsScalarTower F[X] K L] [IsScalarTower F[X] B L]
  [IsFractionRing F[X] K]
variable {ν : Valuation L ℝ≥0}
local notation "ι₀" => algebraMap K L
local notation "φ" => algebraMap F[X] L

lemma divide (h : 1<ν (φ X)) (c : ∀ t : F,t≠0 → ν (φ (C t))=1)
    (x : K) : ∃ y∈(algebraMap F[X] K).range,ν (ι₀ (x-y))*ν (φ X)≤1 := by
  obtain ⟨p,q,w,rfl⟩ := IsFractionRing.div_surjective F[X] x
  refine ⟨_,⟨p/q,rfl⟩,?_⟩
  rw [map_sub,map_div₀,←IsScalarTower.algebraMap_apply F[X] K L,
      ←IsScalarTower.algebraMap_apply F[X] K L,←IsScalarTower.algebraMap_apply F[X] K L]
  exact part h c p q (nonZeroDivisors.ne_zero w)

#print axioms divide
end
end SigmaLinden

/-! The normalized trace vector has value one. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal
open Polynomial
variable {F K L : Type} [Field F] [CharZero F] [Field K] [Field L] [Algebra K L]
  [Algebra F[X] L] [FiniteDimensional K L] {ν : Valuation L ℝ≥0}
local notation "ι₀" => algebraMap K L
local notation "φ" => algebraMap F[X] L

lemma normalized [CharZero K] (c : ∀ t : F,t≠0 → ν (φ (C t))=1) :
    ∃ x : L,Algebra.trace K L x=1 ∧ ν x=1 := by
  let n := Module.finrank K L
  have p : n≠0 := Module.finrank_pos.ne'
  refine ⟨ι₀ (n:K)⁻¹,?_,?_⟩
  · rw [Algebra.trace_algebraMap,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p)
  rw [map_inv₀,map_natCast,map_inv₀]
  simpa using congrArg Inv.inv (c (n:F) (Nat.cast_ne_zero.mpr p))

#print axioms normalized
end
end SigmaLinden

/-! Localize the integral basis and read off polynomial traces from its dual. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal nonZeroDivisors
open Polynomial
variable {F B K L : Type} [Field F] [CommRing B] [Algebra F[X] B]
variable [Field K] [Field L] [Algebra F[X] K] [Algebra F[X] L]
  [Algebra K L] [Algebra B L] [IsScalarTower F[X] K L] [IsScalarTower F[X] B L]
  [IsFractionRing F[X] K] [FiniteDimensional K L] [Algebra.IsSeparable K L]

lemma dual_repr {ι : Type} [Fintype ι] (b : Module.Basis ι K L) (x : L) (i : ι) :
    Algebra.trace K L (b.traceDual i*x) = b.repr x i := by
  rw [mul_comm,←Algebra.traceForm_apply,←Module.Basis.traceDual_repr_apply,
    Module.Basis.traceDual_traceDual]

lemma ready [IsIntegralClosure B F[X] L] {ι : Type} [Fintype ι]
    (b : Module.Basis ι F[X] B) :
    ∃ a z : ι → L,Live (algebraMap F[X] K).range (algebraMap B L).range a z := by
  let := IsIntegralClosure.isLocalization F[X] K L B
  let e := b.localizationLocalization K (nonZeroDivisors F[X]) L
  refine ⟨e,e.traceDual,?_,?_,?_⟩
  · intro x
    simp_rw [dual_repr]
    exact e.sum_repr x
  · exact fun i => ⟨b i,(Module.Basis.localizationLocalization_apply _ _ _ _ _).symm⟩
  rintro i _ ⟨y,rfl⟩
  refine ⟨b.repr y i,?_⟩
  rw [dual_repr]
  exact (Module.Basis.localizationLocalization_repr_algebraMap _ _ _ _ _ _).symm

#print axioms dual_repr
#print axioms ready
end
end SigmaLinden

/-! A lower bound on the differential module forces integral approximation in the whole field. -/

namespace SigmaLinden
noncomputable section
open scoped Classical NNReal nonZeroDivisors
open Polynomial
variable {F B K L : Type} [Field F] [CharZero F] [CommRing B] [Algebra F[X] B]
variable [Field L] [Algebra F[X] L]
  [Algebra B L] [IsScalarTower F[X] B L]

variable {ν : Valuation L ℝ≥0}

local notation "φ" => algebraMap F[X] L
variable [IsDedekindDomain B] [Algebra.IsIntegral F[X] B] [Algebra ℚ B] [Algebra ℚ L]
  [IsFractionRing B L] [IsIntegralClosure B F[X] L] [Module.Free F[X] B] [Module.Finite F[X] B]
variable {D : Derivation ℚ L L} {S : Submodule B L}

theorem reach (K : Type) [Field K] [Algebra F[X] K] [Algebra K L]
    [IsScalarTower F[X] K L] [IsFractionRing F[X] K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [CharZero K]
    (h : 1<ν (φ X)) (c : ∀ t : F,t≠0 → ν (φ (C t))=1)
    (q : ∀ f : F[X],D (φ f)=φ (derivative f))
    (m : ∀ b : B,D (algebraMap B L b)∈S)
    (w : ∀ z∈S,z≠0 → 1<ν z*ν (φ X)) (x : L) :
    ∃ b : B,ν (x-algebraMap B L b)<1 := by
  have a : Budget (algebraMap F[X] K).range (algebraMap B L).range ν (ν (φ X)) := by
    refine ⟨?_,h,divide h c,?_,normalized c⟩
    · rintro _ ⟨f,rfl⟩
      exact ⟨algebraMap F[X] B f,(IsScalarTower.algebraMap_apply F[X] B L f).symm.trans
        (IsScalarTower.algebraMap_apply F[X] K L f)⟩
    intro z p l
    refine w z (SigmaLarch.different (K:=K) ?_ q m) l
    intro b
    obtain ⟨r,e⟩ := p _ ⟨b,rfl⟩
    exact ⟨r,e.symm⟩
  obtain ⟨b,z,g⟩ := ready (K:=K) (L:=L) (Module.Free.chooseBasis F[X] B)
  obtain ⟨_,⟨t,rfl⟩,e⟩ := a.dense g x
  exact ⟨t,e⟩

#print axioms reach
end
end SigmaLinden

/-! A multiplicative gap above one forces existence of an element of minimum positive growth. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
open Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {B : Subring L} {ν : Valuation L ℝ≥0} {s : ℝ≥0} {t : L}

lemma minimum (h : ∀ x : L,∃ b∈B,ν (x-b)<1) (p : 1< s)
    (q : ∀ b∈B,1<ν b → s<ν b) (a : ∃ x∈B,1<ν x) :
    ∃ t∈B,s<ν t ∧ ∀ y∈B,1<ν y → ν t≤ν y := by
  have u : ∃ n : ℕ,∃ x∈B,1<ν x ∧ ν x< s^n := by
    obtain ⟨x,w,l⟩ := a
    obtain ⟨n,e⟩ := pow_unbounded_of_one_lt (ν x) p
    exact ⟨n,x,w,l,e⟩
  obtain ⟨x,w,l,e⟩ := Nat.find_spec u
  refine ⟨x,w,q x w l,?_⟩
  intro y b v
  by_contra! j
  obtain ⟨z,i,r⟩ := h (x/y)
  have k : 0<ν y := zero_lt_one.trans v
  have o : 1<ν (x/y) := by rw [map_div₀]; exact (one_lt_div k).mpr j
  have m : ν z=ν (x/y) := ν.map_eq_of_sub_lt (by rw [ν.map_sub_swap]; exact r.trans o)
  have g := q z i (o.trans_eq m.symm)
  rw [m,map_div₀,lt_div_iff₀ k] at g
  have d : s*ν y< s^(Nat.find u) := g.trans e
  generalize f : Nat.find u=n at d
  cases n with
  | zero =>
    rw [pow_zero] at d
    exact (v.trans_le (le_mul_of_one_le_left (by positivity) p.le)).not_ge d.le
  | succ n =>
    rw [pow_succ'] at d
    have c : ν y< s^n := lt_of_mul_lt_mul_left d (by positivity)
    exact Nat.find_min u (m:=n) (by omega) ⟨y,b,v,c⟩

#print axioms minimum
end
end SigmaLaurel

/-! Division by the least growing element leaves only a scalar remainder. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
open Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {B : Subring L} {ν : Valuation L ℝ≥0} {s : ℝ≥0} {t : L}

lemma step (h : ∀ x : L,∃ b∈B,ν (x-b)<1)
    (p : 1<ν t) (a : t∈B) (g : ∀ y∈B,1<ν y → ν t≤ν y)
    (c : ∀ b∈B,ν b≤1 → b∈(algebraMap F L).range)
    {x : L} (v : x∈B) (j : ν t≤ν x) :
    ∃ b∈B,ν b=ν x/ν t ∧ ∃ r : F,t*b+algebraMap F L r=x := by
  obtain ⟨b,m,u⟩ := h (x/t)
  have l : 0<ν t := zero_lt_one.trans p
  have n : t≠0 := fun e => by simp [e] at p
  have e : 1≤ν (x/t) := by rw [map_div₀]; exact (one_le_div l).mpr j
  have z : ν b=ν (x/t) := ν.map_eq_of_sub_lt (by rw [ν.map_sub_swap]; exact u.trans_le e)
  refine ⟨b,m,z.trans (map_div₀ _ _ _),?_⟩
  have w : ν (x-t*b)<ν t := by
    rw [show x-t*b=t*(x/t-b) by rw [mul_sub,mul_div_cancel₀ _ n],map_mul]
    exact mul_lt_of_lt_one_right l u
  have d := B.sub_mem v (B.mul_mem a m)
  obtain ⟨r,y⟩ := c _ d (le_of_not_gt fun hh => w.not_ge (g _ d hh))
  exact ⟨r,by rw [y,add_sub_cancel]⟩

#print axioms step
end
end SigmaLaurel

/-! Repeated division expresses every integral element as a polynomial in the least growing one. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
open Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {B : Subring L} {ν : Valuation L ℝ≥0} {s : ℝ≥0} {t : L}

lemma generate (h : ∀ x : L,∃ b∈B,ν (x-b)<1)
    (p : 1<ν t) (a : t∈B) (g : ∀ y∈B,1<ν y → ν t≤ν y)
    (c : ∀ b∈B,ν b≤1 → b∈(algebraMap F L).range)
    (x : L) (v : x∈B) : ∃ f : F[X],aeval t f=x := by
  obtain ⟨n,b⟩ := pow_unbounded_of_one_lt (ν x) p
  induction n generalizing x with
  | zero =>
    obtain ⟨r,u⟩ := c _ v (by simpa using b.le)
    exact ⟨C r,by rw [aeval_C,u]⟩
  | succ n ih =>
    by_cases l : 1<ν x
    · obtain ⟨y,i,e,r,w⟩ := step h p a g c v (g x v l)
      have d : ν y<ν t^n := by
        rw [e,div_lt_iff₀ (zero_lt_one.trans p),←pow_succ]
        exact b
      obtain ⟨f,o⟩ := ih _ i d
      exact ⟨X*f+C r,by rw [map_add,map_mul,aeval_X,aeval_C,o,w]⟩
    obtain ⟨r,u⟩ := c _ v (le_of_not_gt l)
    exact ⟨C r,by rw [aeval_C,u]⟩

#print axioms generate
end
end SigmaLaurel

/-! The gap forces a polynomial parametrization of the whole ring. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
open Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {B : Subring L} {ν : Valuation L ℝ≥0} {s : ℝ≥0} {t : L}

theorem parameter (h : ∀ x : L,∃ b∈B,ν (x-b)<1)
    (p : 1< s) (a : ∃ x∈B,1<ν x)
    (c : ∀ b∈B,ν b≤ s → b∈(algebraMap F L).range)
    (d : ∀ t : F,t≠0 → ν (algebraMap F L t)=1) :
    ∃ t∈B,s<ν t ∧ ∀ y∈B,∃ f : F[X],aeval t f=y := by
  have q : ∀ b∈B,1<ν b → s<ν b := by
    intro b w v
    by_contra! j
    obtain ⟨x,rfl⟩ := c b w j
    by_cases u : x=0
    · simp [u] at v
    exact v.ne (d x u).symm
  obtain ⟨t,i,j,g⟩ := minimum h p q a
  exact ⟨t,i,j,generate h (p.trans j) i g (fun y v l => c y v (l.trans p.le))⟩

#print axioms parameter
end
end SigmaLaurel

/-! Integral approximation and a gap imply the principal ideal property. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
open Polynomial
variable {F B L : Type} [Field F] [CommRing B] [Field L] [Algebra F L]
  [Algebra F B] [Algebra B L] [IsScalarTower F B L] [IsFractionRing B L]
variable {ν : Valuation L ℝ≥0} {s : ℝ≥0}
local notation "ι₁" => algebraMap B L

theorem principal (h : ∀ x : L,∃ b : B,ν (x-ι₁ b)<1)
    (p : 1< s) (a : ∃ x : B,1<ν (ι₁ x))
    (c : ∀ b : B,ν (ι₁ b)≤ s → ι₁ b∈(algebraMap F L).range)
    (d : ∀ t : F,t≠0 → ν (algebraMap F L t)=1) : IsPrincipalIdealRing B := by
  have u : ∀ x : L,∃ y∈(ι₁).range,ν (x-y)<1 := by
    intro x
    obtain ⟨b,e⟩ := h x
    exact ⟨_,⟨b,rfl⟩,e⟩
  obtain ⟨x,k⟩ := a
  obtain ⟨_,⟨t,rfl⟩,_,g⟩ := parameter u p ⟨_,⟨x,rfl⟩,k⟩ (by rintro _ ⟨b,rfl⟩; exact c b) d
  apply IsPrincipalIdealRing.of_surjective (aeval t : F[X] →ₐ[F] B)
  intro b
  obtain ⟨f,w⟩ := g _ ⟨b,rfl⟩
  rw [aeval_algebraMap_apply] at w
  exact ⟨f,IsFractionRing.injective B L w⟩

#print axioms principal
end
end SigmaLaurel

/-! A principal ideal separates coprime factors in an ambient domain. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
variable {B R : Type} [CommRing B] [CommRing R] [IsDomain R]
variable {φ : B →+* R} {x y : B} {a d e z : R}

lemma separate [IsPrincipalIdealRing B] (v : φ x=a*z) (n : z≠0)
    (l : IsCoprime a (φ y)) (r : z∣φ y) : ∃ b : B,Associated (φ b) a := by
  let j := IsBezout.gcd x y
  obtain ⟨g,h,f⟩ := IsBezout.gcd_eq_sum x y
  have k : z∣φ j := by
    unfold j
    rw [←f,map_add,map_mul,map_mul,v]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right r _)
  have m : IsCoprime a (φ j) :=
    l.of_isCoprime_of_dvd_right (map_dvd φ (IsBezout.gcd_dvd_right x y))
  obtain ⟨b,w⟩ := IsBezout.gcd_dvd_left x y
  have p : φ j*φ b=a*z := (map_mul φ j b).symm.trans ((congrArg φ w).symm.trans v)
  refine ⟨b,associated_of_dvd_dvd ?_ (m.dvd_of_dvd_mul_left (p.symm ▸ dvd_mul_right a z))⟩
  apply (mul_dvd_mul_iff_right n).mp
  rw [←p,mul_comm (φ b)]
  exact mul_dvd_mul_right k _

#print axioms separate
end
end SigmaLaurel

/-! Use the gcd with the squared product of a reduced numerator and denominator. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
variable {B R : Type} [CommRing B] [CommRing R] [IsDomain R]
variable {φ : B →+* R} {x y : B} {a d e z : R}

lemma extract [IsPrincipalIdealRing B] (v : φ x=a*z^2) (n : z≠0)
    (l : IsCoprime a (d*e)) (r : z∣d*e) (u : IsCoprime d e)
    {b c : B} (g : IsCoprime b c) (w : φ b*e=d*φ c) :
    ∃ t : B,Associated (φ t) a := by
  have i := g.map φ
  have j : d∣φ b := u.dvd_of_dvd_mul_right (w.symm ▸ dvd_mul_right _ _)
  have k : e∣φ c := u.symm.dvd_of_dvd_mul_left (w ▸ dvd_mul_left _ _)
  have m : φ b∣d := i.dvd_of_dvd_mul_right (w ▸ dvd_mul_right _ _)
  have p : φ c∣e := i.symm.dvd_of_dvd_mul_left (w.symm ▸ dvd_mul_left _ _)
  apply separate (y:=(b*c)^2) v (pow_ne_zero 2 n)
  · rw [map_pow,map_mul]
    exact (l.of_isCoprime_of_dvd_right (mul_dvd_mul m p)).pow_right
  rw [map_pow,map_mul]
  exact pow_dvd_pow_of_dvd (r.trans (mul_dvd_mul j k)) _

#print axioms extract
end
end SigmaLaurel

/-! Any field element realizing the ratio suffices to separate the factor, by reduction of fractions. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
variable {B R : Type} [CommRing B] [CommRing R] [IsDomain R]
variable {φ : B →+* R} {x y : B} {a d e z : R}
variable {L U : Type} [Field L] [Field U] [IsDomain B] [Algebra B L] [IsFractionRing B L]
variable {ι : R →+* U} {j : L →+* U}

lemma factor [IsPrincipalIdealRing B] (v : φ x=a*z^2) (n : z≠0)
    (l : IsCoprime a (d*e)) (r : z∣d*e) (u : IsCoprime d e)
    (h : Function.Injective ι) (c : ∀ b,ι (φ b)=j (algebraMap B L b))
    (w : ∃ t : L,j t*ι e=ι d) : ∃ t : B,Associated (φ t) a := by
  obtain ⟨t,p⟩ := w
  obtain ⟨g,k,q,f⟩ := IsFractionRing.exists_reduced_fraction B t
  apply extract v n l r u q.isCoprime
  apply h
  rw [map_mul,map_mul,c,c,←p,←f,←IsLocalization.mk'_spec' L g k,map_mul]
  ring

#print axioms factor
end
end SigmaLaurel

/-! A short list of powers has distinct values even after multiplication by nonzero scalars. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {ν : Valuation L ℝ≥0} {r : ℝ≥0} {y : L} {n : ℕ}
local notation "ι₀" => algebraMap K L

lemma distinct (h : ∀ x : K,1<ν (ι₀ x) → r≤ν (ι₀ x)) (p : 1<ν y)
    (g : ν y^n< r) {a b : K} {i j : Fin (n+1)} (l : i< j)
    (w : ν (a • y^i.val)=ν (b • y^j.val)) (z : ν (b • y^j.val)≠0) : False := by
  rw [Algebra.smul_def,map_mul,map_pow,Algebra.smul_def,map_mul,map_pow] at w
  rw [Algebra.smul_def,map_mul] at z
  have v : ν (ι₀ b)≠0 := left_ne_zero_of_mul z
  have q : 0<ν y := zero_lt_one.trans p
  have c : ν (ι₀ (a/b))=ν y^(j.val-i.val) := by
    rw [map_div₀,map_div₀,div_eq_iff v,mul_comm]
    apply mul_right_cancel₀ (pow_ne_zero i.val q.ne')
    rwa [mul_assoc,←pow_add,Nat.sub_add_cancel (Fin.le_iff_val_le_val.mp l.le)]
  have d := h (a/b) (by rw [c]; exact one_lt_pow₀ p (Nat.sub_ne_zero_of_lt l))
  rw [c] at d
  exact g.not_ge (d.trans (pow_le_pow_right₀ p.le (by omega)))

#print axioms distinct
end
end SigmaLaurel

/-! A finite extension of a discretely valued field has a uniform gap above one. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
open Finset
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {ν : Valuation L ℝ≥0} {r : ℝ≥0} {y : L} {n : ℕ}
local notation "ι₀" => algebraMap K L

theorem bound [FiniteDimensional K L] (h : ∀ x : K,1<ν (ι₀ x) → r≤ν (ι₀ x))
    (p : 1<ν y) : r≤ν y^Module.finrank K L := by
  by_contra! g
  let n := Module.finrank K L
  suffices m : LinearIndependent K (fun i : Fin (n+1) => y^i.val) by
    have q := m.fintype_card_le_finrank
    rw [Fintype.card_fin] at q
    exact Nat.not_succ_le_self n q
  apply Fintype.linearIndependent_iff.mpr
  intro b e i
  let f (x : Fin (n+1)) := b x • y^x.val
  obtain ⟨j,t,k⟩ := univ.exists_max_image (fun x => ν (f x)) univ_nonempty
  have a : ν (f j)=0 := by
    by_contra l
    have w : ν (∑ x,f x)=ν (f j) := by
      apply ν.map_sum_eq_of_lt t
      intro m d
      apply lt_of_le_of_ne (k m (mem_univ m))
      intro u
      rcases lt_or_gt_of_ne (notMem_singleton.mp (mem_sdiff.mp d).2) with v|v
      · exact distinct h p g v u l
      exact distinct h p g v u.symm (u ▸ l)
    rw [show ∑ x,f x=0 from e,map_zero] at w
    exact l w.symm
  have c : ν (f i)=0 := le_zero_iff.mp ((k i (mem_univ i)).trans_eq a)
  have s : y≠0 := by intro o; simp [o] at p
  exact (smul_eq_zero.mp (ν.zero_iff.mp c)).resolve_right (pow_ne_zero _ s)

#print axioms bound
end
end SigmaLaurel

/-! The first possible growth for a fraction is that of the base parameter. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal
open Polynomial
variable {F K L : Type} [Field F] [Field K] [Field L]
  [Algebra F[X] K] [Algebra F[X] L] [Algebra K L] [IsScalarTower F[X] K L]
  [IsFractionRing F[X] K] {ν : Valuation L ℝ≥0}
local notation "φ" => algebraMap F[X] L
local notation "ι₀" => algebraMap K L

lemma ground (h : 1<ν (φ X)) (c : ∀ t : F,t≠0 → ν (φ (C t))=1)
    (x : K) (a : 1<ν (ι₀ x)) : ν (φ X)≤ν (ι₀ x) := by
  obtain ⟨_,⟨f,rfl⟩,p⟩ := SigmaLinden.divide h c x
  have w : ν (ι₀ (algebraMap F[X] K f))=ν (ι₀ x) := by
    apply ν.map_eq_of_sub_lt
    rw [ν.map_sub_swap,←map_sub]
    exact ((le_mul_of_one_le_right (by positivity) h.le).trans p).trans_lt a
  rw [←IsScalarTower.algebraMap_apply F[X] K L] at w
  have g := a.trans_eq w.symm
  have n : f≠0 := by intro e; simp [e] at g
  rw [SigmaLinden.power h c n] at w g
  have q : f.natDegree≠0 := by intro e; simp [e] at g
  exact (le_self_pow₀ h.le q).trans_eq w

#print axioms ground
end
end SigmaLaurel

/-! Choose a uniform real gap from the extension degree. -/

namespace SigmaLaurel
noncomputable section
open scoped NNReal

lemma isolate {r : ℝ≥0} {n : ℕ} (h : 1< r) (p : n≠0) :
    ∃ s : ℝ≥0,1< s ∧ s^n< r := by
  have w : (1:ℝ)< r := by exact_mod_cast h
  obtain ⟨s,g,e,f⟩ := exists_pow_btwn p w (zero_lt_one.trans w)
  have a : 1< s := by
    by_contra! j
    exact e.not_ge (pow_le_one₀ g.le j)
  let u : ℝ≥0 := ⟨s,g.le⟩
  refine ⟨u,a,?_⟩
  rw [←NNReal.coe_lt_coe,NNReal.coe_pow]
  exact f

#print axioms isolate
end
end SigmaLaurel

/-! The differential bound and the constant residue condition force a principal integral closure. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal nonZeroDivisors
open Polynomial
variable {F B K L : Type} [Field F] [CharZero F] [CommRing B] [Algebra F[X] B]
variable [Field L] [Algebra F[X] L]
  [Algebra B L] [IsScalarTower F[X] B L]

variable {ν : Valuation L ℝ≥0}

local notation "φ" => algebraMap F[X] L
variable [IsDedekindDomain B] [Algebra.IsIntegral F[X] B] [Algebra ℚ B] [Algebra ℚ L]
  [IsFractionRing B L] [IsIntegralClosure B F[X] L] [Module.Free F[X] B] [Module.Finite F[X] B]
variable {D : Derivation ℚ L L} {S : Submodule B L}

variable [Algebra F B] [Algebra F L] [IsScalarTower F B L]
local notation "ι₁" => algebraMap B L

theorem pid (K : Type) [Field K] [Algebra F[X] K] [Algebra K L]
    [IsScalarTower F[X] K L] [IsFractionRing F[X] K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [CharZero K]
    (h : 1<ν (φ X)) (c : ∀ t : F,t≠0 → ν (φ (C t))=1)
    (q : ∀ f : F[X],D (φ f)=φ (derivative f))
    (m : ∀ b : B,D (algebraMap B L b)∈S)
    (w : ∀ z∈S,z≠0 → 1<ν z*ν (φ X))
    (d : ∀ t : F,φ (C t)=algebraMap F L t)
    (o : ∀ b : B,ν (ι₁ b)≤1 → ι₁ b∈(algebraMap F L).range) :
    IsPrincipalIdealRing B := by
  obtain ⟨s,p,t⟩ := isolate h (Module.finrank_pos (R:=K) (M:=L)).ne'
  have a : ∃ b : B,1<ν (ι₁ b) :=
    ⟨algebraMap F[X] B X,by rw [←IsScalarTower.algebraMap_apply F[X] B L]; exact h⟩
  refine principal (F:=F) (SigmaLinden.reach K h c q m w) p a ?_ (fun x y => (d x) ▸ c x y)
  intro b l
  apply o
  by_contra! g
  exact t.not_ge ((bound (ground (K:=K) h c) g).trans (pow_le_pow_left₀ (by positivity) l _))

#print axioms pid
end
end SigmaLaurel

/-! A ratio supported on the square factor forces the complementary factor into the field. -/

namespace SigmaLaurel
noncomputable section
open scoped Classical NNReal nonZeroDivisors
open Polynomial
variable {F B K L : Type} [Field F] [CharZero F] [CommRing B] [Algebra F[X] B]
variable [Field L] [Algebra F[X] L]
  [Algebra B L] [IsScalarTower F[X] B L]

variable {ν : Valuation L ℝ≥0}

local notation "φ" => algebraMap F[X] L
variable [IsDedekindDomain B] [Algebra.IsIntegral F[X] B] [Algebra ℚ B] [Algebra ℚ L]
  [IsFractionRing B L] [IsIntegralClosure B F[X] L] [Module.Free F[X] B] [Module.Finite F[X] B]
variable {D : Derivation ℚ L L} {S : Submodule B L}

variable [Algebra F B] [Algebra F L] [IsScalarTower F B L]
local notation "ι₁" => algebraMap B L

theorem recover (K : Type) [Field K] [Algebra F[X] K] [Algebra K L]
    [IsScalarTower F[X] K L] [IsFractionRing F[X] K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [CharZero K]
    (h : 1<ν (φ X)) (c : ∀ t : F,t≠0 → ν (φ (C t))=1)
    (q : ∀ f : F[X],D (φ f)=φ (derivative f))
    (m : ∀ b : B,D (algebraMap B L b)∈S)
    (w : ∀ z∈S,z≠0 → 1<ν z*ν (φ X))
    (d : ∀ t : F,φ (C t)=algebraMap F L t)
    (o : ∀ b : B,ν (ι₁ b)≤1 → ι₁ b∈(algebraMap F L).range)
    {R U : Type} [CommRing R] [IsDomain R] [Field U]
    (ψ : B →+* R) (ι : R →+* U) (j : L →+* U)
    (i : Function.Injective ι) (k : ∀ b,ι (ψ b)=j (ι₁ b))
    (u : ∀ r : R,IsUnit r → ι r∈j.range)
    {a z e f : R} (v : ψ (algebraMap F[X] B X)=a*z^2)
    (n : z≠0) (l : IsCoprime a (e*f)) (r : z∣e*f) (b : IsCoprime e f)
    (t : ∃ y : L,j y*ι f=ι e) :
    ι a∈j.range := by
  have := pid K h c q m w d o
  obtain ⟨g,x,p⟩ := factor v n l r b i k t
  rw [←p,map_mul,k]
  exact j.range.mul_mem ⟨_,rfl⟩ (u _ x.isUnit)

#print axioms recover
end
end SigmaLaurel
