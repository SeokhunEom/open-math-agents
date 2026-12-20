import SigmaContactSlope
import SigmaGeometricProduct
import SigmaEchoGenerator

/-! A moving prime and polynomial dependence in the balanced three-factor case. -/

/-! Specialize a transcendental coordinate at an arbitrary constant by a valuation. -/

namespace SigmaYew
noncomputable section
open Polynomial
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}

lemma place (t : Transcendental F x) (j : F) :
    ∃ B : ValuationSubring K,
      (∀ z : F,z≠0 → B.valuation (algebraMap F K z)=1) ∧
      B.valuation (x-algebraMap F K j)<1 := by
  let A := (aeval (R:=F) x).range.toSubring
  let p : F[X] := X-C j
  let m : A := ⟨_,p,rfl⟩
  have d : Ideal.span ({m} : Set A) ≠ ⊤ := by
    rw [ne_eq,Ideal.span_singleton_eq_top]
    intro e
    obtain ⟨w,h⟩ := isUnit_iff_exists_inv.mp e
    obtain ⟨s,g⟩ := w.property
    have q : p*s=1 := by
      apply (transcendental_iff_injective.mp t)
      change aeval x s=(w:K) at g
      rw [map_mul,map_one,g]
      exact congrArg A.subtype h
    have r := congrArg (eval j) q
    simp [p] at r
  obtain ⟨B,f,g⟩ := Ideal.image_subset_nonunits_valuationSubring _ d
  have k (z : F) : B.valuation (algebraMap F K z)≤1 :=
    (B.valuation_le_one_iff _).mpr (f (show algebraMap F K z ∈ A from ⟨C z,aeval_C _ _⟩))
  refine ⟨B,fun z nz => le_antisymm (k z) ?_,?_⟩
  · have i := k z⁻¹
    rw [map_inv₀,map_inv₀] at i
    exact (inv_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm
      ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr nz))))).mp i
  · have l : B.valuation (aeval x p)<1 :=
      B.mem_nonunits_iff.mp (g ⟨m,Ideal.subset_span rfl,rfl⟩)
    simpa [p] using l

#print axioms place
end
end SigmaYew

/-! Valuation comparisons at the two exceptional radii for the geometric sum. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

def G {S : Type} [CommRing S] (z : S) := z^2+z+1

lemma small (t : ν x <1) : ν (x+1)=1 := by
  have h : ν ((x+1)-1)<ν 1 := by simpa using t
  exact (ν.map_eq_of_sub_lt h).trans (map_one ν)

lemma large (t : 1< ν x) : ν (x+1)=ν x := by
  apply ν.map_eq_of_sub_lt
  simpa using t

lemma tiny (t : ν x<1) : ν (G x)=1 := by
  apply small
  apply ν.map_add_lt _ t
  rw [map_pow]
  exact pow_lt_one₀ zero_le t (by decide)

lemma big (t : 1<ν x) : ν (G x)=ν x^2 := by
  have j : ν (x+1)<ν (x^2) := by
    rw [large ν t,map_pow,pow_two]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans t) t
  rw [G,add_assoc,←map_pow]
  apply ν.map_eq_of_sub_lt
  simpa using j

lemma bound (t : ν x≤1) : ν (G x)≤1 := by
  unfold G
  apply (ν.map_add _ _).trans
  apply max_le _ (map_one ν).le
  apply (ν.map_add _ _).trans
  exact max_le (by rw [map_pow];exact pow_le_one₀ zero_le t) t

#print axioms G
#print axioms small
#print axioms large
#print axioms tiny
#print axioms big
#print axioms bound
end
end SigmaYew

/-! At a zero of one factor the product of the other two is large for every constant rescaling. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

lemma other (e : ν a*ν y^2≤1) (t : ν a=ν b) (w : ν y=ν r)
    (h : 1<ν (a+1)*ν (G y)) :
    1<ν (b+1)*ν (G r) := by
  by_cases m : 1<ν a
  · have s : ν y<1 := by
      by_contra! z
      exact m.not_ge ((le_mul_of_one_le_right zero_le (one_le_pow₀ z)).trans e)
    rw [large ν (t ▸ m : 1<ν b),tiny ν (w ▸ s : ν r<1),mul_one,←t]
    exact m
  have i : 1<ν y := by
    by_contra! z
    have v : ν (a+1)≤1 := (ν.map_add _ _).trans (max_le (le_of_not_gt m) (map_one ν).le)
    exact h.not_ge ((mul_le_of_le_one_right zero_le (bound ν z)).trans v)
  have l := one_lt_pow₀ i (by decide : (2:ℕ)≠0)
  have s : ν a<1 := by
    by_contra! z
    exact l.not_ge ((le_mul_of_one_le_left zero_le z).trans e)
  rw [small ν (t ▸ s : ν b<1),big ν (w ▸ i : 1<ν r),one_mul,←w]
  exact l

#print axioms other
end
end SigmaYew

/-! Transfer the small value of a quadratic factor between the two triples. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

lemma pass (e : ν (a*(x*y)^2)≤1)
    (u : (a+1)*G x*G y=1) (v : (b+1)*G q*G r=1)
    (t : ν a=ν b) (w : ν y=ν r)
    (m : ν x=1) (g : ν (G x)<1) : ν (G q)<1 := by
  rw [map_mul,map_pow,map_mul,m,one_mul] at e
  have a₀ := congrArg ν u
  rw [map_mul,map_mul,map_one,mul_right_comm] at a₀
  have h : 1<ν (a+1)*ν (G y) := by
    by_contra! z
    exact g.not_ge (a₀.ge.trans (mul_le_of_le_one_left zero_le z))
  have a₁ := congrArg ν v
  rw [map_mul,map_mul,map_one,mul_right_comm] at a₁
  by_contra! k
  exact (other ν e t w h).not_ge ((le_mul_of_one_le_right zero_le k).trans a₁.le)

lemma near (s : ν (x-y)<1) (n : ν y=1) : ν x=1 :=
  (ν.map_eq_of_sub_lt (s.trans_eq n.symm)).trans n

lemma close (s : ν (x-y)<1) (n : ν y=1) :
    ν (G x-G y)<1 := by
  have j : ν (x+y+1)≤1 := (ν.map_add _ _).trans (max_le
    ((ν.map_add _ _).trans (max_le (near ν s n).le n.le)) (map_one ν).le)
  rw [show G x-G y=(x-y)*(x+y+1) by unfold G;ring,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le j) s

#print axioms pass
#print axioms near
#print axioms close
end
end SigmaYew

/-! A constant scaling preserving the product identity carries every zero of the quadratic to a zero. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

lemma transport {j k m n : F} (t : Transcendental F x)
    (c : ∃ h : F,a*(x*y)^2=algebraMap F K h)
    (d : (a+1)*G x*G y=1) (e : (b+1)*G q*G r=1)
    (a₀ : j≠0) (a₁ : b=algebraMap F K j*a)
    (q₀ : k≠0) (q₁ : q=algebraMap F K k*x)
    (r₀ : m≠0) (r₁ : r=algebraMap F K m*y)
    (o : G n=0) : G (k*n)=0 := by
  obtain ⟨B,l,f⟩ := place t n
  let ν := B.valuation
  have h (s : F) : ν (algebraMap F K s)≤1 := by
    by_cases p : s=0
    · simp [p]
    exact (l s p).le
  have g : n≠0 := by rintro rfl;simp [G] at o
  have i : ∀ v : F,algebraMap F K (G v)=G (algebraMap F K v) := by simp [G]
  have a₂ : ν a=ν b := by rw [a₁,map_mul,l _ a₀,one_mul]
  have r₂ : ν y=ν r := by rw [r₁,map_mul,l _ r₀,one_mul]
  have v : ν (G x)<1 := by
    have h := close ν f (l n g)
    rw [←i,o,map_zero,sub_zero] at h
    exact h
  obtain ⟨j₀,j₁⟩ := c
  have w := pass ν (show ν (a*(x*y)^2)≤1 by rw [j₁];exact h j₀)
    d e a₂ r₂ (near ν f (l n g)) v
  have b : ν (q-algebraMap F K (k*n))<1 := by
    rw [q₁,map_mul,←mul_sub,map_mul,l _ q₀,one_mul]
    exact f
  have y := close ν b (l _ (mul_ne_zero q₀ g))
  have z := ν.map_sub_lt w y
  rw [sub_sub_cancel,←i] at z
  by_contra k
  exact z.ne (l _ k)

#print axioms transport
end
end SigmaYew

/-! There is no nontrivial rescaling of a variable base on the zero set at fixed input. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

lemma invariant [IsAlgClosed F] [CharZero F] {k : F} (u : k≠0)
    (t : ∀ n : F,G n=0 → G (k*n)=0) : k=1 := by
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-3:F) (by decide : 0<2)
  have h : z≠0 := by rintro rfl;norm_num at e
  have a := t ((z-1)/2) (by unfold G;linear_combination e / 4)
  have b := t ((-z-1)/2) (by unfold G;linear_combination e / 4)
  have j : k*z*(1-k)=0 := by
    unfold G at a b
    linear_combination a-b
  exact (sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_left (mul_ne_zero u h))).symm

def Scales (F : Type) [Field F] [Algebra F K] (x y : K) :=
  ∃ k : F,k≠0 ∧ y=algebraMap F K k*x

theorem rigid [IsAlgClosed F] [CharZero F] (t : Transcendental F x)
    (c : ∃ h : F,a*(x*y)^2=algebraMap F K h)
    (d : (a+1)*G x*G y=1) (e : (b+1)*G q*G r=1)
    (a₀ : Scales F a b) (q₀ : Scales F x q) (r₀ : Scales F y r) : q=x := by
  obtain ⟨_,i,j⟩ := a₀
  obtain ⟨_,k,l⟩ := q₀
  obtain ⟨_,m,n⟩ := r₀
  have h := invariant k (fun _ g => transport t c d e i j k l m n g)
  rw [l,h,map_one,one_mul]

#print axioms invariant
#print axioms Scales
#print axioms rigid
end
end SigmaYew

/-! Compare Taylor series of an eigenvector after two residue embeddings. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries SigmaContact
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}

def deriv (w : Flow F D) : Derivation ℚ K K :=
  .mk' D.toRatLinearMap (by
    intro x y
    change D (x*y)=x*D y+y*D x
    rw [w.prod,add_comm,mul_comm y])

def ser (w : Flow F D) (f : K →ₐ[F] L) : K →+* L⟦X⟧ :=
  SigmaGeometric.lift (deriv w) f.toRingHom

lemma value (w : Flow F D) (f : K →ₐ[F] L) (x : K) :
    coeff 0 (ser w f x)=f x :=
  SigmaGeometric.start (deriv w) f.toRingHom x

omit [Algebra ℚ K] in
lemma iter (w : Flow F D) (p : D x=s • x) (n : ℕ) :
    ∃ c : F,D^[n] x=c • x := by
  induction n with
  | zero => exact ⟨1,(one_smul _ x).symm⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := ih
    obtain ⟨d,g⟩ := w.smul c
    exact ⟨c*s+d,by rw [Function.iterate_succ_apply',h,g,p,smul_smul,add_smul]⟩

lemma pair (w : Flow F D) (p : D x=s • x) {l : L} (e : g x=l*f x) :
    ser w g x=C l*ser w f x := by
  ext n
  rw [coeff_C_mul]
  change coeff n (SigmaGeometric.taylor (deriv w) g.toRingHom x)=
    l*coeff n (SigmaGeometric.taylor (deriv w) f.toRingHom x)
  simp only [SigmaGeometric.taylor,coeff_mk]
  change g (D^[n] x)/(n.factorial:L) = l*(f (D^[n] x)/(n.factorial:L))
  obtain ⟨c,t⟩ := iter w p n
  rw [t,map_smul,map_smul,e]
  simp only [Algebra.smul_def]
  ring

#print axioms deriv
#print axioms ser
#print axioms value
#print axioms iter
#print axioms pair
end
end SigmaYew

/-! A nonstationary residue coordinate has a transcendental Taylor expansion. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries SigmaContact
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}

open IntermediateField
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U

def image (w : Flow F D) (f : K →ₐ[F] L) : K →+* U :=
  (toU).comp (ser w f)

omit [CharZero L] in
lemma constants (z : L) : algebraMap L U z=toU (C z) := by
  rw [IsScalarTower.algebraMap_apply L (PowerSeries L) U,PowerSeries.algebraMap_apply]
  rfl

lemma free [IsAlgClosed L] (w : Flow F D) (k : f (D x)≠0) :
    Transcendental L (image w f x) := by
  intro h
  let M := L⟮image w f x⟯
  let : Algebra.IsAlgebraic L M := isAlgebraic_adjoin_simple h.isIntegral
  have m : M=⊥ := eq_bot_of_isAlgClosed_of_isAlgebraic M
  have y : image w f x∈(⊥ : IntermediateField L U) := m ▸ mem_adjoin_simple_self _ _
  obtain ⟨b,l⟩ := mem_bot.mp y
  rw [constants] at l
  have j : C b=ser w f x := IsFractionRing.injective _ U l
  exact k (SigmaGeometric.detected (deriv w) f.toRingHom (by
    change derivative (ser w f x)=0
    rw [←j,derivative_C]))

lemma scaled (w : Flow F D) (p : D x=s • x)
    (e : f x=0 ↔ g x=0) :
    Scales L (image w f x) (image w g x) := by
  obtain ⟨l,u,h⟩ : ∃ l : L,l≠0 ∧ g x=l*f x := by
    by_cases t : f x=0
    · exact ⟨1,one_ne_zero,by rw [t,e.mp t,mul_zero]⟩
    exact ⟨g x/f x,div_ne_zero (mt e.mpr t) t,(div_mul_cancel₀ _ t).symm⟩
  refine ⟨l,u,?_⟩
  change toU (ser w g x)=algebraMap L U l*toU (ser w f x)
  rw [pair w p h,map_mul,constants]

#print axioms image
#print axioms constants
#print axioms free
#print axioms scaled
end
end SigmaYew

/-! A differential constant stays constant under the series map. A stable kernel maps to zero. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries SigmaContact
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U

def Preserved (D : K →+ K) (f : K →ₐ[F] L) := ∀ z,f z=0 → f (D z)=0

lemma vanish (w : Flow F D) (c : Preserved D f) (m : f x=0) :
    image w f x=0 := by
  have r (n : ℕ) : f (D^[n] x)=0 := by
    induction n with
    | zero => exact m
    | succ n h => rw [Function.iterate_succ_apply'];exact c _ h
  change toU (ser w f x)=0
  suffices s : ser w f x=0 by rw [s,map_zero]
  ext n
  rw [map_zero]
  change coeff n (SigmaGeometric.taylor (deriv w) f.toRingHom x)=0
  rw [SigmaGeometric.taylor,coeff_mk]
  change f (D^[n] x)/(n.factorial:L)=0
  rw [r,zero_div]

lemma same (w : Flow F D) (x : K) (h : D x=0) :
    image w f x=algebraMap L U (f x) := by
  rw [constants]
  exact congrArg toU (SigmaGeometric.atConstant (deriv w) f.toRingHom h)

lemma reflect (w : Flow F D) (e : image w f x=image w g x) :
    f x=g x := by
  have t : ser w f x=ser w g x := IsFractionRing.injective _ U e
  rw [←value w f x,t,value]

#print axioms Preserved
#print axioms vanish
#print axioms same
#print axioms reflect
end
end SigmaYew

/-! Two residue embeddings agreeing on the small field must agree on either moving base. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries SigmaContact
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U

lemma after (w : Flow F D) (d : Preserved D f)
    (o : f ((a+1)*G q*G r-1)=0) :
    (image w f a+1)*G (image w f q)*G (image w f r)=1 := by
  have h := vanish w d o
  simpa only [G,map_sub,map_mul,map_add,map_pow,map_one,sub_eq_zero] using h

lemma alone [IsAlgClosed L] (w : Flow F D) (p : D q=s • q) (i₀ : s≠0)
    {t j : F} (h : D r=t • r) (e : D a=j • a) (b : D (a*(q*r)^2)=0)
    (d : Preserved D f) (l : Preserved D g)
    (o : f ((a+1)*G q*G r-1)=0)
    (c : ∀ x : K,f x=0 ↔ g x=0) :
    f q=g q := by
  by_cases v : f q=0
  · exact v.trans ((c _).mp v).symm
  have z : f (D q)≠0 := by rw [p,map_smul];exact smul_ne_zero i₀ v
  apply reflect w
  symm
  refine rigid (free w z) ?_ (after w d o) (after w l ((c _).mp o))
    (scaled w e (c _)) (scaled w p (c _)) (scaled w h (c _))
  exact ⟨_,by rw [←map_mul,←map_pow,←map_mul,same w _ b]⟩

#print axioms after
#print axioms alone
end
end SigmaYew

/-! Linear tests on the tensor square of a field recover the original scalar subfield. -/

namespace SigmaYew
noncomputable section
open scoped Classical TensorProduct
open Algebra.TensorProduct
variable {F R : Type} [Field F] [Field R] [Algebra F R] {x : R}
local notation "T" => R ⊗[F] R
local notation "i₁" => (includeLeft : R →ₐ[F] T)
local notation "i₂" => (includeRight : R →ₐ[F] T)

def probe (f : R →ₗ[F] F) : T →ₗ[F] R :=
  TensorProduct.lift ((LinearMap.lsmul F R).comp f)

lemma simple (f : R →ₗ[F] F) (a b : R) :
    probe f (a ⊗ₜ[F] b)=f a • b := by
  rw [probe,TensorProduct.lift.tmul];rfl

lemma left (h : Transcendental F x) :
    ∃ f : R →ₗ[F] F,∀ n : ℕ,f (x^n)= (0:F)^n := by
  let a := Polynomial.aeval (R:=F) x
  obtain ⟨g,t⟩ := a.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp h))
  refine ⟨(Polynomial.aeval (R:=F) (0:F)).toLinearMap.comp g,fun n => ?_⟩
  have k : g (x^n)=Polynomial.X^n := by
    have m := LinearMap.congr_fun t (Polynomial.X^n)
    simpa only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,a,map_pow,Polynomial.aeval_X,
      LinearMap.id_apply] using m
  simp only [LinearMap.comp_apply,k,AlgHom.toLinearMap_apply,map_pow,Polynomial.aeval_X]

#print axioms probe
#print axioms simple
#print axioms left
end
end SigmaYew

/-! Vanishing of a power of the scalar difference forces algebraicity. -/

namespace SigmaYew
noncomputable section
open scoped Classical TensorProduct
open Algebra.TensorProduct
variable {F R : Type} [Field F] [Field R] [Algebra F R] {x : R}
local notation "T" => R ⊗[F] R
local notation "i₁" => (includeLeft : R →ₐ[F] T)
local notation "i₂" => (includeRight : R →ₐ[F] T)

lemma test_pow (f : R →ₗ[F] F) (k : ∀ n : ℕ,f (x^n)=(0:F)^n)
    (n d : ℕ) (b : R) :
    probe f (((x^d) ⊗ₜ[F] b)*(i₂ x-i₁ x)^n)= (0:F)^d • (b*x^n) := by
  induction n generalizing d b with
  | zero => simp only [pow_zero,mul_one,simple,k]
  | succ n ih =>
    simp only [includeRight_apply,includeLeft_apply] at ih
    rw [pow_succ',←mul_assoc,mul_sub,sub_mul,includeRight_apply,includeLeft_apply,
      tmul_mul_tmul,tmul_mul_tmul,mul_one,mul_one,←pow_succ,map_sub,ih,ih,
      zero_pow (Nat.succ_ne_zero d),zero_smul,sub_zero,mul_assoc,←pow_succ']

lemma dependent (n : IsNilpotent (i₂ x-i₁ x)) : IsAlgebraic F x := by
  by_contra h
  obtain ⟨f,u⟩ := left h
  obtain ⟨m,w⟩ := n
  have e := test_pow f u m 0 1
  rw [w,mul_zero,map_zero,pow_zero,one_smul,one_mul] at e
  have a := eq_zero_of_pow_eq_zero e.symm
  exact h (a.symm ▸ isAlgebraic_zero)

lemma descend (t : i₂ x=i₁ x) : ∃ y : F,x=algebraMap F R y := by
  obtain ⟨g,h⟩ := (Algebra.linearMap F R).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F R).injective)
  have y : g 1=1 := by simpa using LinearMap.congr_fun h 1
  refine ⟨g x,?_⟩
  have j := congrArg (probe g) t
  simpa only [includeLeft_apply,includeRight_apply,simple,y,Algebra.smul_def,mul_one,map_one,one_mul] using j

#print axioms test_pow
#print axioms dependent
#print axioms descend
end
end SigmaYew

/-! Separable roots differing by a nilpotent coincide, giving descent over any characteristic zero field. -/

namespace SigmaYew
noncomputable section
open scoped Classical TensorProduct
open Algebra.TensorProduct
variable {F R : Type} [Field F] [Field R] [Algebra F R] {x : R}
local notation "T" => R ⊗[F] R
local notation "i₁" => (includeLeft : R →ₐ[F] T)
local notation "i₂" => (includeRight : R →ₐ[F] T)

open Polynomial

lemma unique_root {A : Type} [CommRing A] [Algebra R A] {z : A}
    {p : R[X]} (t : p.Separable) (h : p.eval x=0) (g : aeval z p=0)
    (l : IsNilpotent (z-algebraMap R A x)) : z=algebraMap R A x := by
  obtain ⟨q,i⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from h)
  rw [i] at t g
  have u : q.eval x≠0 := by
    obtain ⟨c,d,j⟩ := t.isCoprime
    have r := congrArg (eval x) j
    intro e
    simp [e] at r
  have r : IsUnit (aeval (algebraMap R A x) q) := by
    rw [aeval_algebraMap_apply,←eval_map_algebraMap]
    change IsUnit (algebraMap R A ((q.map (RingHom.id R)).eval x))
    rw [Polynomial.map_id]
    exact (isUnit_iff_ne_zero.mpr u).map _
  have k := isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub r l
  rw [map_mul,map_sub,aeval_X,aeval_C] at g
  exact sub_eq_zero.mp (k.mul_left_inj.mp (g.trans (zero_mul _).symm))

#print axioms unique_root
end
end SigmaYew

/-! A nilpotent difference of the two coordinates on the tensor square descends. -/

namespace SigmaYew
noncomputable section
open scoped Classical TensorProduct
open Algebra.TensorProduct
variable {F R : Type} [Field F] [Field R] [Algebra F R] {x : R}
local notation "T" => R ⊗[F] R
local notation "i₁" => (includeLeft : R →ₐ[F] T)
local notation "i₂" => (includeRight : R →ₐ[F] T)

open Polynomial

theorem scalar [CharZero F] (n : IsNilpotent (i₂ x-i₁ x)) :
    ∃ y : F,x=algebraMap F R y := by
  have h := (dependent n).isIntegral
  let p := (minpoly F x).map (algebraMap F R)
  have e : p.eval x=0 := by unfold p;rw [eval_map_algebraMap,minpoly.aeval]
  have k : aeval (i₂ x) p=0 := by
    unfold p
    rw [aeval_map_algebraMap,aeval_algHom_apply,minpoly.aeval,map_zero]
  exact descend (unique_root (p:=p) (minpoly.irreducible h).separable.map e k n)

#print axioms scalar
end
end SigmaYew

/-! If two maps to any common algebraically closed extension always agree at one element, it belongs to the base field. -/

namespace SigmaYew
noncomputable section
open scoped Classical TensorProduct
open Algebra.TensorProduct
variable {F R : Type} [Field F] [Field R] [Algebra F R] {x : R}
local notation "T" => R ⊗[F] R
local notation "i₁" => (includeLeft : R →ₐ[F] T)
local notation "i₂" => (includeRight : R →ₐ[F] T)

def Fixed (F : Type) [Field F] [Algebra F R] (x : R) :=
  ∀ (L : Type) [Field L] [CharZero L] [Algebra F L] [IsAlgClosed L]
    (i j : R →ₐ[F] L),i x=j x

theorem rational [CharZero F] (w : Fixed F x) : ∃ y : F,x=algebraMap F R y := by
  apply scalar
  rw [←mem_nilradical,nilradical_eq_sInf,Ideal.mem_sInf]
  intro I h
  have : I.IsPrime := h
  let A := T ⧸ I
  let E := FractionRing A
  let L := AlgebraicClosure E
  let i := Ideal.Quotient.mkₐ F I
  let j : A →ₐ[F] E := IsScalarTower.toAlgHom F A E
  let k : E →ₐ[F] L := IsScalarTower.toAlgHom F E L
  have f : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have t := w L (k.comp (j.comp (i.comp i₂))) (k.comp (j.comp (i.comp i₁)))
  have z : j (i (i₂ x))=j (i (i₁ x)) := k.injective t
  have q : i (i₂ x)=i (i₁ x) := IsFractionRing.injective A E z
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_sub i _ _).trans (sub_eq_zero.mpr q))

#print axioms Fixed
#print axioms rational
end
end SigmaYew

/-! The base at a preserved prime is defined over the differential coefficient field. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries SigmaContact
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}

omit [Algebra ℚ K] [CharZero L] in
lemma preserved_map (h : ∀ z,φ z=0 → φ (D z)=0)
    (i : R →ₐ[F] L) : Preserved D (i.comp φ) := by
  intro z g
  exact (map_eq_zero i).mpr (h _ ((map_eq_zero i).mp g))

lemma fixed_coord [CharZero F] (w : Flow F D) (p : D q=s • q) (i₀ : s≠0)
    {t j : F} (h : D r=t • r) (e : D a=j • a) (b : D (a*(q*r)^2)=0)
    (d : ∀ z,φ z=0 → φ (D z)=0)
    (o : φ ((a+1)*G q*G r-1)=0) : ∃ c : F,φ q=algebraMap F R c := by
  apply rational
  intro L _ _ _ _ i k
  exact alone (f:=i.comp φ) (g:=k.comp φ) (q:=q) (a:=a) (r:=r) w p i₀ h e b (preserved_map d i) (preserved_map d k)
    (by simp only [AlgHom.comp_apply,o,map_zero]) fun z => by simp only [AlgHom.comp_apply,_root_.map_eq_zero]

omit [Algebra ℚ K] in
lemma steady (w : Flow F D) (p : D q=q) (u : D r=s • r) (h : D a=(-2*(1+s)) • a) :
    D (a*(q*r)^2)=0 := by
  rw [pow_two,w.prod,w.prod,w.prod,p,u,h]
  simp only [Algebra.smul_def,map_mul,map_neg,map_add,map_one,map_ofNat]
  ring

#print axioms preserved_map
#print axioms fixed_coord
#print axioms steady
end
end SigmaYew

/-! All three entries at a stable prime are residues of elements of the small field. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}

theorem residues [CharZero F] (w : Flow F D) (p : D q=q)
    (s₀ : s≠0) (h : D r=s • r) (e : D a=(-2*(1+s)) • a)
    (d : ∀ z,φ z=0 → φ (D z)=0)
    (o : φ (output a q r)=0) :
    (∃ c : F,φ q=algebraMap F R c) ∧
    (∃ c : F,φ r=algebraMap F R c) ∧
    (∃ c : F,φ a=algebraMap F R c) := by
  have t : D q=(1:F) • q := by rw [p,one_smul]
  have j := steady w p h e
  have o' : φ ((a+1)*G r*G q-1)=0 := by rw [mul_right_comm];exact o
  obtain ⟨c,f⟩ := fixed_coord w t one_ne_zero h e j d o
  obtain ⟨l,i⟩ := fixed_coord w h s₀ t e (by rw [mul_comm r q];exact j) d o'
  refine ⟨⟨_,f⟩,⟨_,i⟩, (G c*G l)⁻¹-1,?_⟩
  change φ ((a+1)*(q^2+q+1)*(r^2+r+1)-1)=0 at o
  simp only [map_sub,map_add,map_mul,map_pow,map_one,f,i,sub_eq_zero,mul_assoc] at o
  rw [map_sub,map_inv₀,map_one,map_mul]
  simp only [G,map_pow,map_add,map_one]
  exact eq_sub_iff_add_eq.mpr (eq_inv_of_mul_eq_one_left o)

#print axioms residues
end
end SigmaYew

/-! The two terms away from a root have bounded relative first variation. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

def Tip (ν : Valuation K Γ) (a b y z : K) :=
  (a=0 ∨ ν a=ν b) ∧ (y=0 ∨ ν y=ν z) ∧ ν b*ν z^2=1

lemma tip (t : Tip ν a b y z) (h : 1<ν (a+1)*ν (G y)) :
    ν b≤ν (a+1) ∧ ν ((y+y+1)*z)≤ν (G y) := by
  obtain ⟨r,i,f⟩ := t
  have l : ν y≤ν z := by rcases i with i|i; simp [i];exact i.le
  have m : ν a≤ν b := by rcases r with r|r;simp [r];exact r.le
  rw [map_mul]
  by_cases k : 1<ν a
  · have j : ν z<1 := by
      by_contra! g
      exact k.not_ge ((m.trans (le_mul_of_one_le_right zero_le (one_le_pow₀ g))).trans f.le)
    have v := l.trans_lt j
    rw [large ν k,tiny ν v]
    refine ⟨(r.resolve_left fun x => by simp [x] at k).ge,?_⟩
    exact (mul_le_of_le_one_right zero_le j.le).trans
      ((ν.map_add _ _).trans (max_le ((ν.map_add _ _).trans (max_le v.le v.le)) (map_one ν).le))
  have w : 1<ν y := by
    by_contra! g
    exact h.not_ge ((mul_le_of_le_one_right zero_le (bound ν g)).trans
      ((ν.map_add _ _).trans (max_le (le_of_not_gt k) (map_one ν).le)))
  have v : ν b<1 := by
    by_contra! a
    exact (one_lt_pow₀ (w.trans_le l) (by decide : (2:ℕ)≠0)).not_ge
      ((le_mul_of_one_le_left zero_le a).trans f.le)
  have eq := i.resolve_left (fun x => by simp [x] at w)
  rw [small ν (m.trans_lt v),big ν w,←eq,pow_two]
  refine ⟨v.le,mul_le_mul_of_nonneg_right ?_ zero_le⟩
  exact (ν.map_add _ _).trans (max_le ((ν.map_add _ _).trans (max_le le_rfl le_rfl))
    ((map_one ν).le.trans w.le))

#print axioms Tip
#print axioms tip
end
end SigmaYew

/-! A first order direction with these three valuation bounds cannot be tangent. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

def Tangent {S : Type} [CommRing S] (a x y b z : S) :=
  b*G x*G y+(a+1)*(x+x+1)*G y+(a+1)*G x*((y+y+1)*z)

lemma clash (t : Tip ν a b y z) (h : 1<ν (a+1)*ν (G y))
    (m : ν (x+x+1)=1) (p : ν (G x)<1) : Tangent a x y b z≠0 := by
  obtain ⟨c,d⟩ := tip ν t h
  intro e
  have f : (a+1)*G y*(x+x+1) = -(G x*(b*G y+(a+1)*((y+y+1)*z))) := by
    unfold Tangent at e
    linear_combination e
  have g : ν (b*G y+(a+1)*((y+y+1)*z))≤ν (a+1)*ν (G y) := by
    refine (ν.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_right c zero_le
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_left d zero_le
  have j := congrArg ν f
  rw [map_mul,map_mul,m,mul_one,Valuation.map_neg,map_mul] at j
  exact (mul_lt_of_lt_one_left (lt_trans zero_lt_one h) p).not_ge
    (j.le.trans (mul_le_mul_of_nonneg_left g zero_le))

#print axioms Tangent
#print axioms clash
end
end SigmaYew

/-! At a place above a root the quadratic has positive order and its derivative is a unit. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

lemma critical [IsAlgClosed F] [CharZero F] (t : Transcendental F x) :
    ∃ B : ValuationSubring K,
      (∀ u : F,u≠0 → B.valuation (algebraMap F K u)=1) ∧
      B.valuation x=1 ∧ B.valuation (x+x+1)=1 ∧ B.valuation (G x)<1 := by
  obtain ⟨w,e⟩ := IsAlgClosed.exists_pow_nat_eq (-3:F) (by decide : 0<2)
  let c := (w-1)/2
  have p : G c=0 := by unfold G c;linear_combination e / 4
  have h : c≠0 := by intro d; simp [d,G] at p
  have j : c+c+1≠0 := by
    rw [show c+c+1=w by unfold c;ring]
    rintro rfl
    norm_num at e
  obtain ⟨B,l,f⟩ := place t c
  let ν := B.valuation
  refine ⟨B,l,near ν f (l _ h),near ν ?_ (l _ j),?_⟩
  · rw [map_add,map_add,map_one,show x+x+1-(algebraMap F K c+algebraMap F K c+1)=
      (x-algebraMap F K c)+(x-algebraMap F K c) by ring]
    exact ν.map_add_lt f f
  · have u := close ν f (l _ h)
    rw [show G (algebraMap F K c)=algebraMap F K (G c) by simp [G],p,map_zero,sub_zero] at u
    exact u

#print axioms critical
end
end SigmaYew

/-! A constant directional variation is incompatible with the product identity. -/

namespace SigmaYew
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)

def Flat (F : Type) [Field F] [Algebra F K] (v : K) := ∃ t : F,v=algebraMap F K t

lemma ident (l : ∀ u : F,u≠0 → ν (algebraMap F K u)=1)
    (u : Flat F v) (d : v≠0) : ν v=1 := by
  obtain ⟨k,rfl⟩ := u
  exact l k ((_root_.map_ne_zero _).mp d)

theorem transverse [IsAlgClosed F] [CharZero F] (t : Transcendental F x)
    (d : (a+1)*G x*G y=1) (m : b≠0) (n : z≠0)
    (p : Flat F (b*z^2*x^5)) (q : Flat F (a*z^2*x^4)) (r : Flat F (b*y^2*x^3)) :
    Tangent a x y b z≠0 := by
  obtain ⟨B,l,f,i,g⟩ := critical t
  let ν := B.valuation
  have e := congrArg ν d
  rw [map_mul,map_mul,map_one,mul_right_comm] at e
  have h : 1<ν (a+1)*ν (G y) := by
    by_contra! s
    exact g.not_ge (e.ge.trans (mul_le_of_le_one_left zero_le s))
  have u : x≠0 := t.ne_zero
  have k := ident ν l p (by exact mul_ne_zero (mul_ne_zero ‹_› (pow_ne_zero _ ‹_›)) (pow_ne_zero _ u))
  rw [map_mul,map_mul,map_pow,map_pow,f,one_pow,mul_one] at k
  refine clash ν ⟨or_iff_not_imp_left.mpr fun w => ?_,or_iff_not_imp_left.mpr fun w => ?_,k⟩ h i g
  · have j := ident ν l q (by exact mul_ne_zero (mul_ne_zero ‹_› (pow_ne_zero _ ‹_›)) (pow_ne_zero _ u))
    rw [map_mul,map_mul,map_pow,map_pow,f,one_pow,mul_one] at j
    exact mul_right_cancel₀ (pow_ne_zero _ ((_root_.map_ne_zero _).mpr n)) (j.trans k.symm)
  · have j := ident ν l r (by exact mul_ne_zero (mul_ne_zero ‹_› (pow_ne_zero _ ‹_›)) (pow_ne_zero _ u))
    rw [map_mul,map_mul,map_pow,map_pow,f,one_pow,mul_one] at j
    exact (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp
      (mul_left_cancel₀ ((_root_.map_ne_zero _).mpr m) (j.trans k.symm))

#print axioms Flat
#print axioms ident
#print axioms transverse
end
end SigmaYew

/-! Three weighted factors with total logarithmic rate zero give a constant Laurent series. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U
variable {b z : K} {h p : F}

lemma mono (w : Flow F D) {e : F} {i : ℕ} (cx : D x=p • x)
    (cy : D y=h • y) (cz : D z=e • z) (d : e+2*h+i*p=0) :
    Flat L (image w f z*image w f y^2*image w f x^i) := by
  have b : D (z*y^2*x^i)=0 := by
    rw [w.combine (w.combine cz (w.weight _ _ cy 2)) (w.weight _ _ cx i)]
    norm_num only [Nat.cast_ofNat,d,zero_smul]
  refine ⟨f (z*y^2*x^i),?_⟩
  rw [←map_pow,←map_pow,←map_mul,←map_mul,same w _ b]

lemma seen (w : Flow F D) (j : f x≠0) : image w f x≠0 := by
  intro e
  have t : ser w f x=0 := IsFractionRing.injective _ U (e.trans (map_zero toU).symm)
  exact j (by rw [←value w f x,t,map_zero])

#print axioms mono
#print axioms seen
end
end SigmaYew

/-! A differential direction with the indicated rates is transverse even after reduction. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U
variable {b z : K} {h p : F}

lemma obstruct [IsAlgClosed L] (w : Flow F D) (d : Preserved D f)
    (cx : D x=p • x) (cy : D y=h • y)
    (ca : D a=(-2*(p+h)) • a) (cb : D b=(-2*(p+h)-p) • b)
    (cz : D z=(h-p) • z) (m : p≠0) (i : f x≠0) (j : f b≠0) (k : f z≠0)
    (o : f ((a+1)*G x*G y-1)=0) : f (Tangent a x y b z)≠0 := by
  have g : f (D x)≠0 := by rw [cx,map_smul];exact smul_ne_zero m i
  have l := transverse (F:=L) (K:=U) (a:=image w f a) (x:=image w f x)
    (y:=image w f y) (b:=image w f b) (z:=image w f z) (free w g) (after w d o) (seen w j) (seen w k)
    (mono (i:=5) (f:=f) w cx cz cb (by norm_num;ring)) (mono (i:=4) (f:=f) w cx cz ca (by norm_num;ring))
    (mono (i:=3) (f:=f) w cx cy cb (by norm_num;ring))
  intro t
  apply l
  simpa only [Tangent,G,map_add,map_pow,map_mul,map_one] using vanish w d t

#print axioms obstruct
end
end SigmaYew

/-! The exact difference quotient reduces to the directional derivative. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
variable {b z : K} {h p : F}

def divided (q r A Q R b z : K) :=
  b*G q*G r+(A+1)*(q+Q+1)*G r+(A+1)*G Q*((r+R+1)*z)

lemma expand {A Q R : K} (d : a-A=b*(q-Q)) (l : r-R=z*(q-Q)) :
    (a+1)*G q*G r-(A+1)*G Q*G R=(q-Q)*divided q r A Q R b z := by
  have k : G r-G R=(q-Q)*((r+R+1)*z) := by
    unfold G
    linear_combination (r+R+1)*l
  have m : G q-G Q=(q-Q)*(q+Q+1) := by unfold G;ring
  unfold divided
  linear_combination G q*G r*d+(A+1)*G r*m+(A+1)*G Q*k

#print axioms divided
#print axioms expand
end
end SigmaYew

/-! Both the product identity and the three rate equations hold for the lifted residues. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
variable {b z : K} {h p : F}

lemma lift_rate (w : Flow F D) (d : ∀ z,φ z=0 → φ (D z)=0)
    (cx : D x=p • x) {u : F} (g : φ x=algebraMap F R u) :
    D (algebraMap F K u)=p • (algebraMap F K u) := by
  obtain ⟨v,hv⟩ := w.scalar u
  have k := d (x-algebraMap F K u) (by rw [map_sub,g,AlgHom.commutes,sub_self])
  rw [map_sub,cx,hv,map_sub,sub_eq_zero,map_smul,g,AlgHom.commutes,
    Algebra.smul_def,←map_mul] at k
  rw [hv,Algebra.smul_def,←map_mul,(algebraMap F R).injective k]

lemma lift_out (φ : K →ₐ[F] R)
    {A Q R' : F} (la : φ a=algebraMap F R A)
    (lq : φ q=algebraMap F R Q) (lr : φ r=algebraMap F R R')
    (o : φ ((a+1)*G q*G r-1)=0) :
    (algebraMap F K A+1)*G (algebraMap F K Q)*G (algebraMap F K R')=1 := by
  have e : (A+1)*G Q*G R'=1 := by
    apply (algebraMap F R).injective
    simpa only [G,map_sub,map_add,map_mul,map_pow,map_one,sub_eq_zero,la,lq,lr] using o
  simpa only [G,map_add,map_mul,map_pow,map_one] using congrArg (algebraMap F K) e

#print axioms lift_rate
#print axioms lift_out
end
end SigmaYew

/-! Equal simple orders give a direction with a computable weight and vanishing first variation. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
variable {b z : K} {h p : F}

lemma quotient [IsDomain K] (w : Flow F D)
    (k : x≠0) (cx : D x=p • x) (cy : D y=h • y) (e : y=z*x) :
    D z=(h-p) • z := by
  have a := cy
  rw [e,w.prod,cx,mul_smul_comm] at a
  apply mul_right_cancel₀ k
  rw [sub_smul,sub_mul,smul_mul_assoc,smul_mul_assoc,eq_sub_iff_add_eq]
  exact a

lemma tangent_mod {A Q T : K}
    (lq : φ q=φ Q) (lr : φ r=φ T) (o : (A+1)*G Q*G T=1)
    (d : a-A=b*(q-Q)) (l : r-T=z*(q-Q))
    (m : ∀ u : K, (a+1)*G q*G r-1=(q-Q)*u → φ u=0) :
    φ (Tangent A Q T b z)=0 := by
  have e := expand d l
  rw [o] at e
  simpa only [divided,Tangent,G,map_add,map_mul,map_pow,map_one,lq,lr] using m _ e

#print axioms quotient
#print axioms tangent_mod
end
end SigmaYew

/-! Two generators of the residue ideal have a unit as their ratio. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
variable {b z : K} {h p : F}

def First (φ : K →ₐ[F] R) (x : K) :=
  ∀ t : F,φ x=algebraMap F R t → x-algebraMap F K t≠0 ∧
    ∀ y : K,φ y=0 → x-algebraMap F K t∣y

def Deeper (φ : K →ₐ[F] R) (x v : K) :=
  ∀ t : F,φ x=algebraMap F R t → ∀ z : K,v=(x-algebraMap F K t)*z → φ z=0

lemma difference {c : F} (g : φ x=algebraMap F R c) : φ (x-algebraMap F K c)=0 := by
  rw [map_sub,g,AlgHom.commutes,sub_self]

lemma first_ratio [IsDomain K] (i : First φ x) (j : First φ y) {c d : F}
    (g : φ x=algebraMap F R c) (l : φ y=algebraMap F R d) :
    ∃ z : K,φ z≠0 ∧ y-algebraMap F K d=z*(x-algebraMap F K c) := by
  obtain ⟨z,e⟩ := (i _ g).2 _ (difference l)
  obtain ⟨t,m⟩ := (j _ l).2 _ (difference g)
  refine ⟨z,?_,e.trans (mul_comm _ _)⟩
  have k : 1=z*t := by
    apply mul_left_cancel₀ (i _ g).1
    rw [mul_one,←mul_assoc,←e]
    exact m
  intro f
  have v := congrArg φ k
  simp [f] at v

#print axioms First
#print axioms Deeper
#print axioms difference
#print axioms first_ratio
end
end SigmaYew

/-! Pass to the algebraic closure of the residue field to detect a nonzero tangent. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U
variable {b z : K} {h p : F}

lemma visible [CharZero F] (w : Flow F D) (d : ∀ z,φ z=0 → φ (D z)=0)
    (cx : D x=p • x) (cy : D y=h • y)
    (ca : D a=(-2*(p+h)) • a) (cb : D b=(-2*(p+h)-p) • b)
    (cz : D z=(h-p) • z) (m : p≠0) (i : φ x≠0) (j : φ b≠0) (k : φ z≠0)
    (o : (a+1)*G x*G y=1) : φ (Tangent a x y b z)≠0 := by
  let _ : CharZero R := Algebra.charZero_of_charZero F R
  let L := AlgebraicClosure R
  let f : R →ₐ[F] L := IsScalarTower.toAlgHom F R L
  have g : ∀ u : K, (f.comp φ) u≠0 ↔ φ u≠0 := fun u => by
    simp only [AlgHom.comp_apply,ne_eq,_root_.map_eq_zero]
  exact (g _).mp (obstruct w (preserved_map d f) cx cy ca cb cz m ((g _).mpr i) ((g _).mpr j)
    ((g _).mpr k) (by rw [o,sub_self,map_zero]))

#print axioms visible
end
end SigmaYew

/-! If one base is a unit, its residue cannot lift to the coefficient field along with both other residues. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U
variable {b z : K} {h p : F}

omit [Algebra ℚ K] in
lemma delta {c : F} (cx : D x=p • x) (cr : D (algebraMap F K c)=p • (algebraMap F K c)) :
    D (x-algebraMap F K c)=p • (x-algebraMap F K c) := by rw [map_sub,cx,cr,smul_sub]

theorem conflict [CharZero F] [IsDomain K]
    (w : Flow F D) (d : ∀ z,φ z=0 → φ (D z)=0)
    (cx : D q=p • q) (cy : D r=h • r) (ca : D a=(-2*(p+h)) • a)
    (m : p≠0) (i : φ q≠0)
    (ia : First φ a) (ix : First φ q) (iy : First φ r)
    {A Q T : F} (la : φ a=algebraMap F R A)
    (lq : φ q=algebraMap F R Q) (lr : φ r=algebraMap F R T)
    (o : φ (output a q r)=0) (u : Deeper φ q (output a q r)) : False := by
  obtain ⟨b,j,eb⟩ := first_ratio ix ia lq la
  obtain ⟨z,k,ez⟩ := first_ratio ix iy lq lr
  have aw := lift_rate w d ca la
  have qw := lift_rate w d cx lq
  have rw' := lift_rate w d cy lr
  have cb := quotient w (ix _ lq).1 (delta cx qw) (delta ca aw) eb
  have cz := quotient w (ix _ lq).1 (delta cx qw) (delta cy rw') ez
  have t := lift_out φ la lq lr o
  have e : φ q=φ (algebraMap F K Q) := by rw [lq,AlgHom.commutes]
  have f : φ r=φ (algebraMap F K T) := by rw [lr,AlgHom.commutes]
  exact visible w d qw rw' aw cb cz m (e ▸ i) j k t (tangent_mod e f t eb ez (u _ lq))

#print axioms delta
#print axioms conflict
end
end SigmaYew

/-! A double zero at a simple residue split forces the logarithmic flow to move the prime. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U
variable {b z : K} {h p : F}

theorem moving [CharZero F] [IsDomain K]
    (w : Flow F D) (p : D q=q) (s₀ : s≠0) (h : D r=s • r) (e : D a=(-2*(1+s)) • a)
    (i : φ q≠0 ∨ φ r≠0)
    (ia : First φ a) (ix : First φ q) (iy : First φ r)
    (o : φ (output a q r)=0)
    (u : Deeper φ q (output a q r)) (v : Deeper φ r (output a q r)) :
    ∃ t : K,φ t=0 ∧ φ (D t)≠0 := by
  by_contra! d
  obtain ⟨⟨Q,lq⟩,⟨T,lr⟩,⟨A,la⟩⟩ := residues w p s₀ h e d o
  have q' : D q=(1:F) • q := by rw [one_smul,p]
  rcases i with i|i
  · exact conflict w d q' h e one_ne_zero i ia ix iy la lq lr o u
  have c : output a r q=output a q r := by unfold output;rw [mul_right_comm]
  rw [add_comm (1:F)] at e
  exact conflict w d h q' e s₀ i ia iy ix la lr lq (c.symm ▸ o) (c.symm ▸ v)

#print axioms moving
end
end SigmaYew

/-! The residue multiplicity bound now always gives an actual polynomial relation. -/

namespace SigmaYew
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U
variable {b z : K} {h p : F}

theorem relation [CharZero F] [IsDomain K]
    (w : Flow F D) (ch : ∀ x y : K,x∣y ∨ y∣x) (uv : ∀ x,φ x≠0 → IsUnit x)
    (p : D q=q) (s₀ : s≠0) (s₁ : 1+s≠0) (h : D r=s • r) (e : D a=(-2*(1+s)) • a)
    (i : φ q≠0 ∨ φ r≠0)
    (ia : First φ a) (ix : First φ q) (iy : First φ r)
    (o : φ (output a q r)=0) (l : φ (D (output a q r))=0)
    (u : Deeper φ q (output a q r)) (v : Deeper φ r (output a q r))
    (g : ∀ b∈SigmaContact.box F a q r 72,b≠0 → ∀ t,φ t=0 → ¬t^217∣b) :
    ¬LinearIndependent F (SigmaContact.powers a q r 72) := by
  let _ : CharZero R := Algebra.charZero_of_charZero F R
  obtain ⟨t,z,m⟩ := moving w p s₀ h e i ia ix iy o u v
  apply SigmaContact.dependence w s₁ e p h o l _ z m
  intro b b₀ n
  exact SigmaEcho.divide (fun _ k => SigmaEcho.generator w ch uv m k) _ (g _ b₀ n t z)

#print axioms relation
end
end SigmaYew
