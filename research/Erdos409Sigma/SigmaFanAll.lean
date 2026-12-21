import Mathlib

/-! Specialize a transcendental function in a finitely generated domain while avoiding the zeros of a prescribed nonzero element. -/

namespace SigmaMirror
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → K} {i j : ℕ}

open PrimeSpectrum

theorem specialize [Algebra.FiniteType K R] (tr : Transcendental K u)
    (infinite : (Set.range h).Infinite) (nz : z ≠ 0) :
    ∃ i : ℕ, ∃ I : Ideal R, I.IsPrime ∧ u - algebraMap K R (h i) ∈ I ∧ z ∉ I := by
  let := (aeval (R := K) u).toRingHom.toAlgebra
  have eq (f : K[X]) : algebraMap K[X] R f = aeval u f := rfl
  have : IsScalarTower K K[X] R := IsScalarTower.of_algebraMap_eq fun a => by
    rw [eq, algebraMap_eq, aeval_C]
  have : Module.IsTorsionFree K[X] R :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp tr)
  have : Algebra.FiniteType K[X] R :=
    Algebra.FiniteType.of_restrictScalars_finiteType K K[X] R
  have : Algebra.FinitePresentation K[X] R := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  let p : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let f := PrimeSpectrum.comap (algebraMap K[X] R)
  have hp : p ∈ basicOpen z := (mem_basicOpen z p).mpr nz
  have ho : IsOpen (f '' (basicOpen z : Set (PrimeSpectrum R))) :=
    isOpenMap_comap_of_hasGoingDown_of_finitePresentation _ (basicOpen z).2
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hx, hs⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open (Set.mem_image_of_mem f hp) ho
  have ng : g ≠ 0 := by
    intro j
    apply (mem_basicOpen g (f p)).mp hx
    rw [j]
    exact Ideal.zero_mem _
  obtain ⟨a,⟨i,rfl⟩,ha⟩ := infinite.exists_notMem_finite (finite_setOfPred_isRoot ng)
  let q : PrimeSpectrum K[X] := ⟨RingHom.ker (evalRingHom (h i)),RingHom.ker_isPrime _⟩
  obtain ⟨y,hy,hyq⟩ := hs ((mem_basicOpen g q).mpr ha)
  refine ⟨i,y.asIdeal,y.isPrime,?_,(mem_basicOpen z y).mp hy⟩
  have hq : X - C (h i) ∈ (f y).asIdeal := by
    rw [hyq]
    change eval (h i) (X - C (h i)) = 0
    simp
  change aeval u (X - C (h i)) ∈ y.asIdeal at hq
  simpa using hq

#print axioms specialize
end
end SigmaMirror

/-! Conjugate pairs in the quadratic extension obtained by adjoining a nontrivial cube root of unity. -/

namespace SigmaMirror
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → K} {i j : ℕ}
variable {v w x y a d r : R}
variable {J : Ideal R}

def Cubic (z : R) : Prop := z^2 + z + 1 = 0

lemma Cubic.cube (e : Cubic z) : z^3 = 1 := by
  unfold Cubic at e
  linear_combination (z-1)*e

lemma Cubic.sq (e : Cubic z) : Cubic (z^2) := by
  unfold Cubic at *
  linear_combination (z^2-z+1)*e

lemma Cubic.four (e : Cubic z) : (z^2)^2 = z := by
  linear_combination z*e.cube

lemma Cubic.map {S : Type*} [CommRing S] (e : Cubic z) (f : R →+* S) : Cubic (f z) := by
  simpa [Cubic] using congrArg f (show z^2+z+1=0 from e)

lemma Cubic.factor (e : Cubic z) (x b : R) :
    x^2+x*b+b^2 = (x-z*b)*(x-z^2*b) := by
  unfold Cubic at e
  linear_combination x*b*e-b^2*((z-1)*e)

def Twins (K : Type*) [Field K] [Algebra K R] (z x y : R) : Prop :=
  ∃ c d : K, x = algebraMap K R c + algebraMap K R d*z ∧
    y = algebraMap K R c + algebraMap K R d*z^2

lemma Twins.scalar (z : R) (c : K) : Twins K z (algebraMap K R c) (algebraMap K R c) :=
  ⟨c,0,by simp,by simp⟩

lemma Twins.root (K : Type*) [Field K] [Algebra K R] (z : R) : Twins K z z (z^2) :=
  ⟨0,1,by simp,by simp⟩

lemma Twins.add (h : Twins K z x y) (g : Twins K z a d) : Twins K z (x+a) (y+d) := by
  obtain ⟨c,e,rfl,rfl⟩ := h
  obtain ⟨f,i,rfl,rfl⟩ := g
  exact ⟨c+f,e+i,by simp only [map_add];ring,by simp only [map_add];ring⟩

lemma Twins.mul (h : Twins K z x y) (g : Twins K z a d) (e : Cubic z) :
    Twins K z (x*a) (y*d) := by
  obtain ⟨c,m,rfl,rfl⟩ := h
  obtain ⟨f,k,rfl,rfl⟩ := g
  have e' := e.sq
  unfold Cubic at e e'
  refine ⟨c*f-m*k,c*k+m*f-m*k,?_,?_⟩ <;> simp only [map_add,map_mul,map_sub]
  · linear_combination (algebraMap K R m)*(algebraMap K R k)*e
  · linear_combination (algebraMap K R m)*(algebraMap K R k)*e'

lemma norm_pos [LinearOrder K] [IsStrictOrderedRing K] {c d : K} (h : c^2-c*d+d^2 = 0) :
    c = 0 ∧ d = 0 := by
  have a : d^2 ≤ 0 := by nlinarith [sq_nonneg (2*c-d)]
  have b : d = 0 := by nlinarith
  exact ⟨by rw [b] at h; nlinarith,b⟩

lemma Twins.zero [Nontrivial R] [LinearOrder K] [IsStrictOrderedRing K] (h : Twins K z x y) (e : Cubic z)
    (a : x = 0) : y=0 := by
  obtain ⟨c,d,rfl,rfl⟩ := h
  have z₀ : c^2-c*d+d^2=0 := by
    apply (algebraMap K R).injective
    rw [map_zero,map_add,map_sub,map_mul,map_pow,map_pow]
    unfold Cubic at e
    linear_combination (algebraMap K R c+algebraMap K R d*z^2)*a -
      (algebraMap K R c*algebraMap K R d+(algebraMap K R d)^2*(z-1))*e
  obtain ⟨rfl,rfl⟩ := norm_pos z₀
  simp

#print axioms Cubic.cube
#print axioms Cubic.sq
#print axioms Cubic.four
#print axioms Cubic.map
#print axioms Cubic.factor
#print axioms Twins.scalar
#print axioms Twins.root
#print axioms Twins.add
#print axioms Twins.mul
#print axioms norm_pos
#print axioms Twins.zero
end
end SigmaMirror

/-! Relations transported by conjugation at a fiber where both the center and its first translate are scalars. -/

namespace SigmaMirror
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → K} {i j : ℕ}
variable {v w x y a d r : R}
variable {J : Ideal R}

inductive Ray (K : Type*) [Field K] [Algebra K R] (s b z : R) : R → R → Prop
  | scalar (x : K) : Ray K s b z (algebraMap K R x) (algebraMap K R x)
  | center : Ray K s b z s s
  | axis : Ray K s b z b (z^2*b)
  | root : Ray K s b z z (z^2)
  | add {x y u v : R} : Ray K s b z x y → Ray K s b z u v → Ray K s b z (x+u) (y+v)
  | mul {x y u v : R} : Ray K s b z x y → Ray K s b z u v → Ray K s b z (x*u) (y*v)

namespace Ray

lemma zero : Ray K s b z 0 0 := by simpa using (scalar (s:=s) (b:=b) (z:=z) (0:K))
lemma one : Ray K s b z 1 1 := by simpa using (scalar (s:=s) (b:=b) (z:=z) (1:K))
lemma neg (p : Ray K s b z x y) : Ray K s b z (-x) (-y) := by
  simpa using (scalar (-1:K)).mul p
lemma sub (p : Ray K s b z x y) (q : Ray K s b z a d) : Ray K s b z (x-a) (y-d) := by
  simpa only [sub_eq_add_neg] using p.add q.neg
lemma pow (p : Ray K s b z x y) (n : ℕ) : Ray K s b z (x^n) (y^n) := by
  induction n with
  | zero => simpa using (one (K:=K) (s:=s) (b:=b) (z:=z))
  | succ n ih => simpa only [pow_succ] using ih.mul p

lemma dual (e : Cubic z) : Ray K s b z (s-z^2*b) (s-b) := by
  have a : Ray K s b z (s-z^2*b) (s-(z^2)^2*(z^2*b)) :=
    center.sub ((root.pow 2).mul axis)
  rw [e.four,← mul_assoc,← pow_succ',e.cube,one_mul] at a
  exact a

lemma eval (p : Ray K s b z x y) (f : K[X]) :
    Ray K s b z (aeval x f) (aeval y f) := by
  induction f using Polynomial.induction_on' with
  | add a b ih j => rw [map_add,map_add];exact ih.add j
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,aeval_C,aeval_X]
    exact (scalar c).mul (p.pow n)

lemma fiber {S : Type*} [CommRing S] [Algebra K S] (φ : R →ₐ[K] S)
    (e : Cubic z) {m n : K} (a : φ s=algebraMap K S m)
    (d : φ (s-z*b)=algebraMap K S n) (p : Ray K s b z x y) :
    Twins K (φ z) (φ x) (φ y) := by
  have e₀ : Cubic (φ z) := e.map φ.toRingHom
  induction p with
  | scalar r => rw [φ.commutes];exact Twins.scalar _ _
  | center => rw [a];exact Twins.scalar _ _
  | axis =>
    have g : φ z * φ b = algebraMap K S (m-n) := by
      rw [map_sub,map_mul,a] at d
      rw [map_sub]
      linear_combination -d
    have l : φ b = algebraMap K S (m-n)*(φ z)^2 := by
      rw [← g]
      linear_combination -(φ b)*e₀.cube
    have k : (φ z)^2 * φ b = algebraMap K S (m-n)*φ z := by
      rw [← g]
      ring
    rw [map_mul,map_pow,k,l]
    have j := (Twins.scalar (φ z) (m-n)).mul ((Twins.root K (φ z)).mul (Twins.root K _) e₀) e₀
    rw [← sq,← sq,e₀.four] at j
    exact j
  | root => rw [map_pow];exact Twins.root K _
  | add _ _ p q => rw [map_add,map_add];exact p.add q
  | mul _ _ p q => rw [map_mul,map_mul];exact p.mul q e₀

end Ray

#print axioms Ray.zero
#print axioms Ray.neg
#print axioms Ray.dual
#print axioms Ray.eval
#print axioms Ray.fiber
end
end SigmaMirror

/-! Reflect every relation on a line of specializations, and show that the other line of specializations is transcendental too. -/

namespace SigmaMirror
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → K} {i j : ℕ}
variable {v w x y a d r : R}
variable {J : Ideal R}

def Catches (h : ℕ → K) (s u w : R) : Prop :=
  ∀ (I : Ideal R), I.IsPrime → w ∉ I →
    ∀ i, u - algebraMap K R (h i) ∈ I → ∃ j, s - algebraMap K R (h j) ∈ I

def Reflects (K : Type*) [Field K] [Algebra K R] (s b z : R) : Prop :=
  ∀ y, Ray K s b z 0 y → y=0

omit [IsDomain R] in
lemma Reflects.transport (p : Reflects K s b z) (r : Ray K s b z x y) (eq : x=0) : y=0 :=
  p y (eq ▸ r)

omit [IsDomain R] in
lemma Reflects.alg (p : Reflects K s b z) (r : Ray K s b z x y)
    (hx : IsAlgebraic K x) : IsAlgebraic K y := by
  obtain ⟨f,hf,u⟩ := hx
  exact ⟨f,hf,p.transport (r.eval f) u⟩

lemma reflect_at [LinearOrder K] [IsStrictOrderedRing K] [Algebra.FiniteType K R]
    (inf : (Set.range h).Infinite) (e : Cubic z) (nw : w ≠ 0)
    (g : Catches h s (s-z*b) w) (tr : Transcendental K (s-z*b)) : Reflects K s b z := by
  intro y p
  by_contra ny
  obtain ⟨i,I,m,u,d⟩ := specialize tr inf (mul_ne_zero nw ny)
  obtain ⟨j,a⟩ := g I m (fun t => d (I.mul_mem_right _ t)) i u
  let φ := Ideal.Quotient.mkₐ K I
  have f : φ s=algebraMap K (R ⧸ I) (h j) := Ideal.Quotient.eq.mpr a
  have k : φ (s-z*b)=algebraMap K (R ⧸ I) (h i) := Ideal.Quotient.eq.mpr u
  have q : φ y=0 := (Ray.fiber φ e f k p).zero (e.map φ.toRingHom) (map_zero φ)
  exact d (I.mul_mem_left _ (Ideal.Quotient.eq_zero_iff_mem.mp q))

omit [IsDomain R] in
lemma Cubic.alg (K : Type*) [Field K] [Algebra K R] (e : Cubic z) : IsAlgebraic K z := by
  refine ⟨X^3-1,?_,?_⟩
  · intro h
    have p : eval (0:K) (X^3-1) = 0 := by rw [h];simp
    simp at p
  simp [e.cube]

omit [IsDomain R] in
lemma Cubic.ne_one [CharZero R] (e : Cubic z) : z ≠ 1 := by
  rintro rfl
  have g : (3:R)=0 := by unfold Cubic at e;linear_combination e
  exact (by norm_num : (3:R)≠0) g

lemma trans_pair (tr : Transcendental K s) (z₀ : IsAlgebraic K z) (t₀ : IsAlgebraic K t)
    (d : z ≠ t) (g : IsAlgebraic K (s-z*b)) : Transcendental K (s-t*b) := by
  intro a
  have p := a.sub g
  rw [show s-t*b-(s-z*b)=(z-t)*b by ring] at p
  have f := IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr d))
    (z₀.sub t₀) p
  apply tr
  simpa using (g.add (z₀.mul f))

lemma second_leg [CharZero R] (tr : Transcendental K s) (e : Cubic z)
    (p : Reflects K s b z) : Transcendental K (s-z^2*b) := by
  intro a
  have f := p.alg (Ray.dual e) a
  have g : Transcendental K (s-(1:R)*b) :=
    trans_pair tr (e.sq.alg K) isAlgebraic_one e.sq.ne_one a
  exact g (by simpa using f)

#print axioms Reflects.transport
#print axioms Reflects.alg
#print axioms reflect_at
#print axioms Cubic.alg
#print axioms Cubic.ne_one
#print axioms trans_pair
#print axioms second_leg
end
end SigmaMirror

/-! Stabilizing spans from both ends of a sequence and removing finitely many shifts. -/

namespace SigmaMirror
noncomputable section
open Finset Module
open scoped Classical
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
variable {f : ℕ → W} {i j : ℕ}

def TailSpans (K : Type*) [Field K] [Module K W] (f : ℕ → W) : Prop :=
  ∀ n : ℕ, f 0 ∈ Submodule.span K (f '' Set.Ici n)

def FromPrefix (K : Type*) [Field K] [Module K W] (f : ℕ → W) (n : ℕ) : Prop :=
  ∀ i ≥ n, f i ∈ Submodule.span K (f '' Set.Iio i)

lemma later {A : Type*} {a : ℕ → A} (d : (Set.range a).Infinite) (n : ℕ) :
    (Set.range (fun i => a (n+i))).Infinite := by
  intro v
  apply d
  refine (((Set.finite_Iio n).image a).union v).subset ?_
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i n with b|b
  · exact Or.inl ⟨i,b,rfl⟩
  · exact Or.inr ⟨i-n,by simp only [Nat.add_sub_of_le b]⟩

lemma tail_spans (a : FiniteDimensional K (Submodule.span K (Set.range f))) :
    ∃ i : ℕ, TailSpans K (fun j => f (i+j)) := by
  let F (n : ℕ) := Submodule.span K (f '' Set.Ici n)
  have h (n) : F n ≤ Submodule.span K (Set.range f) :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have fin (n) : FiniteDimensional K (F n) := Submodule.finiteDimensional_of_le (h n)
  let S := Set.range (fun i => finrank K (F i))
  obtain ⟨i,l⟩ := Nat.sInf_mem (show S.Nonempty from Set.range_nonempty _)
  change finrank K (F i) = sInf S at l
  refine ⟨i,?_⟩
  intro n
  have v : F (i+n)=F i :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (by omega))))
      (by rw [l]; exact Nat.sInf_le ⟨i+n,rfl⟩)
  have m : f i ∈ F (i+n) := by
    rw [v]
    exact Submodule.subset_span ⟨i,Set.self_mem_Ici,rfl⟩
  change f (i+0) ∈ _
  rw [Nat.add_zero]
  refine Submodule.span_mono ?_ m
  rintro _ ⟨j,hj,rfl⟩
  simp only [Set.mem_Ici] at *
  exact ⟨j-i,by change n ≤ j-i;omega,by simp only [Nat.add_sub_of_le (show i ≤ j by omega)]⟩

lemma from_prefix (a : FiniteDimensional K (Submodule.span K (Set.range f))) :
    ∃ n : ℕ, FromPrefix K f n := by
  let F (n : ℕ) := Submodule.span K (f '' Set.Iio n)
  have h (n) : F n ≤ Submodule.span K (Set.range f) :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have fin (n) : FiniteDimensional K (F n) := Submodule.finiteDimensional_of_le (h n)
  let S := Set.range (fun i => finrank K (F i))
  have bd : BddAbove S := by
    refine ⟨finrank K (Submodule.span K (Set.range f)),?_⟩
    rintro _ ⟨i,rfl⟩
    exact Submodule.finrank_mono (h i)
  obtain ⟨n,u⟩ := Nat.sSup_mem (Set.range_nonempty _) bd
  change finrank K (F n) = sSup S at u
  refine ⟨n,?_⟩
  intro i hi
  have v : F n=F (i+1) :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega))))
      (by rw [u]; exact le_csSup bd ⟨i+1,rfl⟩)
  have m : f i ∈ F n := by
    rw [v]
    exact Submodule.subset_span ⟨i,Nat.lt_succ_self _,rfl⟩
  exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hi)) m

#print axioms later
#print axioms tail_spans
#print axioms from_prefix
end
end SigmaMirror

/-! Locally at a generic point, constructible membership is constant on specializations. -/

namespace SigmaFan
noncomputable section
open Filter Finset MvPolynomial
open scoped Classical
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]

open PrimeSpectrum Topology
variable {A : Type*} [CommRing A]

lemma near (p : PrimeSpectrum A) {S : Set (PrimeSpectrum A)} (d : IsConstructible S) :
    ∃ g : A, g ∉ p.asIdeal ∧ ∀ q : PrimeSpectrum A, p.asIdeal ≤ q.asIdeal →
      g ∉ q.asIdeal → (q ∈ S ↔ p ∈ S) := by
  induction d using IsConstructible.empty_union_induction with
  | open_retrocompact U a _ =>
    by_cases h : p ∈ U
    · obtain ⟨_,⟨_,⟨g,rfl⟩,rfl⟩,e,w⟩ := isBasis_basic_opens.exists_subset_of_mem_open h a
      exact ⟨g,(mem_basicOpen _ _).mp e,fun q _ v =>
        iff_of_true (w ((mem_basicOpen _ _).mpr v)) h⟩
    · refine ⟨1,p.isPrime.one_notMem,fun q u _ => iff_of_false ?_ h⟩
      intro b
      obtain ⟨_,⟨_,⟨g,rfl⟩,rfl⟩,e,w⟩ := isBasis_basic_opens.exists_subset_of_mem_open b a
      exact h (w ((mem_basicOpen _ _).mpr fun c => (mem_basicOpen _ _).mp e (u c)))
  | union S _ T _ a b =>
    obtain ⟨g,e,r⟩ := a
    obtain ⟨f,h,s⟩ := b
    refine ⟨g*f,p.isPrime.mul_notMem e h,fun q u v => ?_⟩
    exact or_congr (r q u (fun w => v (q.asIdeal.mul_mem_right _ w)))
      (s q u (fun w => v (q.asIdeal.mul_mem_left _ w)))
  | compl S _ a =>
    obtain ⟨g,e,r⟩ := a
    exact ⟨g,e,fun q u v => not_congr (r q u v)⟩

lemma project [Algebra.FiniteType K R] [Algebra K A] [Algebra.FiniteType K A]
    (f : A →ₐ[K] R) {w : R} (nw : w≠0) :
    ∃ g : A, g ∉ RingHom.ker f ∧ ∀ J : Ideal A, J.IsPrime → RingHom.ker f ≤ J →
      g ∉ J → ∃ I : Ideal R, I.IsPrime ∧ w ∉ I ∧ Ideal.comap f.toRingHom I=J := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType K A R
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have h : Algebra.FinitePresentation A R := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  let p : PrimeSpectrum R := ⟨⊥,Ideal.isPrime_bot⟩
  let F := PrimeSpectrum.comap f.toRingHom
  have d := isConstructible_comap_image
    (f:=f.toRingHom) (RingHom.finitePresentation_algebraMap.mpr h)
    (isConstructible_basicOpen (f:=w))
  obtain ⟨g,r,t⟩ := near (F p) d
  refine ⟨g,r,fun J a b c => ?_⟩
  obtain ⟨q,v,u⟩ := (t ⟨J,a⟩ b c).mpr
    (Set.mem_image_of_mem F ((mem_basicOpen w p).mpr nw))
  exact ⟨q.asIdeal,q.isPrime,(mem_basicOpen _ _).mp v,congrArg asIdeal u⟩

#print axioms near
#print axioms project
end
end SigmaFan

/-! The height bound on the affine plane makes exceptional prime sets finite. -/

namespace SigmaFan
noncomputable section
open Filter Finset MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]

abbrev Plane (K : Type*) [Field K] := MvPolynomial Bool K

variable {J U V M : Ideal (Plane K)} {g : Plane K}

lemma ht_two (h : J.IsPrime) : J.height ≤ 2 := by
  have t := Ideal.height_le_ringKrullDim_of_isPrime (I:=J)
  have d : ringKrullDim (Plane K)=2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField K)]
    norm_num [Nat.card_eq_fintype_card]
  rwa [d,← WithBot.coe_ofNat 2,WithBot.coe_le_coe] at t

lemma ht_one (h : J.IsPrime) (n : J≠⊥) (m : M.IsPrime) (e : J< M) :
    J.height=1 := by
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp n))
  apply (ENat.add_le_add_iff_right (by simp : (1:ℕ∞)≠⊤)).mp
  simpa only [one_add_one_eq_two] using (Ideal.height_add_one_le_of_lt_of_isPrime e).trans (ht_two m)

lemma low_principal (h : J.IsPrime) (n : J≠⊥) (m : M.IsPrime) (e : J< M) :
    ∃ P : Plane K, J=Ideal.span {P} := by
  have := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (ht_one h n m e)
  exact Submodule.IsPrincipal.principal J

lemma no_middle (h : J.IsPrime) (n : J≠⊥) (v : V.IsPrime) (e : J< V)
    (m : M.IsPrime) (u : V< M) : False := by
  have k := Ideal.height_add_one_le_of_lt_of_isPrime e
  rw [ht_one h n v e,ht_one v (ne_bot_of_gt e) m u] at k
  norm_num at k

lemma low_exceptions (p : J.IsPrime) (a : g ∈ J) (ng : g≠0)
    (m : M.IsPrime) (u : J< M) : J ∈ (Ideal.span {g}).minimalPrimes := by
  refine ⟨⟨p,(Ideal.span_singleton_le_iff_mem _).mpr a⟩,?_⟩
  intro V b c
  have n : V≠⊥ := fun d => ng (d ▸ (Ideal.span_singleton_le_iff_mem _).mp b.2 : g∈(⊥:Ideal (Plane K)))
  exact Classical.byContradiction fun d => no_middle b.1 n p (lt_of_le_not_ge c d) m u

lemma high_exceptions (h : J.IsPrime) (n : J≠⊥) (ng : g∉J) (m : M.IsPrime)
    (u : J≤ M) (a : g∈M) : M ∈ (J ⊔ Ideal.span {g}).minimalPrimes := by
  refine ⟨⟨m,sup_le u ((Ideal.span_singleton_le_iff_mem _).mpr a)⟩,?_⟩
  intro V b c
  have d : J< V := lt_of_le_not_ge (le_sup_left.trans b.2)
    (fun t => ng (t ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans b.2))))
  exact Classical.byContradiction fun e => no_middle h n b.1 d m (lt_of_le_not_ge c e)

#print axioms ht_two
#print axioms ht_one
#print axioms low_principal
#print axioms no_middle
#print axioms low_exceptions
#print axioms high_exceptions
end
end SigmaFan

/-! A line family escaping every point eventually avoids any fixed finite set of primes. -/

namespace SigmaFan
noncomputable section
open Filter Finset MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]
variable {J U V M : Ideal (Plane K)} {g P : Plane K} {c d : ℕ → K} {a b x y : K}

def line (a b : K) : Plane K := X true-C a*X false-C b

structure Free (c d : ℕ → K) : Prop where
  slope : ∀ a : K, ∀ᶠ i in atTop, c i ≠ a
  avoid : ∀ x y : K, ∀ᶠ i in atTop, c i*x+d i ≠ y

lemma Free.prime (h : Free c d) (j : J.IsPrime) :
    ∀ᶠ i in atTop, line (c i) (d i) ∉ J := by
  obtain ⟨f,u,t⟩ := Submodule.exists_le_ker_of_notMem
    (show (1:Plane K) ∉ J.restrictScalars K from j.one_notMem)
  filter_upwards [h.avoid (f (X false)/f 1) (f (X true)/f 1)] with i e
  intro w
  have b : f (X true-c i • (X false:Plane K)-d i • (1:Plane K))=0 := by
    apply LinearMap.mem_ker.mp
    apply t
    change _ ∈ J
    simpa only [line,Algebra.smul_def,algebraMap_eq,mul_one] using w
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at b
  apply e
  field_simp
  linear_combination -b

lemma Free.except (h : Free c d) (U : Ideal (Plane K)) :
    ∀ᶠ i in atTop, ∀ J ∈ U.minimalPrimes, line (c i) (d i) ∉ J := by
  rw [eventually_all_finite (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)]
  exact fun _ m => h.prime m.1.1

def view (a b : K) : Plane K →ₐ[K] Polynomial K :=
  aeval (fun j => if j then Polynomial.C a * Polynomial.X + Polynomial.C b else Polynomial.X)

lemma view_line (a b : K) : view a b (line a b)=0 := by
  simp [view,line,Polynomial.algebraMap_eq]
  
lemma line_ne (a b : K) : line a b ≠ 0 := by
  intro h
  have e := congrArg (eval (fun j => if j then b+1 else 0)) h
  simp [line] at e

#print axioms Free.prime
#print axioms Free.except
#print axioms view_line
#print axioms line_ne
end
end SigmaFan

/-! Two nonparallel lines with constant restrictions give the same constant, so only finitely many slopes can be exceptional. -/

namespace SigmaFan
noncomputable section
open Filter Finset MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]
variable {J U V M : Ideal (Plane K)} {g P : Plane K} {c d : ℕ → K} {a b x y : K}

lemma Free.sees (h : Free c d) (ng : g ≠ 0) :
    ∀ᶠ i in atTop, view (c i) (d i) g ≠ 0 := by
  filter_upwards [h.except (Ideal.span {g})] with i u
  intro e
  let f := view (c i) (d i)
  let p := Polynomial.evalRingHom (0:K)
  have l : RingHom.ker f < RingHom.ker (p.comp f.toRingHom) := by
    refine lt_of_le_not_ge (fun z r => ?_) (fun t => ?_)
    · show p (f z) = 0
      rw [show f z=0 from r,map_zero]
    · have a : X false ∈ RingHom.ker (p.comp f.toRingHom) := by
        show p (f (X false))=0
        simp [p,f,view]
      have w : f (X false)=0 := t a
      simp [f,view] at w
  have z := low_exceptions (RingHom.ker_isPrime f) e ng (RingHom.ker_isPrime _) l
  exact u _ z (view_line _ _)

lemma cross (e : a ≠ x) (u : view a b P=Polynomial.C y)
    {v x' : K} (w : view x v P=Polynomial.C x') : y=x' := by
  let s := (v-b)/(a-x)
  have f : a*s+b=x*s+v := by
    unfold s
    field_simp
    ring
  have r : (Polynomial.aeval s).comp (view a b) = (Polynomial.aeval s).comp (view x v) := by
    ext j
    cases j <;> simp [view,f]
  have t := DFunLike.congr_fun r P
  simpa [u,w] using t

lemma Free.restrict (h : Free c d) (n : ∀ k : K, P ≠ C k) :
    ∀ᶠ i in atTop, ¬ IsUnit (view (c i) (d i) P) := by
  by_cases e : ∃ a b y : K, view a b P=Polynomial.C y
  · obtain ⟨a,b,y,w⟩ := e
    filter_upwards [h.slope a,h.sees (sub_ne_zero.mpr (n y))] with i r t
    intro d'
    obtain ⟨v,_,f⟩ := Polynomial.isUnit_iff.mp d'
    have g := cross r f.symm w
    apply t
    rw [map_sub,sub_eq_zero,← f,g]
    simp [view,Polynomial.algebraMap_eq]
  · exact Eventually.of_forall fun i u => by
      obtain ⟨v,_,f⟩ := Polynomial.isUnit_iff.mp u
      exact e ⟨_,_,v,f.symm⟩

#print axioms Free.sees
#print axioms cross
#print axioms Free.restrict
end
end SigmaFan

/-! Away from parallel families and pencils, every late line meets a prescribed nonempty open part of an irreducible plane curve. -/

namespace SigmaFan
noncomputable section
open Filter Finset MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]
variable {J U V M : Ideal (Plane K)} {g P : Plane K} {c d : ℕ → K} {a b x y : K}

lemma Free.cut (h : Free c d) (p : J.IsPrime) (m : M.IsPrime)
    (l : J< M) (e : g ∉ J) :
    ∀ᶠ i in atTop, ∃ U : Ideal (Plane K), U.IsPrime ∧ J ≤ U ∧ g∉U ∧ line (c i) (d i)∈U := by
  by_cases n : J=⊥
  · subst J
    filter_upwards [h.sees e] with i r
    exact ⟨_,RingHom.ker_isPrime (view (c i) (d i)),bot_le,r,view_line _ _⟩
  obtain ⟨P,y⟩ := low_principal p n m l
  have w : ∀ k : K, P≠C k := by
    intro k eq
    by_cases z : k=0
    · apply n
      rw [y,eq,z,map_zero,Ideal.span_singleton_eq_bot]
    · apply p.ne_top
      rw [y,eq,Ideal.span_singleton_eq_top]
      exact (isUnit_iff_ne_zero.mpr z).map C
  filter_upwards [h.restrict w,h.except (J ⊔ Ideal.span {g})] with i r u
  let f := view (c i) (d i)
  obtain ⟨T,s,v⟩ := (Ideal.span {f P}).exists_le_maximal (mt Ideal.span_singleton_eq_top.mp r)
  let U := Ideal.comap f T
  have a : U.IsPrime := Ideal.comap_isPrime f T
  have t : J≤ U := by
    rw [y,Ideal.span_singleton_le_iff_mem]
    change f P ∈ T
    exact (Ideal.span_singleton_le_iff_mem T).mp v
  have d₀ : line (c i) (d i) ∈ U := by
    change f _ ∈ T
    rw [show f (line (c i) (d i))=0 from view_line _ _]
    exact T.zero_mem
  exact ⟨U,a,t,fun x => u U (high_exceptions p n e a t x) d₀,d₀⟩

#print axioms Free.cut
end
end SigmaFan

/-! In a finite type domain one can impose almost any member of a line family escaping points and slopes, preserving a nonzero witness. -/

namespace SigmaFan
noncomputable section
open Filter Finset MvPolynomial
open scoped Classical
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]

variable {s t w : R} {c d : ℕ → K}

lemma Free.infinite (h : Free c d) : (Set.range c).Infinite := by
  intro f
  have e : ∀ᶠ i in atTop, ∀ x ∈ Set.range c, c i ≠ x :=
    (eventually_all_finite f).mpr fun x _ => h.slope x
  obtain ⟨i,u⟩ := e.exists
  exact u _ (Set.mem_range_self i) rfl

theorem Free.specialize [Algebra.FiniteType K R] (h : Free c d)
    (tr : Transcendental K s) (nw : w≠0) (t : R) :
    ∀ᶠ i in atTop, ∃ I : Ideal R, I.IsPrime ∧ w∉I ∧
      t - algebraMap K R (c i)*s - algebraMap K R (d i) ∈ I := by
  let f : Plane K →ₐ[K] R := aeval (fun j => if j then t else s)
  obtain ⟨g,ng,H⟩ := project f nw
  obtain ⟨i,I,p,a,_⟩ := SigmaMirror.specialize tr h.infinite one_ne_zero
  have l : RingHom.ker f < Ideal.comap f I := by
    refine lt_of_le_not_ge (fun x u => ?_) (fun b => ?_)
    · change f x ∈ I
      rw [show f x=0 from u]
      exact I.zero_mem
    · have d₀ : X false-C (c i) ∈ Ideal.comap f I := by
        change f _ ∈ I
        simpa [f] using a
      have r : f (X false-C (c i))=0 := b d₀
      have v : s=algebraMap K R (c i) := by simpa [f,sub_eq_zero] using r
      exact tr (v.symm ▸ isAlgebraic_algebraMap (c i))
  filter_upwards [h.cut (RingHom.ker_isPrime _) (Ideal.comap_isPrime f I) l ng] with j r
  obtain ⟨U,u,y,v,m⟩ := r
  obtain ⟨J,b,e,rfl⟩ := H U u y v
  refine ⟨J,b,e,?_⟩
  change f (line (c j) (d j)) ∈ J at m
  simpa [f,line] using m

#print axioms Free.infinite
#print axioms Free.specialize
end
end SigmaFan

/-! Normalize a nonzero affine form by its slope and intercept. Keep a subsequence with different roots after every finite truncation. -/

namespace SigmaFan
noncomputable section
open Filter Finset
open scoped Classical
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [Algebra K R]

abbrev Form (K : Type*) [Field K] := {p : K × K // p ≠ 0}

def q (s : R) (p : Form K) : R := algebraMap K R p.val.1 * s + algebraMap K R p.val.2
def val (p : Form K) (x : K) := p.val.1*x+p.val.2

variable {h : ℕ → Form K} {c d : ℕ → K}

def Wide (h : ℕ → Form K) : Prop :=
  ∃ (l : ℕ → ℕ) (r : ℕ → K), StrictMono l ∧ Function.Injective r ∧
    (∀ i, val (h (l i)) (r i)=0) ∧
    (Free (fun i => (h (l i)).val.1) (fun i => (h (l i)).val.2) ∨
      ∀ i, (h (l i)).val.1=1)

lemma Free.later (a : Free c d) (n : ℕ) : Free (fun i => c (n+i)) (fun i => d (n+i)) :=
  ⟨fun x => by simpa only [Nat.add_comm _ n] using (tendsto_add_atTop_nat n).eventually (a.slope x),
   fun x y => by simpa only [Nat.add_comm _ n] using (tendsto_add_atTop_nat n).eventually (a.avoid x y)⟩

lemma later (a : Wide h) (n : ℕ) : Wide (fun i => h (n+i)) := by
  obtain ⟨l,r,g,b,v,e⟩ := a
  let L := fun i => l (n+i)-n
  have t (i : ℕ) : n+L i=l (n+i) := Nat.add_sub_of_le (le_trans (Nat.le_add_right n i) (g.id_le _))
  refine ⟨L,fun i => r (n+i),?_,?_,?_,?_⟩
  · intro i j d
    have w : l (n+i)< l (n+j) := g (by omega)
    rw [← t,← t] at w
    omega
  · exact fun _ _ e => Nat.add_left_cancel (b e)
  · simpa only [t] using fun i => v (n+i)
  · simp only [t]
    exact e.imp (fun f => f.later n) (fun f i => f (n+i))

lemma val_ne_slope {p : Form K} {x : K} (v : val p x=0) : p.val.1≠0 := by
  intro e
  apply p.property
  exact Prod.ext e (show p.val.2=0 by simpa [val,e] using v)

lemma q_fiber {S : Type*} [CommRing S] [Algebra K S] {s : R} (p : Form K) {x : K}
    (f : R →ₐ[K] S) (a : f s=algebraMap K S x) :
    f (q s p)=algebraMap K S (val p x) := by
  simp only [q,val,map_add,map_mul,a,f.commutes]

#print axioms Free.later
#print axioms later
#print axioms val_ne_slope
#print axioms q_fiber
end
end SigmaFan

/-! A zero of any nonzero affine form determines the parameter. Infinitely many different roots persist in every tail. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → Form K} {i j : ℕ}
variable {v w x y a d r : R}
variable {J : Ideal R}
variable {f : ℕ → R} {c : K}
variable [IsDomain R]

omit [IsDomain R] in
lemma q_root {S : Type*} [CommRing S] [IsDomain S] [Algebra K S]
    (p : Form K) (f : R →ₐ[K] S) (a : f (q s p)=0) :
    ∃ x : K, f s=algebraMap K S x := by
  rw [q,map_add,map_mul,f.commutes,f.commutes] at a
  have w : p.val.1≠0 := by
    intro e
    apply p.property
    refine Prod.ext e (show p.val.2=0 from (algebraMap K S).injective ?_)
    simpa [e] using a
  refine ⟨-p.val.2/p.val.1,?_⟩
  apply mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap K S).injective).mpr w)
  rw [← map_mul,mul_div_cancel₀ _ w,map_neg]
  exact eq_neg_of_add_eq_zero_left a

lemma avoid (tr : Transcendental K s) (p : Form K) : q s p ≠ 0 := by
  intro e
  obtain ⟨x,v⟩ := q_root p (AlgHom.id K R) e
  change s=algebraMap K R x at v
  exact tr (v.symm ▸ isAlgebraic_algebraMap x)

lemma Wide.zero [Algebra.FiniteType K R] (a : Wide h) (tr : Transcendental K s)
    (nb : b≠0) (n : ℕ) :
    ∃ j ≥ n, ∃ I : Ideal R, I.IsPrime ∧ q s (h j)∈I ∧ b∉I := by
  obtain ⟨l,r,_,e,v,_⟩ := later a n
  obtain ⟨i,I,p,m,u⟩ := specialize tr (Set.infinite_range_of_injective e) nb
  refine ⟨n+l i,Nat.le_add_right _ _,I,p,?_,u⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let f := Ideal.Quotient.mkₐ K I
  have w : f s=algebraMap K (R ⧸ I) (r i) := Ideal.Quotient.eq.mpr m
  exact (q_fiber (h (n+l i)) f w).trans ((congrArg _ (v i)).trans (map_zero _))

#print axioms q_root
#print axioms avoid
#print axioms Wide.zero
end
end SigmaFan

/-! Tail stability forces a later affine zero whenever a cyclotomic factor vanishes. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → Form K} {i j : ℕ}
variable {v w x y a d r : R}
variable {J : Ideal R}
variable {f : ℕ → R} {c : K}

def phi (x b : R) := x^2+x*b+b^2
def Homogeneous (h : ℕ → Form K) (s b : R) (f : ℕ → R) : Prop :=
  ∀ i, f (i+1)*(q s (h (i+1)))^2=f i*phi (q s (h i)) b

lemma vanish (I : Ideal R) {A : Set R} (d : ∀ x ∈ A, x ∈ I)
    (h : y ∈ Submodule.span K A) : y ∈ I := by
  induction h using Submodule.span_induction with
  | mem x hx => exact d x hx
  | zero => exact I.zero_mem
  | add _ _ _ _ a v => exact I.add_mem a v
  | smul c x _ p =>
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ p

lemma caught (g : Homogeneous h s b f) (o : f 0=1) (st : TailSpans K f)
    (p : J.IsPrime) (a : phi (q s (h i)) b ∈ J) : ∃ j, q s (h j) ∈ J := by
  by_contra! t
  have prop (n) (m : f (n+1)*(q s (h (n+1)))^2 ∈ J) : f (n+1) ∈ J := by
    rcases p.mem_or_mem m with k|k
    · exact k
    rw [sq] at k
    exact False.elim ((t _) ((p.mem_or_mem k).elim id id))
  have v : ∀ j ≥ i+1, f j ∈ J := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact prop i (by rw [g i];exact J.mul_mem_left _ a)
    | succ j _ ih => exact prop j (by rw [g j];exact J.mul_mem_right _ ih)
  have k : f 0 ∈ J := by
    apply vanish J _ (st (i+1))
    rintro _ ⟨j,hj,rfl⟩
    exact v j hj
  rw [o] at k
  exact p.ne_top ((Ideal.eq_top_iff_one _).mpr k)


lemma reflect_fiber [LinearOrder K] [IsStrictOrderedRing K]
    (g : Homogeneous h s b f) (o : f 0=1) (st : TailSpans K f) (e : Cubic z)
    (p : J.IsPrime) (d₀ : q s (h i)-z*b ∈ J) (r : Ray K s b z 0 y) :
    y ∈ J := by
  have a : phi (q s (h i)) b ∈ J := by
    unfold phi
    rw [e.factor]
    exact J.mul_mem_right _ d₀
  obtain ⟨j,v⟩ := caught g o st p a
  let φ := Ideal.Quotient.mkₐ K J
  obtain ⟨x,u⟩ := q_root (h j) φ (Ideal.Quotient.eq_zero_iff_mem.mpr v)
  have d : φ (q s (h i))=φ (z*b) := Ideal.Quotient.eq.mpr d₀
  have k : φ (s-z*b)=algebraMap K (R ⧸ J) (x-val (h i) x) := by
    rw [map_sub,← d,q_fiber _ φ u,u,map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((SigmaMirror.Ray.fiber φ e u k r).zero (e.map φ.toRingHom) (map_zero φ))

#print axioms vanish
#print axioms caught
#print axioms reflect_fiber
end
end SigmaFan

/-! The two conjugate reflections persist when the slopes of the affine forms vary. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → Form K} {i j : ℕ}
variable {v w x y a d r : R}
variable {J : Ideal R}
variable {f : ℕ → R} {c : K}
variable [IsDomain R]

lemma reflect [LinearOrder K] [IsStrictOrderedRing K] [Algebra.FiniteType K R]
    (g : Homogeneous h s b f) (o : f 0=1) (st : TailSpans K f)
    (inf : Wide h) (e : Cubic z) (tr : Transcendental K s)
    (u : Transcendental K (s-z*b)) : Reflects K s b z := by
  intro y p
  by_contra ny
  obtain ⟨l,r,_,a,w,m⟩ := inf
  rcases m with d|d
  · obtain ⟨i,I,j,v,t⟩ := (d.specialize tr ny (z*b)).exists
    apply v (reflect_fiber (i:=l i) g o st e j _ p)
    rw [q,← neg_sub,← sub_sub]
    exact I.neg_mem t
  · obtain ⟨i,I,j,t,v⟩ := specialize u (Set.infinite_range_of_injective a) ny
    apply v (reflect_fiber (i:=l i) g o st e j _ p)
    have eq : (h (l i)).val.2 = -r i := by
      have e₀ := w i
      rw [val,d,one_mul,add_comm] at e₀
      exact eq_neg_of_add_eq_zero_left e₀
    rw [q,eq,d,map_one,one_mul,map_neg,← sub_eq_add_neg,sub_right_comm]
    exact t

omit [IsDomain R] in
lemma distinct_roots [CharZero R] (e : Cubic z) : z ≠ z^2 := by
  intro j
  apply e.ne_one
  calc
    z = z^2 := j
    _ = z*z := _root_.sq _
    _ = z^2*z := congrArg (· * z) j
    _ = 1 := by rw [← pow_succ,e.cube]

lemma both [LinearOrder K] [IsStrictOrderedRing K] [Algebra.FiniteType K R]
    (g : Homogeneous h s b f) (o : f 0=1) (st : TailSpans K f)
    (inf : Wide h) (e : Cubic z) (tr : Transcendental K s) :
    Reflects K s b z ∧ Reflects K s b (z^2) := by
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  have a := reflect g o st inf e tr
  have d := reflect g o st inf e.sq tr
  by_cases t : Transcendental K (s-z*b)
  · exact ⟨a t,d (second_leg tr e (a t))⟩
  have t₀ := d (trans_pair tr (e.alg K) (e.sq.alg K) (distinct_roots e) (not_not.mp t))
  have t₁ := second_leg tr e.sq t₀
  rw [e.four] at t₁
  exact False.elim (t t₁)

#print axioms reflect
#print axioms distinct_roots
#print axioms both
end
end SigmaFan

/-! Clear products of arbitrary affine denominators before acting on the recurrence by a reflection. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → Form K} {i j : ℕ}
variable {v w x y a d r : R}
variable {J : Ideal R}
variable {f : ℕ → R} {c : K}

def den (h : ℕ → Form K) (s : R) : ℕ → R
  | 0 => 1
  | i+1 => den h s i * q s (h (i+1))^2

def num (h : ℕ → Form K) (s b : R) : ℕ → R
  | 0 => 1
  | i+1 => num h s b i * phi (q s (h i)) b

lemma cleared (g : Homogeneous h s b f) (o : f 0=1) (i : ℕ) :
    den h s i * f i = num h s b i := by
  induction i with
  | zero => simp [den,num,o]
  | succ i ih => rw [den,num,← ih,mul_assoc,mul_comm _ (f _),g,← mul_assoc]

lemma ray_shift (c : Form K) : Ray K s b z (q s c) (q s c) :=
  ((Ray.scalar c.val.1).mul Ray.center).add (Ray.scalar c.val.2)

lemma ray_num (h : ℕ → Form K) (i : ℕ) :
    Ray K s b z (SigmaFan.num h s b i) (SigmaFan.num h s (z^2*b) i) := by
  induction i with
  | zero => exact SigmaMirror.Ray.one
  | succ i ih =>
    have u : Ray K s b z (q s (h i)) (q s (h i)) := ray_shift _
    rw [SigmaFan.num,SigmaFan.num]
    exact ih.mul (((u.pow 2).add (u.mul Ray.axis)).add (Ray.axis.pow 2))

lemma term (g : Homogeneous h s b f) (o : f 0=1) (d : i ≤ j) (z : R) :
    ∃ y, Ray K s b z (den h s j*f i) y := by
  induction j, d using Nat.le_induction with
  | base =>
    rw [cleared g o]
    exact ⟨_,ray_num h i⟩
  | succ j _ ih =>
    obtain ⟨y,p⟩ := ih
    rw [den,mul_right_comm]
    exact ⟨_,p.mul ((ray_shift (h (j+1))).pow 2)⟩

lemma projected (g : Homogeneous h s b f) (o : f 0=1)
    (l : x ∈ Submodule.span K (f '' Set.Iio (j+1))) (z : R) :
    ∃ y, Ray K s b z (den h s j*x) y := by
  induction l using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact term g o (Nat.le_of_lt_succ hi) z
  | zero => rw [mul_zero];exact ⟨0,Ray.zero⟩
  | add _ _ _ _ p a =>
    obtain ⟨y,m⟩ := p
    obtain ⟨t,n⟩ := a
    rw [mul_add]
    exact ⟨_,m.add n⟩
  | smul c x _ p =>
    obtain ⟨y,m⟩ := p
    rw [Algebra.smul_def,mul_left_comm]
    exact ⟨_,(Ray.scalar c).mul m⟩

lemma rotated (g : Homogeneous h s b f) (o : f 0=1)
    (l : f (j+1) ∈ Submodule.span K (f '' Set.Iio (j+1)))
    (r : Reflects K s b z) : q s (h (j+1))^2 ∣ num h s (z^2*b) (j+1) := by
  obtain ⟨y,m⟩ := projected g o l z
  refine ⟨y,sub_eq_zero.mp (r.transport
    ((ray_num h (j+1)).sub (((ray_shift (h (j+1))).pow 2).mul m)) ?_)⟩
  rw [← cleared g o,den]
  ring

#print axioms cleared
#print axioms ray_shift
#print axioms ray_num
#print axioms term
#print axioms projected
#print axioms rotated
end
end SigmaFan

/-! At an affine zero away from the axis the three rotations cannot all vanish. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {s b u z t : R} {h : ℕ → Form K} {i j : ℕ}
variable {v w x y a d r : R}
variable {J : Ideal R}
variable {f : ℕ → R} {c : K}
lemma factor_mem (p : J.IsPrime) (k : num h s b j ∈ J) :
    ∃ i, phi (q s (h i)) b ∈ J := by
  induction j with
  | zero =>
    exact False.elim (p.ne_top ((Ideal.eq_top_iff_one J).mpr k))
  | succ j ih =>
    rw [num] at k
    exact (p.mem_or_mem k).elim ih (fun a => ⟨j,a⟩)

lemma scalar_avoid [LinearOrder K] [IsStrictOrderedRing K] (p : J.IsPrime)
    (e : Cubic w)
    (a : q s (h j) ∈ J) (v : q s (h i)-w*b ∈ J) (nb : b ∉ J) (l : ℕ) :
    num h s (w*b) l ∉ J := by
  intro m
  obtain ⟨r,t⟩ := factor_mem p m
  let f := Ideal.Quotient.mkₐ K J
  obtain ⟨l,h₀⟩ := q_root (h j) f (Ideal.Quotient.eq_zero_iff_mem.mpr a)
  let x := val (h r) l
  let y := val (h i) l
  have h₁ : f (w*b) = algebraMap K (R ⧸ J) y :=
    (show f (q s (h i))=f (w*b) from Ideal.Quotient.eq.mpr v).symm.trans (q_fiber _ f h₀)
  have h₂ : f (phi (q s (h r)) (w*b))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr t
  have h₃ : f (q s (h r)) = algebraMap K (R ⧸ J) x := q_fiber _ f h₀
  have u : x^2-x*(-y)+(-y)^2 = 0 := by
    apply (algebraMap K (R ⧸ J)).injective
    unfold phi at h₂
    rw [map_add,map_add,map_pow,map_mul,map_pow,h₁,h₃] at h₂
    rw [map_add,map_sub,map_pow,map_pow,map_mul,map_neg,map_zero]
    change (algebraMap K (R ⧸ J) x)^2 + (algebraMap K (R ⧸ J) x)*(algebraMap K (R ⧸ J) y) + (algebraMap K (R ⧸ J) y)^2=0 at h₂
    linear_combination h₂
  have g : f (w*b)=0 := by
    rw [h₁]
    exact (congrArg _ (neg_eq_zero.mp (norm_pos u).2)).trans (map_zero _)
  have d : f w ≠ 0 := by
    intro t
    have r := e.map f.toRingHom
    change (f w)^2+f w+1=0 at r
    simp [t] at r
  rw [map_mul] at g
  exact nb (Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp g).resolve_left d))

lemma rotated_conflict [LinearOrder K] [IsStrictOrderedRing K] (p : J.IsPrime) (e : Cubic z)
    (a : q s (h j) ∈ J) (nb : b ∉ J) (base : num h s b j ∈ J)
    (first : num h s (z*b) j ∈ J) (second : num h s (z^2*b) j ∈ J) : False := by
  obtain ⟨i,u⟩ := factor_mem p base
  unfold phi at u
  rw [e.factor] at u
  rcases p.mem_or_mem u with t|t
  · exact scalar_avoid p e a t nb _ first
  · exact scalar_avoid p e.sq a t nb _ second


variable [IsDomain R]

theorem no_ring [LinearOrder K] [IsStrictOrderedRing K] [Algebra.FiniteType K R]
    (g : Homogeneous h s b f) (o : f 0=1) (st : TailSpans K f)
    (pr : ∃ n, FromPrefix K f n) (inf : Wide h)
    (e : Cubic z) (tr : Transcendental K s) (nb : b ≠ 0) : False := by
  obtain ⟨a,d⟩ := both g o st inf e tr
  obtain ⟨n,p⟩ := pr
  obtain ⟨(_ | j),hj,I,m,u',r⟩ := inf.zero tr nb (n+1)
  · omega
  have div (x : R) (l : q s (h (j+1))^2 ∣ x) : x ∈ I :=
    I.mem_of_dvd l (by rw [sq]; exact I.mul_mem_left _ u')
  apply rotated_conflict m e u' r
  · apply div
    rw [← cleared g o,den,mul_right_comm]
    exact dvd_mul_left _ _
  · have s₀ := rotated g o (p (j+1) (by omega)) d
    rw [e.four] at s₀
    exact div _ s₀
  · exact div _ (rotated g o (p (j+1) (by omega)) a)

#print axioms factor_mem
#print axioms scalar_avoid
#print axioms rotated_conflict
#print axioms no_ring
end
end SigmaFan

/-! Move sequences of finite linear rank through maps and embeddings. -/

namespace SigmaFan
noncomputable section
open Finset Module
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K W A : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup A] [Module K A]
variable {f : ℕ → W} {g : ℕ → A} {i j : ℕ}

def Bounded (K : Type*) [Field K] [Module K W] (f : ℕ → W) :=
  FiniteDimensional K (Submodule.span K (Set.range f))

lemma of_space (U : Submodule K W) [FiniteDimensional K U] (h : ∀ i, f i ∈ U) :
    Bounded K f := by
  exact Submodule.finiteDimensional_of_le (show Submodule.span K (Set.range f) ≤ U by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact h j)

lemma Bounded.map (bf : Bounded K f) (φ : W →ₗ[K] A) :
    Bounded K (fun i => φ (f i)) := by
  have : FiniteDimensional K (Submodule.span K (Set.range f)) := bf
  apply of_space ((Submodule.span K (Set.range f)).map φ)
  intro i
  exact ⟨_,Submodule.subset_span (Set.mem_range_self i),rfl⟩

lemma Bounded.shift (bf : Bounded K f) (n : ℕ) : Bounded K (fun i => f (n+i)) := by
  have : FiniteDimensional K (Submodule.span K (Set.range f)) := bf
  exact of_space (Submodule.span K (Set.range f))
    (fun i => Submodule.subset_span (Set.mem_range_self (n+i)))

lemma Bounded.pull (bf : Bounded K f) (φ : A →ₗ[K] W)
    (inj : Function.Injective φ) (r : ∀ i, φ (g i)=f i) : Bounded K g := by
  have : FiniteDimensional K (Submodule.span K (Set.range f)) := bf
  have u : Submodule.span K (Set.range g) ≤
      (Submodule.span K (Set.range f)).comap φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    change φ (g j) ∈ Submodule.span K (Set.range f)
    rw [r]
    exact Submodule.subset_span (Set.mem_range_self _)
  let F : Submodule.span K (Set.range g) →ₗ[K] Submodule.span K (Set.range f) :=
    φ.restrict (fun _ hx => u hx)
  exact FiniteDimensional.of_injective F (fun x y d =>
    Subtype.ext (inj (congrArg Subtype.val d)))

lemma tail_pull (φ : A →ₗ[K] W) (inj : Function.Injective φ) (r : ∀ i, φ (g i)=f i)
    (h : TailSpans K f) : TailSpans K g := by
  intro n
  have w : φ (g 0) ∈ Submodule.map φ (Submodule.span K (g '' Set.Ici n)) := by
    rw [LinearMap.map_span,Set.image_image]
    simpa only [r] using h n
  obtain ⟨a,k,v⟩ := w
  rwa [← inj v]

lemma tail_map (φ : W →ₗ[K] A) (h : TailSpans K f) :
    TailSpans K (fun i => φ (f i)) := by
  intro n
  have j := Submodule.apply_mem_span_image_of_mem_span φ (h n)
  rwa [Set.image_image] at j

#print axioms of_space
#print axioms Bounded.map
#print axioms Bounded.shift
#print axioms Bounded.pull
#print axioms tail_pull
#print axioms tail_map
end
end SigmaFan

/-! It suffices to work with a finitely generated algebra containing the observed rows. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
variable {s b z t v x y : L} {h : ℕ → Form K} {i j : ℕ} {f : ℕ → L}

lemma common (bf : Bounded K f) (s b z : L) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧ s ∈ A ∧ b ∈ A ∧ z ∈ A ∧ ∀ i, f i ∈ A := by
  obtain ⟨S,fin,u⟩ := Submodule.fg_def.mp
    ((Submodule.fg_iff_finiteDimensional _).mpr bf)
  let T := insert s (insert b (insert z S))
  let A := Algebra.adjoin K T
  have e : T ⊆ A := Algebra.subset_adjoin
  refine ⟨A,Algebra.FiniteType.adjoin_of_finite (((fin.insert z).insert b).insert s),
    e (by simp [T]),e (by simp [T]),e (by simp [T]),?_⟩
  have a : Submodule.span K S ≤ A.toSubmodule := by
    rw [Submodule.span_le]
    intro r hr
    exact e (by simp [T,hr])
  rw [u] at a
  intro i
  exact a (Submodule.subset_span (Set.mem_range_self i))

lemma with_root [LinearOrder K] [IsStrictOrderedRing K] (g : Homogeneous h s b f)
    (o : f 0=1) (st : TailSpans K f) (bf : Bounded K f)
    (inf : Wide h) (e : Cubic z) (tr : Transcendental K s) (nb : b≠0) : False := by
  obtain ⟨A,ft,p,a,d,r⟩ := common bf s b z
  let S : A := ⟨s,p⟩
  let B : A := ⟨b,a⟩
  let Z : A := ⟨z,d⟩
  let F (i : ℕ) : A := ⟨f i,r i⟩
  have G : Homogeneous h S B F := by
    intro i
    exact Subtype.ext (g i)
  have O : F 0=1 := Subtype.ext o
  have E : Cubic Z := Subtype.ext (show z^2+z+1=0 from e)
  have inj : Function.Injective A.val.toLinearMap := fun _ _ w => Subtype.ext w
  have t : Transcendental K S := fun k => tr (IsAlgebraic.algHom A.val k)
  apply no_ring G O (tail_pull A.val.toLinearMap inj (fun _ => rfl) st) _ inf E t
  · exact fun w => nb (congrArg A.val w)
  · exact from_prefix (bf.pull A.val.toLinearMap inj (fun _ => rfl))

#print axioms common
#print axioms with_root
end
end SigmaFan

/-! A sequence of homogeneous cofactor changes with finite linear rank is impossible for affine forms of a transcendental parameter with infinitely many roots in normal position. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
variable {s b z t v x y : L} {h : ℕ → Form K} {i j : ℕ} {f : ℕ → L}

lemma trans_map (φ : L →ₐ[K] M) (tr : Transcendental K s) : Transcendental K (φ s) := by
  intro a
  obtain ⟨f,hf,j⟩ := a
  apply tr
  refine ⟨f,hf,φ.injective ?_⟩
  rw [aeval_algHom_apply φ] at j
  rw [map_zero]
  exact j

lemma homogeneous_map (φ : L →ₐ[K] M) (g : Homogeneous h s b f) :
    Homogeneous h (φ s) (φ b) (fun i => φ (f i)) := by
  intro i
  simpa only [q,phi,map_add,map_mul,map_pow,φ.commutes] using congrArg φ (g i)

lemma normalized [LinearOrder K] [IsStrictOrderedRing K]
    (g : Homogeneous h s b f) (o : f 0=1) (st : TailSpans K f) (bf : Bounded K f)
    (inf : Wide h) (tr : Transcendental K s) (nb : b≠0) : False := by
  let M := AlgebraicClosure L
  let φ : L →ₐ[K] M := IsScalarTower.toAlgHom K L M
  obtain ⟨z,m⟩ := IsAlgClosed.exists_root (X^2+X+1 : M[X])
    (by have u : degree (X^2+X+1 : M[X]) = 2 := by compute_degree!
        rw [u];norm_num)
  have e : Cubic z := by simpa [IsRoot,SigmaMirror.Cubic] using m
  exact with_root (homogeneous_map φ g) (by simp [o]) (tail_map φ.toLinearMap st)
    (bf.map φ.toLinearMap) inf e (trans_map φ tr) ((map_ne_zero_iff φ φ.injective).mpr nb)

theorem no_homogeneous [LinearOrder K] [IsStrictOrderedRing K]
    (g : Homogeneous h s b f) (ne : ∀ n, f n≠0) (bf : Bounded K f)
    (inf : Wide h) (tr : Transcendental K s) (nb : b≠0) : False := by
  obtain ⟨n,u⟩ := tail_spans (f:=f) bf
  let Y := LinearMap.mul K L (f n)⁻¹
  let A (i : ℕ) := Y (f (n+i))
  have m : Homogeneous (fun i => h (n+i)) s b A := by
    intro i
    change (f n)⁻¹ * f (n+(i+1))*q s (h (n+(i+1)))^2=(f n)⁻¹*f (n+i)*phi (q s (h (n+i))) b
    rw [← Nat.add_assoc,mul_assoc,g (n+i),mul_assoc]
  have a : A 0=1 := inv_mul_cancel₀ (ne n)
  exact normalized m a (tail_map Y u) ((bf.shift n).map Y) (later inf n) tr nb

#print axioms trans_map
#print axioms homogeneous_map
#print axioms normalized
#print axioms no_homogeneous
end
end SigmaFan

/-! At scale zero the denominator poles cannot be accommodated by a finite-dimensional span. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
variable {s b z t v x y : L} {h : ℕ → Form K} {i j : ℕ} {f : ℕ → L}

lemma no_constant (bf : Bounded K f) (inf : Wide h) (tr : Transcendental K s)
    (nz : z≠0) (g : ∀ i, f i * q s (h i)^2=z) : False := by
  obtain ⟨A,ft,u,p,_,r⟩ := common bf s z z
  let S : A := ⟨s,u⟩
  let Z : A := ⟨z,p⟩
  let F (i : ℕ) : A := ⟨f i,r i⟩
  have t : Transcendental K S := fun a => tr (IsAlgebraic.algHom A.val a)
  have a : Z≠0 := fun k => nz (congrArg A.val k)
  obtain ⟨i,_,I,_,v,m⟩ := inf.zero t a 0
  have d : F i * q S (h i)^2=Z := Subtype.ext (g i)
  apply m
  rw [← d,sq]
  exact I.mul_mem_left _ (I.mul_mem_left _ v)

lemma obstruction [LinearOrder K] [IsStrictOrderedRing K]
    (g : Homogeneous h s b f) (ne : ∀ n, f n≠0) (bf : Bounded K f)
    (inf : Wide h) (tr : Transcendental K s) : False := by
  by_cases a : b=0
  · subst b
    apply no_constant bf inf tr (mul_ne_zero (ne 0) (pow_ne_zero 2 (avoid tr (h 0))))
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [g];simpa [phi] using ih
  · exact no_homogeneous g ne bf inf tr a

#print axioms no_constant
#print axioms obstruction
end
end SigmaFan

/-! Separating off the scalar part forces all observed cofactors into the field containing the center and scale. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable [Algebra F L] [IsScalarTower K F L]
variable {s b z : F} {h : ℕ → Form K} {i j : ℕ} {a : ℕ → L}

def edge (h : ℕ → Form K) (s b : F) (a : ℕ → L) : Prop :=
  ∀ i, algebraMap F L (q s (h (i+1))^2) * a (i+1) =
    algebraMap F L (phi (q s (h i)) b) * a i +
    algebraMap F L (q s (h i)*(q s (h i)+b))

omit [Algebra K L] [IsScalarTower K F L] in
lemma edge.forward (g : edge h s b a) (p : L →ₗ[F] F) (v : p 1=0) :
    Homogeneous h s b (fun i => p (a i)) := by
  intro i
  have u (x : F) (y : L) : p (algebraMap F L x * y)=x*p y := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have k (x : F) : p (algebraMap F L x)=0 := by
    simpa [v] using u x 1
  have d := congrArg p (g i)
  rw [map_add,u,u,k,add_zero] at d
  exact (mul_comm _ _).trans (d.trans (mul_comm _ _))

lemma Homogeneous.ne {f : ℕ → F} (g : Homogeneous h s b f)
    (p : ∀ i, phi (q s (h i)) b≠0) (o : f 0≠0) (i : ℕ) : f i≠0 := by
  induction i with
  | zero => exact o
  | succ i u =>
    intro a
    have v := g i
    rw [a,zero_mul] at v
    exact mul_ne_zero u (p i) v.symm

lemma edge.recover [LinearOrder K] [IsStrictOrderedRing K] (g : edge h s b a)
    (bf : Bounded K a) (inf : Wide h)
    (tr : Transcendental K s) (q₀ : ∀ i, phi (q s (h i)) b≠0) :
    ∃ c : F, algebraMap F L c = a 0 := by
  by_contra n
  let P := (Algebra.linearMap F L).range
  have d : a 0 ∉ P := n
  obtain ⟨p,k,u⟩ := Submodule.exists_dual_map_eq_bot_of_notMem d inferInstance
  have w : p 1 ∈ P.map p := ⟨1,⟨1,map_one (algebraMap F L)⟩,rfl⟩
  rw [u,Submodule.mem_bot] at w
  have e := g.forward p w
  exact obstruction e (e.ne q₀ k) (bf.map (p.restrictScalars K)) inf tr

#print axioms edge.forward
#print axioms Homogeneous.ne
#print axioms edge.recover
end
end SigmaFan

/-! The difference of two potential cofactor lifts would solve the homogeneous equation. Consequently all cofactors are rational in the two free parameters. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial IntermediateField
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable [Algebra F L] [IsScalarTower K F L]
variable {s b z : L} {u : F} {h : ℕ → Form K} {i j : ℕ} {a : ℕ → L}

def Track (h : ℕ → Form K) (s b : L) (a : ℕ → L) :=
  ∀ i, q s (h (i+1))^2 * a (i+1) =
    phi (q s (h i)) b * a i + q s (h i)*(q s (h i)+b)

lemma Track.shift (g : Track h s b a) (n : ℕ) :
    Track (fun i => h (n+i)) s b (fun i => a (n+i)) := by
  intro i
  simpa [Nat.add_assoc] using g (n+i)

lemma Track.member [LinearOrder K] [IsStrictOrderedRing K]
    (g : Track h s b a) (bf : Bounded K a) (inf : Wide h)
    (tr : Transcendental K s) (nz : ∀ i, phi (q s (h i)) b≠0)
    (E : IntermediateField K L) (hs : s ∈ E) (hb : b ∈ E) : a 0 ∈ E := by
  let S : E := ⟨s,hs⟩
  let B : E := ⟨b,hb⟩
  have ev (i : ℕ) : algebraMap E L (phi (q S (h i)) B) = phi (q s (h i)) b := rfl
  have a₀ : edge h S B a := fun i => g i
  have t : Transcendental K S := fun v => tr (IsAlgebraic.algHom E.val v)
  have d (i) : phi (q S (h i)) B ≠0 :=
    fun j => nz i ((ev i).symm.trans ((congrArg (algebraMap E L) j).trans (map_zero _)))
  obtain ⟨m,e⟩ := a₀.recover bf inf t d
  rw [← e]
  exact m.property

lemma Track.rational [LinearOrder K] [IsStrictOrderedRing K]
    (g : Track h (algebraMap F L u) b a) (bf : Bounded K a)
    (inf : Wide h) (tr : Transcendental K u)
    (nz : ∀ i, phi (q (algebraMap F L u) (h i)) b≠0) :
    ∃ P D : F[X], D≠0 ∧ aeval b P=aeval b D * a 0 := by
  let E := IntermediateField.adjoin F ({b} : Set L)
  have t := trans_map (IsScalarTower.toAlgHom K F L) tr
  have v : a 0 ∈ E := g.member bf inf t nz (E.restrictScalars K)
    (E.algebraMap_mem u) (mem_adjoin_simple_self F b)
  obtain ⟨P,D,d⟩ := (mem_adjoin_simple_iff F (a 0)).mp v
  by_cases l : aeval b D=0
  · rw [l,div_zero] at d
    exact ⟨0,1,one_ne_zero,by simp [d]⟩
  refine ⟨P,D,fun h => l (by rw [h,map_zero]),?_⟩
  exact ((mul_comm _ _).trans ((eq_div_iff l).mp d)).symm

#print axioms Track.shift
#print axioms Track.member
#print axioms Track.rational
end
end SigmaFan

/-! Reduce the common denominator of the initial cofactor before transporting it along the run. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial IntermediateField
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable [Algebra F L] [IsScalarTower K F L]
variable {s b z : L} {u : F} {h : ℕ → Form K} {i j : ℕ} {a : ℕ → L}
variable {P D : F[X]} {Y : ℕ → F[X]}

open EuclideanDomain in
lemma reduce (t : Transcendental F b) (nd : D≠0)
    (h : aeval b P=aeval b D * z) :
    ∃ A B : F[X], B≠0 ∧ IsCoprime A B ∧ aeval b A=aeval b B * z := by
  let g := EuclideanDomain.gcd P D
  obtain ⟨A,ha⟩ := EuclideanDomain.gcd_dvd_left P D
  obtain ⟨B,hb⟩ := EuclideanDomain.gcd_dvd_right P D
  change P=g*A at ha
  change D=g*B at hb
  have ng : g≠0 := left_ne_zero_of_mul (hb ▸ nd)
  refine ⟨A,B,right_ne_zero_of_mul (hb ▸ nd),?_,?_⟩
  · refine ⟨gcdA P D,gcdB P D,mul_left_cancel₀ ng ?_⟩
    have d : g=P*gcdA P D+D*gcdB P D := gcd_eq_gcd_ab _ _
    linear_combination -(gcdA P D)*ha - (gcdB P D)*hb - d
  · have e : aeval b g≠0 :=
      fun r => ng ((transcendental_iff_injective.mp t) (r.trans (map_zero _).symm))
    rw [ha,hb,map_mul,map_mul,mul_assoc] at h
    exact mul_left_cancel₀ e h

lemma q_map (u : F) (k : Form K) : algebraMap F L (q u k)=q (algebraMap F L u) k := by
  simp only [q,map_add,map_mul,IsScalarTower.algebraMap_apply K F L]

def form (x : F) : F[X] := C x^2+C x*X+X^2
def inc (x : F) : F[X] := C x*(C x+X)

def Lifted (h : ℕ → Form K) (u : F) (D : F[X]) (Y : ℕ → F[X]) :=
  ∀ i, C (q u (h (i+1))^2) * Y (i+1) =
    form (q u (h i))*Y i + inc (q u (h i))*D

lemma lifting
    (g : Track h (algebraMap F L u) b a) (tr : Transcendental K u)
    (eq : aeval b P=aeval b D * a 0) :
    ∃ Y : ℕ → F[X], Y 0=P ∧ Lifted h u D Y ∧
    ∀ i, aeval b (Y i) = aeval b D * a i := by
  let Y : ℕ → F[X] := Nat.rec P fun i T => C ((q u (h (i+1))^2)⁻¹) *
    (form (q u (h i))*T+inc (q u (h i))*D)
  have m : Lifted h u D Y := by
    intro i
    change C (q u (h (i+1))^2) * (C ((q u (h (i+1))^2)⁻¹) * _) = _
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero _ (avoid tr _)),map_one,one_mul]
  refine ⟨Y,rfl,m,?_⟩
  intro i
  induction i with
  | zero => exact eq
  | succ i ih =>
    have d := congrArg (aeval b) (m i)
    simp only [form,inc,map_add,map_mul,map_pow,aeval_C,aeval_X,q_map,ih] at d
    have w := g i
    unfold phi at w
    have hu : Transcendental K (algebraMap F L u) := trans_map (IsScalarTower.toAlgHom K F L) tr
    apply mul_left_cancel₀ (pow_ne_zero 2 (avoid hu
      (h (i+1))))
    linear_combination d - (aeval b D)*w

#print axioms reduce
#print axioms q_map
#print axioms lifting
end
end SigmaFan

/-! Evaluating at any pole of a reduced initial fraction gives a nonzero stable sequence of homogeneous changes. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial IntermediateField
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable [Algebra F L] [IsScalarTower K F L]
variable {s b z : L} {u : F} {h : ℕ → Form K} {i j : ℕ} {a : ℕ → L}
variable {P D : F[X]} {Y : ℕ → F[X]}

lemma lift_span (t : Transcendental F b) (bf : Bounded K a) (st : TailSpans K a)
    (d : ∀ i, aeval b (Y i) = aeval b D * a i) :
    Bounded K Y ∧ TailSpans K Y := by
  let f := LinearMap.mul K L (aeval b D)
  let g := (aeval (R:=F) b).toLinearMap.restrictScalars K
  have v : Function.Injective g := transcendental_iff_injective.mp t
  exact ⟨(bf.map f).pull g v d,tail_pull g v d (tail_map f st)⟩

lemma TailSpans.ne (g : Homogeneous h s b a) (p : a 0≠0) (st : TailSpans K a)
    (tr : Transcendental K s) (i : ℕ) : a i≠0 := by
  intro d
  have n : ∀ j ≥ i, a j=0 := by
    intro j u
    induction j, u using Nat.le_induction with
    | base => exact d
    | succ j _ ih =>
      have w := g j
      rw [ih,zero_mul] at w
      exact (mul_eq_zero.mp w).resolve_right (pow_ne_zero _ (avoid tr _))
  exact p (vanish (⊥ : Ideal L) (fun y hy => by
    obtain ⟨j,m,rfl⟩ := hy
    exact n _ m) (st i))

lemma Lifted.at_root (g : Lifted h u D Y) (r : aeval b D=0) :
    Homogeneous h (algebraMap F L u) b (fun i => aeval b (Y i)) := by
  intro i
  have d := congrArg (aeval b) (g i)
  simp only [form,map_add,map_mul,map_pow,aeval_C,aeval_X,q_map,r,mul_zero,add_zero] at d
  exact (mul_comm _ _).trans (d.trans (mul_comm _ _))

lemma pole [LinearOrder K] [IsStrictOrderedRing K] (g : Lifted h u D Y)
    (p : IsCoprime (Y 0) D) (bf : Bounded K Y) (st : TailSpans K Y)
    (inf : Wide h) (tr : Transcendental K u)
    (r : aeval b D=0) : False := by
  have d : aeval b (Y 0) ≠0 := by
    intro t
    obtain ⟨c,a,m⟩ := p
    have j := congrArg (aeval b) m
    simp [t,r] at j
  let f := (aeval (R:=F) b).toLinearMap.restrictScalars K
  have e := g.at_root r
  have u₀ : Transcendental K (algebraMap F L u) := trans_map (IsScalarTower.toAlgHom K F L) tr
  exact obstruction e (TailSpans.ne e d (tail_map f st) u₀) (bf.map f) inf u₀

#print axioms lift_span
#print axioms TailSpans.ne
#print axioms Lifted.at_root
#print axioms pole
end
end SigmaFan

/-! If the denominator is constant, each step raises degree by two. This contradicts finite linear rank. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial IntermediateField
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable [Algebra F L] [IsScalarTower K F L]
variable {s b z : L} {u : F} {h : ℕ → Form K} {i j : ℕ} {a : ℕ → L}
variable {P D : F[X]} {Y : ℕ → F[X]}

lemma bounded_degree (bf : Bounded K Y) : ∃ d : ℕ, ∀ i, (Y i).natDegree ≤ d := by
  obtain ⟨S,w,k⟩ := Submodule.fg_def.mp
    ((Submodule.fg_iff_finiteDimensional _).mpr bf)
  obtain ⟨d,v⟩ := (w.image natDegree).bddAbove
  refine ⟨d,?_⟩
  intro i
  have u : Y i ∈ Submodule.span K S := by
    rw [k]
    exact Submodule.subset_span (Set.mem_range_self i)
  generalize Y i = y at u ⊢
  induction u using Submodule.span_induction with
  | mem x h => exact v ⟨x,h,rfl⟩
  | zero => simp
  | add _ _ _ _ a e => exact natDegree_add_le_of_degree_le a e
  | smul c x _ a => exact (natDegree_smul_le c x).trans a

lemma form_degree (x : F) : (form x).natDegree = 2 := by
  unfold form
  compute_degree!

lemma no_polynomials (g : Lifted h u D Y) (bf : Bounded K Y) (ne : ∀ i, Y i≠0)
    (tr : Transcendental K u) (e : D.natDegree=0) : False := by
  have d (i : ℕ) : (Y i).natDegree+2=(Y (i+1)).natDegree := by
    have v : (inc (q u (h i))*D).natDegree≤1 := by
      have a : (inc (q u (h i))).natDegree≤1 := by unfold inc; compute_degree!
      exact natDegree_mul_le.trans (by rw [e];omega)
    have nw : form (q u (h i))≠0 := fun r => by
      have a := form_degree (q u (h i))
      rw [r,natDegree_zero] at a
      omega
    have m : (form (q u (h i))*Y i).natDegree=2+(Y i).natDegree := by
      rw [natDegree_mul nw (ne i),form_degree]
    have p := congrArg natDegree (g i)
    rw [natDegree_C_mul (pow_ne_zero _ (avoid tr _)),
      natDegree_add_eq_left_of_natDegree_lt (by omega),m] at p
    omega
  have l (i : ℕ) : i ≤ (Y i).natDegree := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => rw [← d];omega
  obtain ⟨d,j⟩ := bounded_degree bf
  exact (Nat.not_succ_le_self _) ((l (d+1)).trans (j _))

theorem no_lift [LinearOrder K] [IsStrictOrderedRing K]
    (g : Lifted h u D Y) (p : IsCoprime (Y 0) D)
    (bf : Bounded K Y) (st : TailSpans K Y) (ne : ∀ i, Y i≠0)
    (inf : Wide h) (tr : Transcendental K u) : False := by
  by_cases d : D.degree=0
  · exact no_polynomials g bf ne tr (natDegree_eq_of_degree_eq_some (n:=0) d)
  obtain ⟨b,r⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) D d
  exact pole g p bf st inf tr r

#print axioms bounded_degree
#print axioms form_degree
#print axioms no_polynomials
#print axioms no_lift
end
end SigmaFan

/-! A finite-rank orbit in the two-dimensional pencil of square bases varies along an algebraic curve, and the cofactors are rational on that curve. -/

namespace SigmaFan
noncomputable section
open Finset Polynomial IntermediateField
open scoped Classical
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable [Algebra F L] [IsScalarTower K F L]
variable {s b z : L} {u : F} {h : ℕ → Form K} {i j : ℕ} {a : ℕ → L}

lemma no_two [LinearOrder K] [IsStrictOrderedRing K]
    (g : Track h (algebraMap F L u) b a) (bf : Bounded K a)
    (st : TailSpans K a) (na : ∀ i, a i≠0)
    (inf : Wide h) (tr : Transcendental K u)
    (nz : ∀ i, phi (q (algebraMap F L u) (h i)) b≠0)
    (t : Transcendental F b) : False := by
  obtain ⟨A,B,nb,e⟩ := g.rational bf inf tr nz
  obtain ⟨P,D,nd,c,r⟩ := reduce t nb e
  obtain ⟨Y,y,g₀,j⟩ := lifting g tr r
  obtain ⟨m,l⟩ := lift_span t bf st j
  have u₀ : aeval b D≠0 := fun d =>
    nd ((transcendental_iff_injective.mp t) (d.trans (map_zero _).symm))
  apply no_lift g₀ (y.symm ▸ c) m l _ inf tr
  intro i d
  have e := j i
  rw [d,map_zero] at e
  exact mul_ne_zero u₀ (na i) e.symm

theorem Track.algebraic [LinearOrder K] [IsStrictOrderedRing K]
    (g : Track h (algebraMap F L u) b a) (bf : Bounded K a) (na : ∀ i, a i≠0)
    (inf : Wide h) (tr : Transcendental K u)
    (nz : ∀ i, phi (q (algebraMap F L u) (h i)) b≠0) :
    IsAlgebraic F b := by
  by_contra t
  obtain ⟨n,d⟩ := tail_spans (f:=a) bf
  exact no_two (g.shift n) (bf.shift n) d (fun i => na (n+i)) (later inf n) tr
    (fun i => nz (n+i)) t

lemma phi_pos [LinearOrder L] [IsStrictOrderedRing L] (x : L) (d : b≠0) :
    phi x b≠0 := by
  intro u
  have l : x^2-x*(-b)+(-b)^2=0 := by unfold phi at u;linear_combination u
  exact d (neg_eq_zero.mp (norm_pos l).2)

theorem Track.curve [LinearOrder K] [IsStrictOrderedRing K]
    [LinearOrder L] [IsStrictOrderedRing L]
    (g : Track h s b a) (bf : Bounded K a) (na : ∀ i, a i≠0)
    (inf : Wide h) (tr : Transcendental K s) (nb : b≠0) :
    IsAlgebraic K⟮s⟯ b ∧ ∀ i, a i ∈ IntermediateField.adjoin K ({s,b} : Set L) := by
  let S : K⟮s⟯ := ⟨s,mem_adjoin_simple_self K s⟩
  have t : Transcendental K S := fun v => tr (IsAlgebraic.algHom (K⟮s⟯).val v)
  refine ⟨Track.algebraic (u:=S) g bf na inf t (fun _ => phi_pos _ nb),?_⟩
  intro i
  exact (g.shift i).member (bf.shift i) (later inf i) tr (fun _ => phi_pos _ nb)
    _ (IntermediateField.subset_adjoin K _ (by simp)) (IntermediateField.subset_adjoin K _ (by simp))

#print axioms no_two
#print axioms Track.algebraic
#print axioms phi_pos
#print axioms Track.curve
end
end SigmaFan

/-! The initial base may use any one of the rows in the pencil. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}

lemma exchange (tu : Transcendental K u) (m : IsAlgebraic K⟮s⟯ u) : IsAlgebraic K⟮u⟯ s := by
  by_contra a
  let x (_ : Unit) := u
  have hx : AlgebraicIndependent K x := algebraicIndependent_unique_type_iff.mpr tu
  have d : AlgebraicIndependent K (fun i : Option Unit => i.elim s x) := by
    rw [hx.option_iff_transcendental,show Set.range x={u} by simp [x,Set.range]]
    exact IntermediateField.transcendental_adjoin_iff.mp a
  have v := d.transcendental_adjoin (show some () ∉ ({none} : Set (Option Unit)) by simp)
  rw [Set.image_singleton] at v
  exact v (IntermediateField.isAlgebraic_adjoin_iff.mp m)

lemma generated (d : IsAlgebraic K⟮s⟯ b) (m : u ∈ IntermediateField.adjoin K ({s,b} : Set L)) :
    IsAlgebraic K⟮s⟯ u := by
  let E := algebraicClosure K⟮s⟯ L
  rw [← mem_algebraicClosure_iff]
  suffices h : IntermediateField.adjoin K ({s,b} : Set L) ≤ E.restrictScalars K from h m
  rw [IntermediateField.adjoin_le_iff]
  rintro t l
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at l
  rcases l with rfl|rfl
  · exact E.algebraMap_mem ⟨t,mem_adjoin_simple_self K t⟩
  · exact mem_algebraicClosure_iff.mpr d

theorem Track.pair [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]
    (g : Track h s b a) (bf : Bounded K a) (na : ∀ i, a i≠0)
    (inf : Wide h) (tr : Transcendental K s) (nb : b≠0)
    (tu : Transcendental K u) (eq : q s (h 0)=u*b) : IsAlgebraic K⟮u⟯ (a 0) := by
  obtain ⟨d,e⟩ := g.curve bf na inf tr nb
  let M := IntermediateField.adjoin K ({s,b} : Set L)
  have v : u ∈ M := by
    have m : q s (h 0) ∈ M := M.add_mem (M.mul_mem (M.algebraMap_mem _)
      (IntermediateField.subset_adjoin K _ (by simp))) (M.algebraMap_mem _)
    rw [show u=q s (h 0)/b from (eq_div_iff nb).mpr eq.symm]
    exact M.div_mem m
      (IntermediateField.subset_adjoin K _ (by simp))
  have a₀ := exchange tu (generated d v)
  let E := algebraicClosure K⟮u⟯ L
  have su : s ∈ E := mem_algebraicClosure_iff.mpr a₀
  have bu : b ∈ E := by
    have p : u≠0 := fun j => tu (j.symm ▸ isAlgebraic_zero)
    have m : q s (h 0) ∈ E := by
      let N := E.restrictScalars K
      exact N.add_mem (N.mul_mem (N.algebraMap_mem _) su) (N.algebraMap_mem _)
    rw [show b=q s (h 0)/u from (eq_div_iff p).mpr (by rw [eq,mul_comm])]
    exact E.div_mem m (E.algebraMap_mem ⟨u,mem_adjoin_simple_self K u⟩)
  have h₀ : M ≤ E.restrictScalars K := by
    rw [show M=IntermediateField.adjoin K ({s,b}:Set L) from rfl,IntermediateField.adjoin_le_iff]
    exact Set.insert_subset su (Set.singleton_subset_iff.mpr bu)
  exact mem_algebraicClosure_iff.mp (h₀ (e 0))

#print axioms exchange
#print axioms generated
#print axioms Track.pair
end
end SigmaFan

/-! A sequence taking infinitely many values has a strictly increasing subsequence on which the values are new. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}

lemma extract {α : Type*} {f : ℕ → α} (a : (Set.range f).Infinite) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ Function.Injective (f ∘ l) := by
  have d : ∃ᶠ i in atTop, ∀ j < i, f j ≠ f i := by
    rw [frequently_atTop]
    intro n
    obtain ⟨_,⟨i,rfl⟩,u⟩ :=
      a.exists_notMem_finite ((Set.finite_Iio n).image f)
    let p (j : ℕ) := f j=f i
    have t : ∃ j, p j := ⟨i,rfl⟩
    refine ⟨Nat.find t,le_of_not_gt (fun e => u ⟨_,e,Nat.find_spec t⟩),?_⟩
    intro j e k
    exact Nat.find_min t e (k.trans (Nat.find_spec t))
  obtain ⟨l,v,w⟩ := extraction_of_frequently_atTop d
  refine ⟨l,v,fun i j e => ?_⟩
  rcases lt_trichotomy i j with a|a|a
  · exact (w _ _ (v a) e).elim
  · exact a
  · exact (w _ _ (v a) e.symm).elim

lemma repeated {α : Type*} {f : ℕ → α} {x : α} (a : ¬∀ᶠ i in atTop, f i≠x) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ i, f (l i)=x :=
  extraction_of_frequently_atTop a

def thin (p : Form K) := -p.val.2 / p.val.1

lemma root (p : Form K) (a : p.val.1≠0) : val p (thin p)=0 := by
  rw [val,thin,mul_div_cancel₀ _ a,neg_add_cancel]

def Separate (K : Type*) [Field K] [Algebra K L] (Q : ℕ → L) :=
  ∀ i j t, Q i=algebraMap K L t*Q j → Q i=Q j

def Presents (h : ℕ → Form K) (s b : L) (Q : ℕ → L) :=
  ∀ i, q s (h i)=Q i*b

#print axioms extract
#print axioms repeated
#print axioms root
end
end SigmaFan

/-! Different projective base rows cannot have a common zero. A subsequence of different base values therefore gives different affine roots. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}

lemma Separate.equal (v : Separate K Q) (n : b≠0) (nz : Q j≠0)
    (u : Q i*b=algebraMap K L c*z) (w : Q j*b=algebraMap K L d*z) : Q i=Q j := by
  have e : algebraMap K L d ≠ 0 := left_ne_zero_of_mul (w ▸ mul_ne_zero nz n)
  apply v i j (c/d)
  apply mul_right_cancel₀ n
  rw [mul_assoc,w,u,map_div₀,← mul_assoc,div_mul_cancel₀ _ e]

lemma Presents.at_root (p : Presents h s b Q) (e : val (h i) x=0) :
    Q i*b=algebraMap K L (h i).val.1*(s-algebraMap K L x) := by
  have w := congrArg (algebraMap K L) e
  rw [val,map_add,map_mul,map_zero] at w
  rw [← p i,q]
  linear_combination w

lemma Presents.at_vertical (p : Presents h s b Q) (e : (h i).val.1=0) :
    Q i*b=algebraMap K L (h i).val.2*1 := by
  rw [← p i,q,e,map_zero,zero_mul,zero_add,mul_one]

lemma Presents.wide (p : Presents h s b Q) (v : Separate K Q) (n : b≠0)
    (nz : ∀ i, Q i≠0) (w : StrictMono l) (a : Function.Injective (Q ∘ l))
    (u : ∀ i, (h (l i)).val.1≠0)
    (f : Free (fun i => (h (l i)).val.1) (fun i => (h (l i)).val.2) ∨
      ∀ i, (h (l i)).val.1=1) : Wide h := by
  refine ⟨l,fun i => thin (h (l i)),w,?_,fun i => root _ (u i),f⟩
  intro i j e
  have b₀ := p.at_root (i:=l i) (root _ (u i))
  have b₁ := p.at_root (i:=l j) (root _ (u j))
  rw [show thin (h (l i))=thin (h (l j)) from e] at b₀
  exact a (v.equal n (nz _) b₀ b₁)

#print axioms Separate.equal
#print axioms Presents.at_root
#print axioms Presents.at_vertical
#print axioms Presents.wide
end
end SigmaFan

/-! Packing a change of coordinates into nonzero forms and retaining a root subsequence. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}

def Normal (K : Type*) [Field K] [Algebra K L] (Q : ℕ → L) :=
  ∃ (h : ℕ → Form K) (s b : L), Wide h ∧ Transcendental K s ∧ b≠0 ∧ Presents h s b Q

lemma forms (nz : ∀ i, Q i≠0) (nb : b≠0) {c d : ℕ → K}
    (u : ∀ i, algebraMap K L (c i)*s+algebraMap K L (d i)=Q i*b) :
    ∃ h : ℕ → Form K, Presents h s b Q ∧ ∀ i, (h i).val=(c i,d i) := by
  have e (i : ℕ) : (c i,d i)≠(0:K × K) := by
    intro r
    apply mul_ne_zero (nz i) nb
    rw [← u i]
    have x : c i=0 := congrArg Prod.fst r
    have y : d i=0 := congrArg Prod.snd r
    simp [x,y]
  exact ⟨fun i => ⟨(c i,d i),e i⟩,u,fun _ => rfl⟩

lemma slope_one (v : Separate K Q) (nz : ∀ i, Q i≠0)
    (ts : Transcendental K s) (nb : b≠0) (w : StrictMono l) (a : Function.Injective (Q ∘ l))
    {c d : ℕ → K} (u : ∀ i, algebraMap K L (c i)*s+algebraMap K L (d i)=Q i*b)
    (t : ∀ i, c (l i)=1) : Normal K Q := by
  obtain ⟨h,p,f⟩ := forms nz nb u
  have m (i) : (h (l i)).val.1=1 := by rw [f];exact t i
  exact ⟨h,s,b,p.wide v nb nz w a (fun i => (m i).symm ▸ one_ne_zero) (.inr m),ts,nb,p⟩

#print axioms forms
#print axioms slope_one
end
end SigmaFan

/-! A parallel subfamily is normalized by rescaling, and lines through a point by the inverse linear coordinate. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}

lemma Presents.parallel (p : Presents h s b Q) (v : Separate K Q) (nz : ∀ i, Q i≠0)
    (ts : Transcendental K s) (nb : b≠0) (w : StrictMono l) (a : Function.Injective (Q ∘ l))
    (r : ∀ i, (h (l i)).val.1=x) : Normal K Q := by
  have u : x≠0 := by
    rintro rfl
    exact Nat.zero_ne_one (a (v.equal nb (nz _) (p.at_vertical (r 0)) (p.at_vertical (r 1))))
  have k := (map_ne_zero_iff _ (algebraMap K L).injective).mpr u
  have z : Transcendental K (algebraMap K L x*s) := fun m =>
    ts (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero k) (isAlgebraic_algebraMap _) m)
  apply slope_one v nz z nb w a (c:=fun i => (h i).val.1/x) (d:=fun i => (h i).val.2)
  · intro i
    rw [← p i,q,map_div₀,← mul_assoc,div_mul_cancel₀ _ k]
  · intro i
    rw [r,div_self u]

lemma Presents.through (p : Presents h s b Q) (v : Separate K Q) (nz : ∀ i, Q i≠0)
    (ts : Transcendental K s) (nb : b≠0) (w : StrictMono l) (a : Function.Injective (Q ∘ l))
    (r : ∀ i, val (h (l i)) x=y) : Normal K Q := by
  have u : y≠0 := by
    rintro rfl
    exact Nat.zero_ne_one (a (v.equal nb (nz _) (p.at_root (r 0)) (p.at_root (r 1))))
  have k := (map_ne_zero_iff _ (algebraMap K L).injective).mpr u
  have e : s-algebraMap K L x≠0 := fun t =>
    ts ((sub_eq_zero.mp t).symm ▸ isAlgebraic_algebraMap x)
  have z : Transcendental K (algebraMap K L y/(s-algebraMap K L x)) := by
    intro t
    rw [div_eq_mul_inv] at t
    have d := IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero k) (isAlgebraic_algebraMap _) t
    apply ts
    simpa using d.inv.add (isAlgebraic_algebraMap x)
  apply slope_one v nz z (div_ne_zero nb e) w a
    (c:=fun i => val (h i) x/y) (d:=fun i => (h i).val.1)
  · intro i
    rw [val,map_div₀,map_add,map_mul,← mul_div_assoc,div_mul_cancel₀ _ k,
      ← mul_div_assoc,← p i,q]
    field_simp
    ring
  · intro i
    rw [r,div_self u]

#print axioms Presents.parallel
#print axioms Presents.through
end
end SigmaFan

/-! Every sequence with infinitely many projectively different base values admits one of the two normalizations. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}

theorem Presents.normal (p : Presents h s b Q) (v : Separate K Q) (nz : ∀ i, Q i≠0)
    (ts : Transcendental K s) (nb : b≠0) (u : (Set.range Q).Infinite) : Normal K Q := by
  obtain ⟨l,w,a⟩ := extract u
  let c i := (h (l i)).val.1
  let d i := (h (l i)).val.2
  by_cases g : ∀ x : K, ∀ᶠ i in atTop, c i≠x
  · by_cases e : ∀ x y : K, ∀ᶠ i in atTop, val (h (l i)) x≠y
    · have f : Free c d := ⟨g,e⟩
      obtain ⟨n,j⟩ := eventually_atTop.mp (g 0)
      let k (i : ℕ) := n+i
      have r : StrictMono k := fun _ _ b => Nat.add_lt_add_left b n
      exact ⟨h,s,b,p.wide v nb nz (w.comp r) (a.comp r.injective)
        (fun i => j (k i) (Nat.le_add_right _ _)) (.inl (f.later n)),ts,nb,p⟩
    · obtain ⟨x,e⟩ := not_forall.mp e
      obtain ⟨y,e⟩ := not_forall.mp e
      obtain ⟨g,r,t⟩ := repeated (f:=fun i => val (h (l i)) x) e
      exact p.through v nz ts nb (w.comp r) (a.comp r.injective) t
  · obtain ⟨x,e⟩ := not_forall.mp g
    obtain ⟨k,r,t⟩ := repeated e
    exact p.parallel v nz ts nb (w.comp r) (a.comp r.injective) t

def Links (Q a : ℕ → L) : Prop :=
  ∀ i, a (i+1)*Q (i+1)^2+1=(a i+1)*(Q i^2+Q i+1)

lemma Presents.track (p : Presents h s b Q) (g : Links Q a) : Track h s b a := by
  intro i
  rw [p,p,phi]
  linear_combination b^2*g i

theorem Normal.first [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]
    (p : Normal K Q) (bf : Bounded K a) (na : ∀ i, a i≠0) (g : Links Q a)
    (tu : Transcendental K (Q 0)) : IsAlgebraic K⟮Q 0⟯ (a 0) := by
  obtain ⟨h,s,b,d,f,e,p⟩ := p
  exact (p.track g).pair bf na d f e tu (p 0)

#print axioms Presents.normal
#print axioms Presents.track
#print axioms Normal.first
end
end SigmaFan

/-! If the scale is one, a prefix dependence forces the next affine denominator to be a constant. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {f : ℕ → L}

lemma ray_poly (r : Ray K s 1 1 b z) : ∃ p : K[X], aeval s p=b := by
  induction r with
  | scalar x => exact ⟨C x,aeval_C _ _⟩
  | center => exact ⟨X,aeval_X _⟩
  | axis | root => exact ⟨1,map_one _⟩
  | add _ _ a d =>
    obtain ⟨p,h⟩ := a
    obtain ⟨q,u⟩ := d
    exact ⟨p+q,by rw [map_add,h,u]⟩
  | mul _ _ a d =>
    obtain ⟨p,h⟩ := a
    obtain ⟨q,u⟩ := d
    exact ⟨p*q,by rw [map_mul,h,u]⟩

lemma num_map {R : Type*} [CommRing R] [Algebra K R] (v : R) (h : ℕ → Form K) (j : ℕ) :
    aeval v (num h (X:K[X]) 1 j)=num h v 1 j := by
  induction j with
  | zero => exact map_one _
  | succ i t =>
    rw [num,num,map_mul,t]
    simp only [q,phi,map_add,map_mul,map_pow,AlgHom.commutes,map_one,aeval_X]

lemma prefix_constant [LinearOrder K] [IsStrictOrderedRing K] (g : Homogeneous h s 1 f)
    (o : f 0=1) (l : f (j+1) ∈ Submodule.span K (f '' Set.Iio (j+1)))
    (tr : Transcendental K s) : (h (j+1)).val.1=0 := by
  by_contra nc
  let x := thin (h (j+1))
  obtain ⟨_,r⟩ := projected g o l 1
  obtain ⟨p,v⟩ := ray_poly r
  have e : q (X:K[X]) (h (j+1))^2*p=num h X 1 (j+1) := by
    apply transcendental_iff_injective.mp tr
    rw [map_mul,v,num_map,← cleared g o,den]
    simp only [q,map_pow,map_add,map_mul,AlgHom.commutes,aeval_X]
    ring
  have s₀ : aeval x (q (X:K[X]) (h (j+1)))=0 := by
    simp only [q,map_add,map_mul,AlgHom.commutes,aeval_X]
    exact root _ nc
  have k (n : ℕ) : num h x 1 n≠0 := by
    induction n with
    | zero => exact one_ne_zero
    | succ n u => exact mul_ne_zero u (phi_pos _ one_ne_zero)
  apply k (j+1)
  rw [← num_map,← e,map_mul,map_pow,s₀,zero_pow (by decide : 2≠0),zero_mul]

#print axioms ray_poly
#print axioms num_map
#print axioms prefix_constant
end
end SigmaFan

/-! The homogeneous rank obstruction at unit scale also covers repetitions. Either the cofactor descends or only constant bases remain. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}
open SigmaMirror (specialize Ray Cubic Reflects TailSpans FromPrefix trans_pair second_leg from_prefix tail_spans norm_pos)
variable {f : ℕ → L}

lemma Homogeneous.flat [LinearOrder K] [IsStrictOrderedRing K] (g : Homogeneous h s 1 f)
    (bf : Bounded K f) (ne : f 0≠0) (tr : Transcendental K s) :
    ∃ N : ℕ, ∀ i ≥ N, (h i).val.1=0 := by
  let Y := LinearMap.mul K L (f 0)⁻¹
  let F i := Y (f i)
  have u : Homogeneous h s 1 F := by
    intro i
    change (f 0)⁻¹ * f (i+1)*_= (f 0)⁻¹*f i*_
    rw [mul_assoc,g i,mul_assoc]
  have o : F 0=1 := inv_mul_cancel₀ ne
  obtain ⟨n,p⟩ := from_prefix (f:=F) (bf.map Y)
  refine ⟨n+1,?_⟩
  rintro (_ | i) e
  · omega
  · exact prefix_constant u o (p _ (by omega)) tr

lemma edge.flat {F : Type*} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    [LinearOrder K] [IsStrictOrderedRing K] {s : F} (g : edge h s 1 a)
    (bf : Bounded K a) (tr : Transcendental K s) :
    (∃ c : F, algebraMap F L c=a 0) ∨ (∃ N : ℕ, ∀ i ≥ N, (h i).val.1=0) := by
  by_cases n : ∃ c : F, algebraMap F L c=a 0
  · exact .inl n
  let P := (Algebra.linearMap F L).range
  have d : a 0 ∉ P := n
  obtain ⟨p,k,u⟩ := Submodule.exists_dual_map_eq_bot_of_notMem d inferInstance
  have w : p 1 ∈ P.map p := ⟨1,⟨1,map_one (algebraMap F L)⟩,rfl⟩
  rw [u,Submodule.mem_bot] at w
  exact .inr ((g.forward p w).flat (bf.map (p.restrictScalars K)) k tr)

lemma Track.flat [LinearOrder K] [IsStrictOrderedRing K] (g : Track h s 1 a)
    (bf : Bounded K a) (tr : Transcendental K s) :
    a 0 ∈ K⟮s⟯ ∨ (∃ N : ℕ, ∀ i ≥ N, (h i).val.1=0) := by
  let E := K⟮s⟯
  let S : E := ⟨s,mem_adjoin_simple_self K s⟩
  have t : Transcendental K S := fun v => tr (IsAlgebraic.algHom E.val v)
  have e : edge h S 1 a := fun i => g i
  exact (e.flat bf t).imp (fun ⟨c,t⟩ => t ▸ c.property) id

#print axioms Homogeneous.flat
#print axioms edge.flat
#print axioms Track.flat
end
end SigmaFan

/-! When all bases are affine functions of the first base, either the initial cofactor is rational in it or three constant consecutive bases determine a later cofactor. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}

def Fixed (K : Type*) [Field K] [Algebra K L] (x : L) := ∃ c : K, x=algebraMap K L c

def Recovery (K : Type*) [Field K] [Algebra K L] (Q a : ℕ → L) :=
  ∀ i, Fixed K (Q i) → Fixed K (Q (i+1)) → Fixed K (Q (i+2)) → Fixed K (a i)

lemma Links.back [LinearOrder L] [IsStrictOrderedRing L] (g : Links Q a)
    (E : IntermediateField K L) (m : ∀ i, Q i ∈ E)
    (n : ℕ) (x : a n ∈ E) : a 0 ∈ E := by
  induction n with
  | zero => exact x
  | succ i ih =>
    apply ih
    have d : Q i^2+Q i+1≠0 := by simpa [phi] using (phi_pos (Q i) one_ne_zero)
    have e : a i = (a (i+1)*Q (i+1)^2+1)/(Q i^2+Q i+1)-1 := by
      rw [g i,mul_div_cancel_right₀ _ d,add_sub_cancel_right]
    rw [e]
    exact E.sub_mem (E.div_mem (E.add_mem (E.mul_mem x (pow_mem (m _) 2)) E.one_mem)
      (E.add_mem (E.add_mem (pow_mem (m _) 2) (m _)) E.one_mem)) E.one_mem

theorem affine [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]
    (nz : ∀ i, Q i≠0) (g : Links Q a) (recover : Recovery K Q a) (bf : Bounded K a)
    (tu : Transcendental K (Q 0))
    (r : ∀ i, ∃ c d : K, Q i=algebraMap K L c*Q 0+algebraMap K L d) :
    a 0 ∈ K⟮Q 0⟯ := by
  choose c d w using r
  obtain ⟨h,p,_⟩ := forms nz (one_ne_zero : (1:L)≠0) (c:=c) (d:=d) (s:=Q 0)
    (fun i => by rw [← w i,mul_one])
  rcases (p.track g).flat bf tu with u|⟨n,v⟩
  · exact u
  have y (i) (u : n≤ i) : Fixed K (Q i) := by
    have m := p i
    rw [q,v i u,map_zero,zero_mul,zero_add,mul_one] at m
    exact ⟨_,m.symm⟩
  obtain ⟨t,k⟩ := recover n (y n le_rfl) (y _ (by omega)) (y _ (by omega))
  let E := K⟮Q 0⟯
  apply g.back E _ n
  · rw [k]
    exact E.algebraMap_mem _
  intro i
  rw [w i]
  exact E.add_mem (E.mul_mem (E.algebraMap_mem _) (mem_adjoin_simple_self K _))
    (E.algebraMap_mem _)

#print axioms Links.back
#print axioms affine
end
end SigmaFan

/-! A bounded plane is generated by any pair with transcendental ratio. A constant base yields an affine family. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}
variable {W : Submodule K L} [Module.Finite K W]

lemma coordinates (d : Module.finrank K W ≤ 2) (u : s∈W) (v : b∈W)
    (nb : b≠0) (tu : Transcendental K (s/b)) (a : z∈W) :
    ∃ c t : K, z=algebraMap K L c*s + algebraMap K L t*b := by
  let f : Fin 2 → W := ![⟨s,u⟩,⟨b,v⟩]
  have l : LinearIndependent K f := by
    rw [linearIndependent_fin2]
    refine ⟨fun e => nb (congrArg Subtype.val e),fun c e => ?_⟩
    have g : algebraMap K L c*b=s := by
      simpa [f,Algebra.smul_def] using congrArg Subtype.val e
    have k : s/b=algebraMap K L c := (div_eq_iff nb).mpr g.symm
    exact tu (k.symm ▸ isAlgebraic_algebraMap c)
  have w : Submodule.span K ({⟨s,u⟩,⟨b,v⟩} : Set W)=⊤ := by
    have t := l.span_eq_top_of_card_eq_finrank (le_antisymm l.fintype_card_le_finrank
      (by simpa using d))
    rw [Set.pair_comm]
    simpa [f,Matrix.range_cons,Matrix.range_empty] using t
  have m : (⟨z,a⟩:W) ∈ Submodule.span K ({⟨s,u⟩,⟨b,v⟩} : Set W) := by rw [w];trivial
  obtain ⟨c,t,e⟩ := Submodule.mem_span_pair.mp m
  exact ⟨c,t,by simpa [Algebra.smul_def] using congrArg Subtype.val e.symm⟩

lemma fixed_affine (d : Module.finrank K W ≤ 2) (u : ∀ i, Q i∈W)
    (nz : ∀ i, Q i≠0) (tu : Transcendental K (Q 0)) (x : Fixed K (Q j)) :
    ∀ i, ∃ c t : K, Q i=algebraMap K L c*Q 0 + algebraMap K L t := by
  obtain ⟨k,e⟩ := x
  have a : (1:L) ∈ W := by
    have b := W.smul_mem k⁻¹ (u j)
    rw [Algebra.smul_def,map_inv₀,← e,inv_mul_cancel₀ (nz j)] at b
    exact b
  intro i
  obtain ⟨c,t,r⟩ := coordinates d (u 0) a one_ne_zero (by rw [div_one];exact tu) (u i)
  exact ⟨c,t,by rwa [mul_one] at r⟩

lemma presentation (d : Module.finrank K W ≤ 2) (u : ∀ i, Q i∈W)
    (nz : ∀ i, Q i≠0) (tu : Transcendental K (Q 0/Q 1)) :
    ∃ h : ℕ → Form K, Presents h (Q 0/Q 1) (Q 1)⁻¹ Q := by
  choose c t r using fun i => coordinates d (u 0) (u 1) (nz 1) tu (u i)
  obtain ⟨h,p,_⟩ := forms nz (inv_ne_zero (nz 1)) (s:=Q 0/Q 1) (c:=c) (d:=t) (fun i => by
    rw [r i]
    field_simp [nz 1])
  exact ⟨h,p⟩

#print axioms coordinates
#print axioms fixed_affine
#print axioms presentation
end
end SigmaFan

/-! Finite cofactor rank and base rank at most two force algebraic dependence of the initial pair for a sequence satisfying prime cancellation and recovery. -/

namespace SigmaFan
noncomputable section
open Filter Finset Polynomial IntermediateField
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {s b z u : L} {h : ℕ → Form K} {i j : ℕ} {a Q : ℕ → L}
variable {l : ℕ → ℕ} {x y c d : K}
variable {W : Submodule K L} [Module.Finite K W]

def Cancellation (K : Type*) [Field K] [Algebra K L] (Q : ℕ → L) :=
  ∀ i j, Q i≠Q j → IsAlgebraic K (Q i/Q j) → Fixed K (Q i)

theorem two [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]
    (d : Module.finrank K W ≤ 2) (u : ∀ i, Q i∈W) (nz : ∀ i, Q i≠0)
    (na : ∀ i, a i≠0) (g : Links Q a) (bf : Bounded K a)
    (r : Recovery K Q a) (c : Cancellation K Q) (k : (Set.range Q).Infinite)
    (e : Q 0≠Q 1) (t : Transcendental K (Q 0)) : IsAlgebraic K⟮Q 0⟯ (a 0) := by
  by_cases z : ∃ i, Fixed K (Q i)
  · obtain ⟨i,w⟩ := z
    have m := affine nz g r bf t (fixed_affine d u nz t w)
    exact isAlgebraic_algebraMap (A:=L) (⟨a 0,m⟩:K⟮Q 0⟯)
  have v : Separate K Q := by
    intro i j y r
    by_contra e
    have m : Q i/Q j=algebraMap K L y := (div_eq_iff (nz j)).mpr r
    exact z ⟨i,c i j e (m.symm ▸ isAlgebraic_algebraMap y)⟩
  have f : Transcendental K (Q 0/Q 1) := fun h => z ⟨0,c 0 1 e h⟩
  obtain ⟨h,p⟩ := presentation d u nz f
  exact (p.normal v nz f (inv_ne_zero (nz 1)) k).first bf na g t

#print axioms two
end
end SigmaFan

/-! A filter that avoids all bounded-degree equations with coefficients depending on the level. -/

namespace SigmaFan
noncomputable section
open Filter MvPolynomial
open scoped Classical
variable {I : Type} {m : I → ℕ} {x : I → Bool → ℚ} {U : Ultrafilter I}
variable {i d : ℕ} {P : ℕ → MvPolynomial Bool ℚ}

def Small (P : ℕ → MvPolynomial Bool ℚ) (d : ℕ) : Prop :=
  ∀ n, P n ≠ 0 ∧ (P n).totalDegree ≤ d

def Rich (m : I → ℕ) (x : I → Bool → ℚ) : Prop :=
  ∀ n (p : MvPolynomial Bool ℚ), p≠0 → p.totalDegree ≤ n →
    ∃ i, m i=n ∧ eval (x i) p≠0

def sampleFilter (m : I → ℕ) (x : I → Bool → ℚ) : Filter I where
  sets := {S | ∃ d P, Small P d ∧ ∀ i, d ≤ m i → eval (x i) (P (m i))≠0 → i ∈ S}
  univ_sets := ⟨0,fun _ => 1,by intro n;simp,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨d,P,p,k⟩ a
    exact ⟨d,P,p,fun i d t => a (k i d t)⟩
  inter_sets := by
    rintro S T ⟨d,P,p,k⟩ ⟨e,Q,g,r⟩
    refine ⟨d+e,fun n => P n * Q n,?_,?_⟩
    · exact fun n => ⟨mul_ne_zero (p n).1 (g n).1,
        (totalDegree_mul _ _).trans (Nat.add_le_add (p n).2 (g n).2)⟩
    intro i v w
    rw [map_mul] at w
    exact ⟨k i (by omega) (left_ne_zero_of_mul w),r i (by omega) (right_ne_zero_of_mul w)⟩

lemma Rich.nontrivial (r : Rich m x) : (sampleFilter m x).NeBot := by
  rw [neBot_iff]
  intro h
  have y : (∅ : Set I) ∈ sampleFilter m x := by rw [h];simp
  obtain ⟨d,P,p,k⟩ := y
  obtain ⟨j,l,g⟩ := r d (P d) (p d).1 (p d).2
  exact k j l.ge (by rw [l];exact g)

lemma sample_tail (a : (U : Filter I) ≤ sampleFilter m x) (n : ℕ) :
    ∀ᶠ i in (U : Filter I), n ≤ m i :=
  a (show {i | n ≤ m i} ∈ sampleFilter m x from
    ⟨n,fun _ => 1,by intro n;simp,fun _ h _ => h⟩)

lemma sample_test (a : (U : Filter I) ≤ sampleFilter m x) (p : Small P d) :
    ∀ᶠ i in (U : Filter I), eval (x i) (P (m i))≠0 :=
  a (show {i | eval (x i) (P (m i))≠0} ∈ sampleFilter m x from ⟨d,P,p,fun _ _ j => j⟩)

#print axioms Rich.nontrivial
#print axioms sample_tail
#print axioms sample_test
end
end SigmaFan

/-! The coefficient field consists of rational functions of the level, with no uniform height restriction. -/

namespace SigmaFan
noncomputable section
open Filter MvPolynomial
open scoped Classical
variable {I : Type} {m : I → ℕ} {x : I → Bool → ℚ} {U : Ultrafilter I}
variable {i d : ℕ} {P : ℕ → MvPolynomial Bool ℚ}

abbrev Packet (U : Ultrafilter I) := Germ (U : Filter I) ℚ

def obs (U : Ultrafilter I) (f : I → ℚ) : Packet U := (f : Germ (U : Filter I) ℚ)

lemma obs_eq {f g : I → ℚ} :
    obs U f=obs U g ↔ ∀ᶠ i in (U : Filter I), f i=g i := Germ.coe_eq

lemma obs_ne {f g : I → ℚ} (p : ∀ᶠ i in (U : Filter I), f i≠g i) :
    obs U f≠obs U g := fun a => (Ultrafilter.eventually_not.mp p) (obs_eq.mp a)

def level (U : Ultrafilter I) (m : I → ℕ) : Subfield (Packet U) where
  carrier := {z | ∃ v : ℕ → ℚ, obs U (fun i => v (m i))=z}
  zero_mem' := ⟨fun _ => 0,rfl⟩
  one_mem' := ⟨fun _ => 1,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨fun i => f i+g i,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨fun i => f i*g i,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,rfl⟩
    exact ⟨fun i => -f i,rfl⟩
  inv_mem' := by
    rintro _ ⟨f,rfl⟩
    exact ⟨fun i => (f i)⁻¹,rfl⟩

def code (U : Ultrafilter I) (m : I → ℕ) (g : ℕ → ℚ) : level U m :=
  ⟨obs U (fun i => g (m i)),g,rfl⟩

lemma code_def (g : ℕ → ℚ) :
    algebraMap (level U m) (Packet U) (code U m g)=obs U (fun i => g (m i)) := rfl

lemma code_onto (t : level U m) : ∃ g, code U m g=t := by
  obtain ⟨g,e⟩ := t.property
  exact ⟨g,Subtype.ext e⟩

def coords (U : Ultrafilter I) (x : I → Bool → ℚ) (k : Bool) :=
  obs U (fun i => x i k)

#print axioms obs_eq
#print axioms obs_ne
#print axioms code_def
#print axioms code_onto
end
end SigmaFan

/-! Represent each polynomial over the coefficient field by bounded-degree rational polynomials, including evaluation and individual coefficients. -/

namespace SigmaFan
noncomputable section
open Filter MvPolynomial
open scoped Classical
variable {I : Type} {m : I → ℕ} {x : I → Bool → ℚ} {U : Ultrafilter I}
variable {i d : ℕ} {P : ℕ → MvPolynomial Bool ℚ}

lemma represent (x : I → Bool → ℚ) (p : MvPolynomial Bool (level U m)) :
    ∃ (d : ℕ) (P : ℕ → MvPolynomial Bool ℚ),
      (∀ n, (P n).totalDegree ≤ d) ∧
      (∀ v, code U m (fun n => (P n).coeff v)=p.coeff v) ∧
      obs U (fun i => eval (x i) (P (m i)))=aeval (coords U x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨g,rfl⟩ := code_onto c
    refine ⟨0,fun n => C (g n),fun _ => by simp,?_,?_⟩
    · intro v
      by_cases a : 0=v
      · simp only [coeff_C,a,↓reduceIte]
      · simp only [coeff_C,a,↓reduceIte];rfl
    · simp only [eval_C,aeval_C]
      rfl
  | add p q a b =>
    obtain ⟨d,P,u,g,f⟩ := a
    obtain ⟨e,Q,w,k,t⟩ := b
    refine ⟨max d e,fun n => P n+Q n,
      fun n => (totalDegree_add _ _).trans (max_le_max (u n) (w n)),?_,?_⟩
    · intro v
      change code U m (fun n => (P n).coeff v + (Q n).coeff v) = p.coeff v + q.coeff v
      rw [← g,← k]
      rfl
    · simp only [map_add,← f,← t]
      rfl
  | mul_X p j a =>
    obtain ⟨d,P,u,g,f⟩ := a
    refine ⟨d+1,fun n => P n*X j,?_,?_,?_⟩
    · intro n
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_X];exact Nat.add_le_add_right (u n) 1)
    · intro v
      by_cases a : j ∈ v.support
      · simp only [coeff_mul_X',a,↓reduceIte,g]
      · simp only [coeff_mul_X',a,↓reduceIte];rfl
    · simp only [map_mul,eval_X,aeval_X,← f]
      rfl

lemma independent (w : (U : Filter I) ≤ sampleFilter m x) :
    AlgebraicIndependent (level U m) (coords U x) := by
  rw [algebraicIndependent_iff]
  intro p e
  obtain ⟨d,P,h,k,y⟩ := represent x p
  let Q n := if P n=0 then (1:MvPolynomial Bool ℚ) else P n
  have sm : Small Q d := by
    intro n
    unfold Q
    split
    · simp
    · exact ⟨‹_›,h n⟩
  rw [e] at y
  have t : ∀ᶠ i in (U : Filter I), eval (x i) (P (m i))=0 := obs_eq.mp y
  have a : ∀ᶠ i in (U : Filter I), P (m i)=0 := by
    filter_upwards [sample_test w sm,t] with i r u
    by_contra j
    exact r (by simpa [Q,j] using u)
  ext v
  rw [← k]
  exact (obs_eq (U:=U) (f:=fun i => (P (m i)).coeff v) (g:=fun _ => 0)).mpr (by
    filter_upwards [a] with i d
    simp [d])

#print axioms represent
#print axioms independent
end
end SigmaFan

/-! The field of quantities depending just on the level is relatively algebraically closed in the field of rational observations. -/

namespace SigmaFan
noncomputable section
open Polynomial Filter
open scoped Classical
variable {I : Type} {m : I → ℕ} {U : Ultrafilter I}
variable {f g : I → ℚ}

lemma univariate (p : Polynomial (level U m)) :
    ∃ P : ℕ → ℚ[X], ∀ f : I → ℚ, aeval (obs U f) p =
      obs U (fun i => eval (f i) (P (m i))) := by
  induction p using Polynomial.induction_on with
  | C a =>
    obtain ⟨d,rfl⟩ := code_onto a
    exact ⟨fun n => C (d n),fun f => by simp only [aeval_C,eval_C];rfl⟩
  | add p q h k =>
    obtain ⟨P,d⟩ := h
    obtain ⟨Q,e⟩ := k
    refine ⟨fun n => P n+Q n,?_⟩
    intro f
    simp only [map_add,eval_add,d,e]
    rfl
  | monomial n a _ =>
    obtain ⟨d,rfl⟩ := code_onto a
    refine ⟨fun j => C (d j)*X^(n+1),?_⟩
    intro f
    simp only [map_mul,map_pow,eval_mul,eval_pow,eval_X,eval_C,aeval_C,aeval_X]
    rfl

lemma root_on_level (p : Polynomial (level U m)) (e : aeval (obs U f) p=0) :
    ∃ c : ℕ → ℚ, aeval (obs U (fun i => c (m i))) p=0 := by
  obtain ⟨P,g⟩ := univariate p
  have a (n : ℕ) : ∃ c : ℚ, (∃ u, eval u (P n)=0) → eval c (P n)=0 := by
    by_cases k : ∃ u, eval u (P n)=0
    · obtain ⟨u,d⟩ := k
      exact ⟨u,fun _ => d⟩
    · exact ⟨0,fun r => (k r).elim⟩
  choose c y using a
  have v : ∀ᶠ i in (U : Filter I), eval (f i) (P (m i))=0 :=
    obs_eq.mp ((g f).symm.trans e)
  refine ⟨c,?_⟩
  rw [g]
  exact (obs_eq (g:=fun _ => 0)).mpr (v.mono fun i t => y (m i) ⟨f i,t⟩)

lemma scalar (h : IsAlgebraic (level U m) (obs U f)) :
    ∃ c : ℕ → ℚ, ∀ᶠ i in (U : Filter I), f i=c (m i) := by
  let p := minpoly (level U m) (obs U f)
  have d : aeval (obs U f) p=0 := minpoly.aeval _ _
  obtain ⟨c,e⟩ := root_on_level p d
  have k : p=X-C (code U m c) := by
    apply (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h.isIntegral) e
      (minpoly.monic h.isIntegral)).trans
    symm
    exact minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C _)
      (by rw [map_sub,aeval_X,aeval_C,code_def,sub_self]) (monic_X_sub_C _)
  rw [k,map_sub,aeval_X,aeval_C,code_def] at d
  exact ⟨c,obs_eq.mp (sub_eq_zero.mp d)⟩

#print axioms univariate
#print axioms root_on_level
#print axioms scalar
end
end SigmaFan

/-! Observation of a new triple at each time ensures infinitely many limiting shifts. -/

namespace SigmaFan
noncomputable section
open Filter MvPolynomial
open scoped Classical
variable {I : Type} {m : I → ℕ} {x : I → Bool → ℚ} {U : Ultrafilter I}
variable {i d : ℕ} {P : ℕ → MvPolynomial Bool ℚ}
variable {r : ℕ} {H : ℕ → ℕ → ℚ}

def Distinct {T : Type*} (h : ℕ → T) (n : ℕ) :=
  ∀ i j : ℕ, i+2≤ n → j+2≤ n → h i=h j → h (i+1)=h (j+1) → h (i+2)=h (j+2) → i=j

lemma triple_range {T : Type*} {g : ℕ → T} (a : ∀ n, Distinct g n) :
    (Set.range g).Infinite := by
  intro k
  let f (i : ℕ) := (g i,g (i+1),g (i+2))
  have u : Function.Injective f := by
    intro i j e
    simp only [f,Prod.mk.injEq] at e
    exact a (i+j+2) i j (by omega) (by omega) e.1 e.2.1 e.2.2
  apply Set.infinite_range_of_injective u
  refine (k.prod (k.prod k)).subset ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨Set.mem_range_self _,Set.mem_range_self _,Set.mem_range_self _⟩


#print axioms triple_range
end
end SigmaFan

/-! Encode a uniform bound on the rank of the cofactors by a common list of linear forms. -/

namespace SigmaFan
noncomputable section
open Filter MvPolynomial
open scoped Classical
variable {I : Type} {m : I → ℕ} {x : I → Bool → ℚ} {U : Ultrafilter I}
variable {i d : ℕ} {P : ℕ → MvPolynomial Bool ℚ}
variable {r : ℕ} {H : ℕ → ℕ → ℚ}
variable {W : ℕ → ℕ → Fin r → ℚ} {Y : I → Fin r → ℚ}

def row (l y : Fin r → ℚ) : ℚ := ∑ k, l k*y k

def vals (U : Ultrafilter I) (m : I → ℕ) (W : ℕ → ℕ → Fin r → ℚ)
    (Y : I → Fin r → ℚ) (j : ℕ) : Packet U :=
  obs U (fun i => row (W (m i) j) (Y i))

lemma sum_obs (w : Fin r → I → ℚ) (U : Ultrafilter I) :
    (∑ k, obs U (w k)) = obs U (fun i => ∑ k, w k i) := by
  change (∑ k, Germ.coeRingHom (U : Filter I) (w k)) =
    Germ.coeRingHom (U : Filter I) (fun i => ∑ k, w k i)
  rw [← map_sum]
  congr 1
  ext i
  rw [Finset.sum_apply]

lemma vals_rank (U : Ultrafilter I) (m : I → ℕ) (W : ℕ → ℕ → Fin r → ℚ)
    (Y : I → Fin r → ℚ) : Bounded (level U m) (vals U m W Y) := by
  let v (k : Fin r) := obs U (fun i => Y i k)
  have := Module.Finite.span_of_finite (level U m) (Set.finite_range v)
  apply of_space (Submodule.span (level U m) (Set.range v))
  intro j
  have e : vals U m W Y j=∑ k, code U m (fun n => W n j k) • v k := by
    change _ = ∑ k, obs U (fun i => W (m i) j k * Y i k)
    exact (sum_obs (fun k i => W (m i) j k * Y i k) U).symm
  rw [e]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self k)))


#print axioms sum_obs
#print axioms vals_rank
end
end SigmaFan

/-! Three-base recovery and chain arithmetic, from our previous rank-one argument. -/

namespace SigmaFan.Shape
noncomputable section
open Finset
open scoped Classical

variable {x y z a b c d e f n k i j : ℕ}

def tri (x : ℕ) := x^2+x+1

def Link (x y a b : ℕ) := b*y^2+1=(a+1)*tri x

lemma disjoint (p : y.Prime) (t : y%3=2) (x : ℕ) : y.Coprime (tri x) := by
  let _ : Fact (Nat.Prime y) := ⟨p⟩
  rw [p.coprime_iff_not_dvd]
  intro d
  have h := (ZMod.natCast_eq_zero_iff (tri x) y).mpr d
  simp only [tri,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
  have h3 : (x:ZMod y)^3=1 := by
    linear_combination ((x:ZMod y)-1)*h
  have nz : (x:ZMod y)≠0 := fun z => by simp [z] at h3
  have u := ZMod.pow_card_sub_one_eq_one nz
  have hy : y-1=3*(y/3)+1 := by omega
  rw [hy,pow_succ,pow_mul,h3,one_pow,one_mul] at u
  rw [u] at h
  have d3 : y∣3 := (ZMod.natCast_eq_zero_iff 3 y).mp (by norm_num at h ⊢; exact h)
  have := (Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp d3
  omega

lemma Link.back (h : Link x y a b) (g : Link x y d e) (t : b ≡ e [MOD n])
    (r : (n*y^2).Coprime (tri x)) : a ≡ d [MOD n*y^2] := by
  have ht : b*y^2 ≡ e*y^2 [MOD n*y^2] := by
    rw [Nat.ModEq,mul_comm b,mul_comm e,mul_comm n, Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact congrArg (y^2*·) t
  have l := ht.add_right 1
  rw [show b*y^2+1=_ from h,show e*y^2+1=_ from g] at l
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (l.cancel_right_of_coprime r)

theorem recover (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) :
    a ≡ d [MOD z^2*y^2] := by
  have h1 : c ≡ f [MOD 1] := by rw [Nat.ModEq]; omega
  have hz := g.back g' h1 (by simpa using (disjoint pz tz y).pow_left 2)
  rw [one_mul] at hz
  exact h.back h' hz (((disjoint pz tz x).pow_left 2).mul_left ((disjoint py ty x).pow_left 2))

lemma recover_unique (nx : n< x) (ny : n< y) (nz : n< z)
    (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (ha : a*x^2≤ n^5) (hd : d*x^2≤ n^5)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) : a=d := by
  have size : n^5< z^2*y^2*x^2 := by
    have hw : n^5≤ n^6 := by
      by_cases hn : n=0
      · simp [hn]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    apply hw.trans_lt
    rw [show n^6=n^2*n^2*n^2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left nz (by decide))
        (Nat.pow_lt_pow_left ny (by decide))) (Nat.pow_lt_pow_left nx (by decide))
  exact (recover py ty pz tz h g h' g').eq_of_lt_of_lt
    (Nat.lt_of_mul_lt_mul_right (ha.trans_lt size)) (Nat.lt_of_mul_lt_mul_right (hd.trans_lt size))

#print axioms disjoint
#print axioms recover
#print axioms recover_unique
end
end SigmaFan.Shape
namespace SigmaFan.Box
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j a b x y d h : ℕ}

structure Point (n a x : ℕ) : Prop where
  pa : a.Prime
  px : x.Prime
  ne : a≠x
  modx : x%3=2
  na : n< a
  nx : n< x
  size : a*x^2≤ n^5

lemma Point.small (p : Point n a x) : x< n^2 := by
  by_contra! v
  have u : n^5=n*(n^2)^2 := by ring
  have h := p.size
  rw [u] at h
  exact (Nat.mul_lt_mul_of_lt_of_le p.na (Nat.pow_le_pow_left v 2)
    (show 0< x^2 from pow_pos p.px.pos _)).not_ge h

lemma up (p : Point n a x) (r : SigmaFan.Shape.Link x y a b) : a*x^2< b*y^2 := by
  unfold SigmaFan.Shape.Link SigmaFan.Shape.tri at r
  have e : 0<(x+1)*(x+a) := Nat.mul_pos (by omega) (by have := p.px.pos;omega)
  nlinarith only [r,e]

lemma Point.base (p : Point n a x) (r : SigmaFan.Shape.Link x y a b) : x≠y := by
  rintro rfl
  unfold SigmaFan.Shape.Link SigmaFan.Shape.tri at r
  have e : a+x*((a+1)*(x+1))=x*(b*x) := by linarith only [r]
  have d : x∣a := (Nat.dvd_add_iff_left (dvd_mul_right x ((a+1)*(x+1)))).mpr
    (e.symm ▸ dvd_mul_right _ _)
  exact p.ne ((Nat.prime_dvd_prime_iff_eq p.px p.pa).mp d).symm

lemma impossible_gap (px : 1<x) (sh : 2<h) (sm : d^2<x+1)
    (eq : 2*x*h+h^2=x*(d+1)+1) : False := by
  have hd : h≤d := by
    by_contra! w
    have j := Nat.mul_le_mul_left x (show d+1≤h from by omega)
    nlinarith
  have small := (Nat.pow_le_pow_left hd 2).trans_lt sm
  have gt : 1<h^2 := by nlinarith
  have e : x*(d+1)=x*(2*h)+(h^2-1) := by
    rw [show x*(2*h)=2*x*h by ring]
    omega
  have z : x∣h^2-1 := (Nat.dvd_add_iff_right (dvd_mul_right x (2*h))).mpr
    (e ▸ dvd_mul_right _ (d+1))
  have := Nat.le_of_dvd (by omega) z
  omega

lemma Point.cofactor (p : Point n a x) (t : Point n b y) (r : SigmaFan.Shape.Link x y a b) :
    a≠b := by
  rintro rfl
  have g := up p r
  have xy : x< y := by
    by_contra! v
    exact g.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2))
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le xy.le
  have sh : 2< h := by have := t.modx;have := p.modx;omega
  unfold SigmaFan.Shape.Link SigmaFan.Shape.tri at r
  have e : (x+a)*(x+1)+a*x^2=a*(x+h)^2 := by linarith only [r]
  have j : a∣(x+a)*(x+1) := (Nat.dvd_add_iff_left (dvd_mul_right a (x^2))).mpr
    (e.symm ▸ dvd_mul_right _ ((x+h)^2))
  have m : ¬a∣x+a := by
    intro z
    exact p.ne ((Nat.prime_dvd_prime_iff_eq p.pa p.px).mp
      ((Nat.dvd_add_iff_left (dvd_refl a)).mpr z))
  obtain ⟨d,eq⟩ := (p.pa.dvd_mul.mp j).resolve_left m
  have lt : a*d< a*a := by
    rw [←eq,←sq]
    exact lt_of_le_of_lt p.small (Nat.pow_lt_pow_left p.na (by decide))
  have hd : 0< d := Nat.pos_of_ne_zero fun q => by rw [q,mul_zero] at eq;omega
  have sm : d^2< x+1 := by
    rw [sq,eq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left lt) hd
  apply impossible_gap p.px.one_lt sh sm
  apply Nat.eq_of_mul_eq_mul_left p.pa.pos
  nlinarith only [e,congrArg (fun z : ℕ => x*z) eq]

#print axioms Point.small
#print axioms up
#print axioms Point.base
#print axioms impossible_gap
#print axioms Point.cofactor
end
end SigmaFan.Box
/-! Separate times in a chain by looking only at three consecutive prime bases. -/

namespace SigmaFan.Box
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j : ℕ}

structure Chain (n k : ℕ) where
  q : ℕ → ℕ
  a : ℕ → ℕ
  box : ∀ i≤ k,Point n (a i) (q i)
  step : ∀ i< k,SigmaFan.Shape.Link (q i) (q (i+1)) (a i) (a (i+1))

def Chain.val (s : Chain n k) (i : ℕ) := s.a i*s.q i^2

lemma Chain.inc (s : Chain n k) (h : i< j) (l : j≤ k) : s.val i< s.val j := by
  change i+1≤j at h
  induction j,h using Nat.le_induction with
  | base => exact up (s.box i (by omega)) (s.step i l)
  | succ t _ ih =>
    exact (ih (by omega)).trans (up (s.box t (by omega)) (s.step t l))

lemma Chain.distinct (s : Chain n k) (p : i≤ k) (t : j≤ k) (e : s.val i=s.val j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((s.inc h t).ne e).elim
  · exact h
  · exact ((s.inc h p).ne e.symm).elim

lemma Chain.triple (s : Chain n k) (d : i+2≤ k) (b : j+2≤ k)
    (x : s.q i=s.q j) (y : s.q (i+1)=s.q (j+1)) (z : s.q (i+2)=s.q (j+2)) : i=j := by
  have l := s.box i (by omega)
  have m := s.box (i+1) (by omega)
  have t := s.box (i+2) d
  have h := s.step j (by omega)
  have g := s.step (j+1) (by omega)
  have a := (s.box j (by omega)).size
  rw [←x,←y] at h
  rw [←y,←z] at g
  rw [←x] at a
  have r := SigmaFan.Shape.recover_unique l.nx m.nx t.nx m.px m.modx t.px t.modx l.size a
    (s.step i (by omega)) (s.step (i+1) (by omega)) h g
  apply s.distinct (by omega) (by omega)
  simp only [Chain.val,r,x]

lemma Chain.change (s : Chain n k) (p : i< k) :
    s.q i≠s.q (i+1) ∧ s.a i≠s.a (i+1) :=
  ⟨(s.box _ p.le).base (s.step _ p),
    (s.box _ p.le).cofactor (s.box _ p) (s.step _ p)⟩

def diff (s : Chain n k) (i : ℕ) : ℤ × ℤ :=
  ((s.q (i+1):ℤ)-s.q i,(s.a (i+1):ℤ)-s.a i)

def record (s : Chain n k) : Fin k × Bool → ℚ := fun j =>
  ((if j.2 then (diff s j.1).2 else (diff s j.1).1 : ℤ):ℚ)

lemma record_ne (s : Chain n k) (p : 0< k) : record s≠0 := by
  intro h
  have l := congrFun h (⟨0,p⟩,false)
  change (((s.q 1:ℤ)-s.q 0:ℤ):ℚ)=0 at l
  have e : (s.q 1:ℤ)-s.q 0=0 := by exact_mod_cast l
  exact (s.change p).1 (Int.ofNat_inj.mp (sub_eq_zero.mp e).symm)

#print axioms Chain.inc
#print axioms Chain.triple
#print axioms Chain.change
#print axioms record_ne
end
end SigmaFan.Box

/-! Apply the finite plane-curve theorem directly to prime chains, uniformly in the box scale. -/

namespace SigmaFan
noncomputable section
open Finset Box
open scoped Classical
variable {n k r i j : ℕ} {h : ℕ → ℚ} {S : Box.Chain n k} {b : ℚ}
variable {W : ℕ → Fin r → ℚ} {y : Fin r → ℚ}

def pair (x y : ℚ) : Bool → ℚ := fun u => if u then y else x
def input (S : Box.Chain n k) : Bool → ℚ := pair (S.q 0) (S.a 0)

def Express (W : ℕ → Fin r → ℚ) (S : Box.Chain n k) (y : Fin r → ℚ) : Prop :=
  ∀ i ≤ k, row (W i) y = S.a i


end
end SigmaFan

/-! Summing the cofactor differences in a subspace of dimension less than r requires at most r coordinates, including the initial cofactor. -/

namespace SigmaFan
noncomputable section
open Finset Box
open scoped Classical
variable {n k r i j : ℕ} {h : ℕ → ℚ} {S : Box.Chain n k} {b : ℚ}
variable {W : ℕ → Fin r → ℚ} {y : Fin r → ℚ}
variable {V : Submodule ℚ (Fin k × Bool → ℚ)}

lemma pad (W : ℕ → Fin j → ℚ) (d : j ≤ r) :
    ∃ U : ℕ → Fin r → ℚ, ∀ y : Fin j → ℚ, ∃ z : Fin r → ℚ,
      ∀ i, row (U i) z = row (W i) y := by
  induction r, d using Nat.le_induction with
  | base => exact ⟨W,fun y => ⟨y,fun _ => rfl⟩⟩
  | succ r _ ih =>
    obtain ⟨U,u⟩ := ih
    refine ⟨fun i => Fin.cons 0 (U i),?_⟩
    intro y
    obtain ⟨z,h⟩ := u y
    refine ⟨Fin.cons 0 z,?_⟩
    intro i
    rw [← h i,row,Fin.sum_univ_succ]
    simp [row]

def observe (V : Submodule ℚ (Fin k × Bool → ℚ)) : ℕ → (V × ℚ) →ₗ[ℚ] ℚ
  | 0 => LinearMap.snd ℚ V ℚ
  | i+1 => observe V i + if h : i< k then
      (LinearMap.proj (⟨i,h⟩,true)).comp (V.subtype.comp (LinearMap.fst ℚ V ℚ)) else 0

lemma observed (v : record S ∈ V) (a : i≤ k) :
    observe V i (⟨record S,v⟩,S.a 0)=S.a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [observe]
    split
    case isFalse => omega
    rw [LinearMap.add_apply,ih (by omega)]
    change (S.a i:ℚ) + record S (⟨i,a⟩,true) = _
    simp [record,diff]

lemma encode (d : Module.finrank ℚ V < r) :
    ∃ W : ℕ → Fin r → ℚ, ∀ n (S : Box.Chain n k), record S ∈ V →
      ∃ y, Express W S y := by
  let B := Module.finBasis ℚ (V × ℚ)
  let D (i : ℕ) (j : Fin (Module.finrank ℚ (V × ℚ))) := observe V i (B j)
  have t : Module.finrank ℚ (V × ℚ) ≤ r := by
    rw [Module.finrank_prod,Module.finrank_self]
    omega
  obtain ⟨W,p⟩ := pad D t
  refine ⟨W,?_⟩
  intro n S v
  let x : V × ℚ := (⟨record S,v⟩,S.a 0)
  obtain ⟨y,h⟩ := p (fun j => B.repr x j)
  refine ⟨y,?_⟩
  intro i u
  rw [h]
  have e := congrArg (observe V i) (B.sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans (e.trans (observed v u))

#print axioms pad
#print axioms observed
#print axioms encode
end
end SigmaFan

/-! Three consecutive bases determine the cofactor even between samples with different box parameters. -/

namespace SigmaFan
noncomputable section
open Filter Finset Box
open scoped Classical
variable {I : Type} {m N : I → ℕ} {U : Ultrafilter I}
variable {S : ∀ i, Chain (N i) (m i)} {j k r : ℕ}
variable {f g : I → ℚ} {x : I → Bool → ℚ} {W : ℕ → ℕ → Fin r → ℚ} {Y : I → Fin r → ℚ}

lemma compare {n p k l j : ℕ} (s : Chain n k) (t : Chain p l)
    (d : j+2≤ k) (b : j+2≤ l)
    (x : s.q j=t.q j) (y : s.q (j+1)=t.q (j+1)) (z : s.q (j+2)=t.q (j+2)) :
    s.a j=t.a j := by
  have f := s.box j (by omega)
  have u := s.box (j+1) (by omega)
  have v := s.box (j+2) d
  have g := t.box j (by omega)
  have w := t.box (j+1) (by omega)
  have e := t.box (j+2) b
  have h := t.step j (by omega)
  have a := t.step (j+1) (by omega)
  have t₀ := g.size
  rw [←x,←y] at h
  rw [←y,←z] at a
  rw [←x] at t₀
  have l₀ : max n p < s.q j := max_lt f.nx (by rw [x];exact g.nx)
  have l₁ : max n p < s.q (j+1) := max_lt u.nx (by rw [y];exact w.nx)
  have l₂ : max n p < s.q (j+2) := max_lt v.nx (by rw [z];exact e.nx)
  exact Shape.recover_unique l₀ l₁ l₂ u.px u.modx v.px v.modx
    (f.size.trans (Nat.pow_le_pow_left (le_max_left n p) _))
    (t₀.trans (Nat.pow_le_pow_left (le_max_right n p) _))
    (s.step j (by omega)) (s.step (j+1) (by omega)) h a

lemma fixed_values (a : Fixed (level U m) (obs U f)) :
    ∃ c : ℕ → ℚ, ∀ᶠ i in (U : Filter I), f i=c (m i) := by
  obtain ⟨x,e⟩ := a
  obtain ⟨c,rfl⟩ := code_onto x
  exact ⟨c,obs_eq.mp e⟩

lemma constant_on {P : I → Prop} (a : ∀ᶠ i in (U : Filter I), P i)
    (b : ∀ i j, P i → P j → m i=m j → f i=f j) :
    Fixed (level U m) (obs U f) := by
  have d (n : ℕ) : ∃ v : ℚ, ∀ i, P i → m i=n → f i=v := by
    by_cases e : ∃ i, P i ∧ m i=n
    · obtain ⟨i,t,rfl⟩ := e
      exact ⟨_,fun j u l => b j i u t l⟩
    · exact ⟨0,fun i u l => (e ⟨i,u,l⟩).elim⟩
  choose c w using d
  exact ⟨code U m c, (obs_eq (g:=fun i => c (m i))).mpr (a.mono fun i h => w _ i h rfl)⟩

#print axioms compare
#print axioms fixed_values
#print axioms constant_on
end
end SigmaFan

/-! On an observation filter, primality turns fixed ratios of different bases into fixed individual bases. -/

namespace SigmaFan
noncomputable section
open Filter Finset Box
open scoped Classical
variable {I : Type} {m N : I → ℕ} {U : Ultrafilter I}
variable {S : ∀ i, Chain (N i) (m i)} {j k r : ℕ}
variable {f g : I → ℚ} {x : I → Bool → ℚ} {W : ℕ → ℕ → Fin r → ℚ} {Y : I → Fin r → ℚ}

def Q (U : Ultrafilter I) (S : ∀ i, Chain (N i) (m i)) (j : ℕ) : Packet U :=
  obs U fun i => (S i).q j
def A (U : Ultrafilter I) (S : ∀ i, Chain (N i) (m i)) (j : ℕ) : Packet U :=
  obs U fun i => (S i).a j

def Grows (U : Ultrafilter I) (m : I → ℕ) :=
  ∀ k : ℕ, ∀ᶠ i in (U : Filter I), k ≤ m i

lemma qeq : Q U S j=Q U S k ↔ ∀ᶠ i in (U : Filter I), (S i).q j=(S i).q k := by
  simp only [Q,obs_eq,Nat.cast_inj]

lemma cancel_primes {x y z w : ℕ} (p : x.Prime) (q : y.Prime) (t : z.Prime)
    (n : x≠y) (v : (x:ℚ)/y=(z:ℚ)/w) (nw : w≠0) : x=z := by
  have e : x*w=z*y := by
    have u := (div_eq_div_iff (Nat.cast_ne_zero.mpr q.ne_zero)
      (Nat.cast_ne_zero.mpr nw)).mp v
    exact_mod_cast u
  have d : x∣z*y := e ▸ dvd_mul_right x w
  exact (Nat.prime_dvd_prime_iff_eq p t).mp ((p.dvd_mul.mp d).resolve_right
    (fun r => n ((Nat.prime_dvd_prime_iff_eq p q).mp r)))

lemma Grows.cancel (a : Grows U m) : Cancellation (level U m) (Q U S) := by
  intro j k n u
  obtain ⟨c,v⟩ := scalar (f:=fun i => ((S i).q j:ℚ)/(S i).q k) u
  have d : ∀ᶠ i in (U : Filter I), (S i).q j≠(S i).q k :=
    Ultrafilter.eventually_not.mpr (mt qeq.mpr n)
  apply constant_on (((v.and d).and (a j)).and (a k))
  rintro i l ⟨⟨⟨y,b⟩,e⟩,w⟩ ⟨⟨⟨t,_⟩,h⟩,r⟩ g
  exact congrArg Nat.cast (cancel_primes ((S i).box j e).px ((S i).box k w).px
    ((S l).box j h).px b (y.trans ((congrArg c g).trans t.symm)) ((S l).box k r).px.ne_zero)

lemma Grows.recover (a : Grows U m) : Recovery (level U m) (Q U S) (A U S) := by
  intro j f g h
  obtain ⟨c,r⟩ := fixed_values f
  obtain ⟨d,t⟩ := fixed_values g
  obtain ⟨e,v⟩ := fixed_values h
  apply constant_on (((r.and t).and v).and (a (j+2)))
  rintro i l ⟨⟨⟨p,y⟩,q⟩,u⟩ ⟨⟨⟨p',y'⟩,q'⟩,u'⟩ z
  rw [congrArg c z] at p
  rw [congrArg d z] at y
  rw [congrArg e z] at q
  exact congrArg Nat.cast (compare (S i) (S l) u u'
    (Nat.cast_injective (R:=ℚ) (p.trans p'.symm))
    (Nat.cast_injective (R:=ℚ) (y.trans y'.symm))
    (Nat.cast_injective (R:=ℚ) (q.trans q'.symm)))

#print axioms qeq
#print axioms cancel_primes
#print axioms Grows.cancel
#print axioms Grows.recover
end
end SigmaFan

/-! Primality, distinct triples and the coupled recurrence persist on the sample. -/

namespace SigmaFan
noncomputable section
open Filter Finset Box
open scoped Classical
variable {I : Type} {m N : I → ℕ} {U : Ultrafilter I}
variable {S : ∀ i, Chain (N i) (m i)} {j k r : ℕ}
variable {f g : I → ℚ} {x : I → Bool → ℚ} {W : ℕ → ℕ → Fin r → ℚ} {Y : I → Fin r → ℚ}

lemma Grows.range (a : Grows U m) (S : ∀ i, Chain (N i) (m i)) :
    (Set.range (Q U S)).Infinite := by
  apply triple_range
  intro n j k v w p t r
  obtain ⟨i,⟨⟨b,c⟩,d⟩,e⟩ := ((((qeq.mp p).and (qeq.mp t)).and (qeq.mp r)).and (a n)).exists
  exact (S i).triple (v.trans e) (w.trans e) b c d

lemma Grows.bases (a : Grows U m) (S : ∀ i, Chain (N i) (m i)) (j : ℕ) : Q U S j≠0 :=
  obs_ne (f:=fun i => ((S i).q j:ℚ)) (g:=fun _ => 0)
    ((a j).mono fun i t => Nat.cast_ne_zero.mpr ((S i).box j t).px.ne_zero)

lemma Grows.factors (a : Grows U m) (S : ∀ i, Chain (N i) (m i)) (j : ℕ) : A U S j≠0 :=
  obs_ne (f:=fun i => ((S i).a j:ℚ)) (g:=fun _ => 0)
    ((a j).mono fun i t => Nat.cast_ne_zero.mpr ((S i).box j t).pa.ne_zero)

lemma Grows.change (a : Grows U m) (S : ∀ i, Chain (N i) (m i)) : Q U S 0≠Q U S 1 := by
  intro e
  obtain ⟨i,x,y⟩ := ((a 1).and (qeq.mp e)).exists
  exact ((S i).change (show 0< m i from x)).1 y

lemma Grows.links (a : Grows U m) (S : ∀ i, Chain (N i) (m i)) :
    Links (Q U S) (A U S) := by
  intro j
  apply (obs_eq (U:=U)
    (f:=fun i => ((S i).a (j+1):ℚ)*((S i).q (j+1):ℚ)^2+1)
    (g:=fun i => ((S i).a j+1:ℚ)*(((S i).q j:ℚ)^2+(S i).q j+1))).mpr
  filter_upwards [a (j+1)] with i t
  have d := (S i).step j t
  unfold Shape.Link Shape.tri at d
  exact_mod_cast d

#print axioms Grows.range
#print axioms Grows.bases
#print axioms Grows.factors
#print axioms Grows.change
#print axioms Grows.links
end
end SigmaFan

/-! Two common base columns and a bounded list of cofactor columns cannot support algebraic independence at arbitrarily large lengths. -/

namespace SigmaFan
noncomputable section
open Filter Finset Box
open scoped Classical
variable {I : Type} {m N : I → ℕ} {U : Ultrafilter I}
variable {S : ∀ i, Chain (N i) (m i)} {j k r : ℕ}
variable {f g : I → ℚ} {x : I → Bool → ℚ} {W : ℕ → ℕ → Fin r → ℚ} {Y : I → Fin r → ℚ}
variable {H : ℕ → ℕ → Fin 2 → ℚ} {B : I → Fin 2 → ℚ}

def Layout (H : ℕ → Fin 2 → ℚ) {n l : ℕ} (S : Chain n l) (b : Fin 2 → ℚ) :=
  ∀ i≤ l, row (H i) b=S.q i

lemma Grows.space (a : Grows U m) (q : ∀ i, Layout (H (m i)) (S i) (B i)) :
    ∃ V : Submodule (level U m) (Packet U), Module.Finite (level U m) V ∧
      Module.finrank (level U m) V≤2 ∧ ∀ j, Q U S j ∈ V := by
  let v (k : Fin 2) := obs U (fun i => B i k)
  refine ⟨Submodule.span (level U m) (Set.range v),
    Module.Finite.span_of_finite _ (Set.finite_range v),?_,?_⟩
  · exact (finrank_range_le_card v).trans (by simp)
  intro j
  have e : Q U S j=∑ k, code U m (fun n => H n j k) • v k := by
    change _ = ∑ k, obs U (fun i => H (m i) j k * B i k)
    rw [sum_obs]
    exact (obs_eq (f:=fun i => ((S i).q j:ℚ))
      (g:=fun i => row (H (m i) j) (B i))).mpr ((a j).mono fun i h => (q i j h).symm)
  rw [e]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self k)))

lemma Grows.bound (a : Grows U m) (q : ∀ i, Express (W (m i)) (S i) (Y i)) :
    Bounded (level U m) (A U S) := by
  have e : A U S=vals U m W Y := by
    ext1 j
    exact (obs_eq (f:=fun i => ((S i).a j:ℚ))
      (g:=fun i => row (W (m i) j) (Y i))).mpr ((a j).mono fun i h => (q i j h).symm)
  rw [e]
  exact vals_rank _ _ _ _

theorem obstruction_two (w : (U : Filter I) ≤ sampleFilter m (fun i => input (S i)))
    (q : ∀ i, Layout (H (m i)) (S i) (B i)) (e : ∀ i, Express (W (m i)) (S i) (Y i)) :
    False := by
  have a : Grows U m := sample_tail w
  have l := independent w
  obtain ⟨V,f,r,p⟩ := a.space q
  have h := two r p (a.bases S) (a.factors S) (a.links S) (a.bound e) a.recover a.cancel
    (a.range S) (a.change S) (l.transcendental false)
  have d := l.transcendental_adjoin (show true ∉ ({false} : Set Bool) by simp)
  rw [Set.image_singleton] at d
  exact d (IntermediateField.isAlgebraic_adjoin_iff.mp h)

#print axioms Grows.space
#print axioms Grows.bound
#print axioms obstruction_two
end
end SigmaFan

/-! A common equation for the initial pairs, with uniform length and degree for any two base columns. -/

namespace SigmaFan
noncomputable section
open Filter Finset Box
open scoped Classical
variable {I : Type} {m N : I → ℕ} {U : Ultrafilter I}
variable {S : ∀ i, Chain (N i) (m i)} {j k r : ℕ}
variable {f g : I → ℚ} {x : I → Bool → ℚ} {W : ℕ → ℕ → Fin r → ℚ} {Y : I → Fin r → ℚ}
variable {H : ℕ → ℕ → Fin 2 → ℚ} {B : I → Fin 2 → ℚ}
open MvPolynomial

structure Witness (H : ℕ → Fin 2 → ℚ) (W : ℕ → Fin r → ℚ) (k : ℕ) where
  n : ℕ
  S : Chain n k
  b : Fin 2 → ℚ
  y : Fin r → ℚ
  q : Layout H S b
  a : Express W S y

theorem uniform (r : ℕ) :
    ∃ k : ℕ, 0< k ∧ ∀ (H : ℕ → Fin 2 → ℚ) (W : ℕ → Fin r → ℚ),
      ∃ p : MvPolynomial Bool ℚ, p≠0 ∧ p.totalDegree ≤ k ∧
        ∀ n (S : Chain n k) b y, Layout H S b → Express W S y → eval (input S) p=0 := by
  by_contra! d
  choose H W w using fun n => d (n+1) (Nat.succ_pos n)
  let I := Σ n, Witness (H n) (W n) (n+1)
  let m (i : I) := i.1
  let l (i : I) := m i+1
  let N (i : I) := i.2.n
  let S (i : I) : Chain (N i) (l i) := i.2.S
  let X (i : I) := input (S i)
  have rich : Rich m X := by
    intro n p np e
    obtain ⟨t,s,b,y,q,a,u⟩ := w n p np (by omega)
    exact ⟨⟨n,t,s,b,y,q,a⟩,rfl,u⟩
  have := rich.nontrivial
  let U := Ultrafilter.of (sampleFilter m X)
  have g : (U : Filter I)≤ sampleFilter l X := by
    rintro A ⟨e,P,t,j⟩
    apply Ultrafilter.of_le (sampleFilter m X)
    exact ⟨e,fun n => P (n+1),fun n => t (n+1),fun i v f => j i (by unfold l;omega) f⟩
  exact obstruction_two (U:=U) (m:=l) (S:=S) (H:=fun n => H (n-1)) (W:=fun n => W (n-1))
    (B:=fun i => i.2.b) (Y:=fun i => i.2.y) g (fun i => i.2.q) (fun i => i.2.a)

#print axioms uniform
end
end SigmaFan

/-! Represent a subspace by the columns of a basis, including the case of an all-zero space. -/

namespace SigmaFan
noncomputable section
open Filter Finset Box
open scoped Classical
variable {I : Type} {m N : I → ℕ} {U : Ultrafilter I}
variable {S : ∀ i, Chain (N i) (m i)} {j k r : ℕ}
variable {f g : I → ℚ} {x : I → Bool → ℚ} {W : ℕ → ℕ → Fin r → ℚ} {Y : I → Fin r → ℚ}

def window (k : ℕ) (q : ℕ → ℕ) : Fin (k+1) → ℚ := fun i => q i

lemma columns (V : Submodule ℚ (Fin (k+1) → ℚ)) (d : Module.finrank ℚ V ≤ r) :
    ∃ H : ℕ → Fin r → ℚ, ∀ q, window k q ∈ V →
      ∃ b, ∀ i ≤ k, row (H i) b=q i := by
  let B := Module.finBasis ℚ V
  let C (i : ℕ) (j : Fin (Module.finrank ℚ V)) :=
    if h : i ≤ k then (B j).val ⟨i,Nat.lt_succ_of_le h⟩ else 0
  obtain ⟨H,p⟩ := pad C d
  refine ⟨H,?_⟩
  intro q u
  let x : V := ⟨window k q,u⟩
  obtain ⟨b,h⟩ := p (fun j => B.repr x j)
  refine ⟨b,fun i y => ?_⟩
  rw [h]
  have e := congrArg (fun a : V => a.val ⟨i,Nat.lt_succ_of_le y⟩) (B.sum_repr x)
  change (∑ j, B.repr x j • B j).val ⟨i,Nat.lt_succ_of_le y⟩ = (q i:ℚ) at e
  rw [Submodule.coe_sum,Finset.sum_apply] at e
  simpa only [row,C,y,↓reduceDIte,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    mul_comm] using e

theorem planes (r : ℕ) :
    ∃ k : ℕ, 0< k ∧ ∀ V W : Submodule ℚ (Fin (k+1) → ℚ),
      Module.finrank ℚ V≤2 → Module.finrank ℚ W≤ r →
      ∃ p : MvPolynomial Bool ℚ, p≠0 ∧ p.totalDegree ≤ k ∧
        ∀ n (S : Chain n k), window k S.q ∈ V → window k S.a ∈ W →
          MvPolynomial.eval (input S) p=0 := by
  obtain ⟨k,t,h⟩ := uniform r
  refine ⟨k,t,?_⟩
  intro V W v w
  obtain ⟨H,a⟩ := columns V v
  obtain ⟨E,d⟩ := columns W w
  obtain ⟨p,j,l,f⟩ := h H E
  refine ⟨p,j,l,?_⟩
  intro n S g c
  obtain ⟨b,u⟩ := a _ g
  obtain ⟨y,m⟩ := d _ c
  exact f n S b y u m

theorem differences (r : ℕ) :
    ∃ k : ℕ, 0< k ∧ ∀ (V : Submodule ℚ (Fin (k+1) → ℚ))
      (W : Submodule ℚ (Fin k × Bool → ℚ)), Module.finrank ℚ V≤2 →
      Module.finrank ℚ W< r → ∃ p : MvPolynomial Bool ℚ, p≠0 ∧ p.totalDegree ≤ k ∧
        ∀ n (S : Chain n k), window k S.q ∈ V → record S ∈ W →
          MvPolynomial.eval (input S) p=0 := by
  obtain ⟨k,t,h⟩ := uniform r
  refine ⟨k,t,?_⟩
  intro V W v w
  obtain ⟨H,a⟩ := columns V v
  obtain ⟨E,d⟩ := encode w
  obtain ⟨p,j,l,f⟩ := h H E
  refine ⟨p,j,l,?_⟩
  intro n S g c
  obtain ⟨b,u⟩ := a _ g
  obtain ⟨y,m⟩ := d n S c
  exact f n S b y u m

#print axioms columns
#print axioms planes
#print axioms differences
end
end SigmaFan
