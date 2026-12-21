import Mathlib

/-! Standalone Mathlib proof of SigmaYew.relation for a moving logarithmic flow at a double zero. -/

/-! A logarithmic flow may differentiate its coefficient field as well as its coordinates. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {ρ : K → R} {n : ℕ} {x y : K}

structure Test (W : Submodule F K) (U : Submodule F R) (D : K →+ K) (ρ : K → R) : Prop where
  stable : ∀ ⦃x⦄, x∈W → D x∈W
  scalar : ∀ c : F, ∃ d : F, ∀ x : K, D (c • x) = c • D x + d • x
  into : ∀ ⦃x⦄, x∈W → ρ x∈U
  add : ∀ ⦃x y⦄, x∈W → y∈W → ρ (x+y)=ρ x+ρ y
  mul : ∀ (c : F) ⦃x⦄, x∈W → ρ (c • x)=c • ρ x

def van (D : K →+ K) (ρ : K → R) (n : ℕ) (x : K) : Prop := ∀ j < n, ρ (D^[j] x) = 0

lemma van_succ : van D ρ (n+1) x ↔ van D ρ n x ∧ ρ (D^[n] x)=0 := by
  constructor
  · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),h n (Nat.lt_succ_self n)⟩
  rintro ⟨h,e⟩ i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|w
  · exact e
  exact h i w

lemma shift (h : van D ρ (n+1) x) : van D ρ n (D x) :=
  fun i hi => by rw [←iterate_succ_apply]; exact h _ (Nat.succ_lt_succ hi)

variable (h : Test W U D ρ)
include h
lemma Test.iter (xw : x∈W) (n : ℕ) : D^[n] x∈W := by
  induction n with
  | zero => exact xw
  | succ n ih => rw [iterate_succ_apply']; exact h.stable ih

lemma Test.sum (a : x∈W) (b : y∈W) (n : ℕ) :
    ρ (D^[n] (x+y)) = ρ (D^[n] x)+ρ (D^[n] y) := by
  have e : D^[n] (x+y) = D^[n] x + D^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply',ih,map_add]
  rw [e]
  exact h.add (h.iter a _) (h.iter b _)

#print axioms van_succ
#print axioms shift
#print axioms Test.iter
#print axioms Test.sum
end
end SigmaContact

/-! The leading restriction is linear on each successive vanishing space. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {ρ : K → R} {n : ℕ} {x y : K}

variable (h : Test W U D ρ)
include h

lemma Test.scale (a : x∈W) (z : van D ρ n x) (c : F) :
    ρ (D^[n] (c • x)) = c • ρ (D^[n] x) := by
  induction n generalizing x c with
  | zero => exact h.mul c a
  | succ n ih =>
    obtain ⟨d,e⟩ := h.scalar c
    obtain ⟨l,q⟩ := van_succ.mp z
    rw [iterate_succ_apply,iterate_succ_apply,e,
      h.sum (W.smul_mem c (h.stable a)) (W.smul_mem d a), ih (h.stable a) (shift z),ih a l,
      q, smul_zero,add_zero]

lemma Test.zero (n : ℕ) : ρ (D^[n] 0)=0 := by
  have a := h.sum (W.zero_mem) W.zero_mem n
  rw [zero_add] at a
  exact (add_left_cancel (show ρ (D^[n] 0)+ρ (D^[n] 0)=ρ (D^[n] 0)+0
    from a.symm.trans (add_zero _).symm))

def Test.level (n : ℕ) : Submodule F K where
  carrier := {x | x∈W ∧ van D ρ n x}
  zero_mem' := ⟨W.zero_mem,fun i _ => h.zero i⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨W.add_mem a c,fun i hi => by rw [h.sum a c, b _ hi, d _ hi, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨a,b⟩
    exact ⟨W.smul_mem c a,fun i hi => by
      rw [h.scale a (fun j hj => b j (lt_trans hj hi)),b _ hi,smul_zero]⟩

def Test.coeff (n : ℕ) : h.level n →ₗ[F] U where
  toFun x := ⟨ρ (D^[n] x.val), h.into (h.iter x.property.1 n)⟩
  map_add' a b := Subtype.ext (h.sum a.property.1 b.property.1 n)
  map_smul' c x := Subtype.ext (h.scale x.property.1 x.property.2 c)

#print axioms Test.scale
#print axioms Test.zero
#print axioms Test.level
#print axioms Test.coeff
end
end SigmaContact

/-! Vanishing to order N costs at most N times the dimension of the restricted space. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {ρ : K → R} {n : ℕ} {x y : K}

variable (h : Test W U D ρ)
include h
lemma Test.kernel (n : ℕ) :
    (LinearMap.ker (h.coeff n)).map (h.level n).subtype = h.level (n+1) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property.1,van_succ.mpr ⟨x.property.2,congrArg Subtype.val
      (LinearMap.mem_ker.mp hx)⟩⟩
  rintro x ⟨a,b⟩
  obtain ⟨c,d⟩ := van_succ.mp b
  exact ⟨⟨x,a,c⟩,LinearMap.mem_ker.mpr (Subtype.ext d),rfl⟩

variable [FiniteDimensional F W] [FiniteDimensional F U]

lemma Test.step (n : ℕ) :
    finrank F (h.level n) ≤ finrank F U + finrank F (h.level (n+1)) := by
  have : FiniteDimensional F (h.level n) :=
    Submodule.finiteDimensional_of_le (show h.level n≤ W from fun _ hx => hx.1)
  rw [←h.kernel n,Submodule.finrank_map_subtype_eq,
    ←(h.coeff n).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

lemma Test.count (n : ℕ) :
    finrank F W ≤ n*finrank F U + finrank F (h.level n) := by
  induction n with
  | zero =>
    have z : h.level 0 = W :=
      le_antisymm (fun _ hx => hx.1) (fun _ hx => ⟨hx,fun i hi => (Nat.not_lt_zero i hi).elim⟩)
    rw [z,zero_mul,zero_add]
  | succ n ih =>
    rw [Nat.succ_mul,add_assoc]
    exact ih.trans (Nat.add_le_add_left (h.step n) _)

theorem Test.bound (e : ∀ x∈W, van D ρ n x → x=0) :
    finrank F W ≤ n*finrank F U := by
  have s : h.level n=⊥ := bot_unique fun x hx => e x hx.1 hx.2
  have t := h.count n
  rw [s,finrank_bot,add_zero] at t
  exact t

#print axioms Test.kernel
#print axioms Test.step
#print axioms Test.count
#print axioms Test.bound
end
end SigmaContact

/-! At a moving zero the leading derivative detects the multiplicity in residue characteristic zero. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}

structure Flow (F : Type) [Field F] [Algebra F K] (D : K →+ K) : Prop where
  scalar : ∀ c : F, ∃ d : F, D (algebraMap F K c) = algebraMap F K d
  prod : ∀ x y, D (x*y) = D x*y + x*D y

variable (f : Flow F D)
include f

lemma Flow.smul (c : F) : ∃ d : F, ∀ z : K, D (c • z) = c • D z + d • z := by
  obtain ⟨d,w⟩ := f.scalar c
  exact ⟨d, fun z => by simp only [Algebra.smul_def, f.prod,w,add_comm]⟩

lemma Flow.unit : D 1 = 0 := by
  have h := f.prod 1 1
  simp only [mul_one,one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma Flow.pow (x : K) (n : ℕ) : D (x^(n+1)) = (n+1:K)*x^n*D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1), f.prod, ih, pow_succ, Nat.cast_succ]
    ring

lemma Flow.detect [CharZero R] (u : φ t=0) (v : φ (D t)≠0) (e : φ x≠0) (n : ℕ) :
    φ (D^[n] (x*t^n)) ≠ 0 := by
  induction n generalizing x with
  | zero => simpa
  | succ n ih =>
    have d : D (x*t^(n+1)) = (D x*t + x*(n+1:K)*D t)*t^n := by
      rw [f.prod, f.pow, pow_succ]
      ring
    rw [iterate_succ_apply,d]
    apply ih
    rw [map_add,map_mul,u,mul_zero,zero_add,map_mul,map_mul,map_add,map_natCast,map_one]
    exact mul_ne_zero (mul_ne_zero e (by exact_mod_cast (Nat.succ_ne_zero n))) v

#print axioms Flow.smul
#print axioms Flow.unit
#print axioms Flow.pow
#print axioms Flow.detect
end
end SigmaContact

/-! Dimension comparison at one moving place, for a filtration bounded by arithmetic height. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}

def ShortOrder (φ : K →ₐ[F] R) (t : K) (n : ℕ) (W : Submodule F K) :=
  ∀ x∈W, x≠0 → ∃ k< n, ∃ u, φ u≠0 ∧ x=u*t^k

theorem Flow.compare [CharZero R] [FiniteDimensional F W] [FiniteDimensional F U]
    (f : Flow F D) (st : ∀ ⦃x⦄, x∈W → D x∈W)
    (inc : ∀ ⦃x⦄, x∈W → φ x∈U) (e : ShortOrder φ t n W)
    (m : φ t=0) (p : φ (D t)≠0) :
    finrank F W ≤ n * finrank F U := by
  have h : Test W U D φ :=
    ⟨st,f.smul,inc,fun _ _ _ _ => map_add φ _ _,fun _ _ _ => map_smul φ _ _⟩
  apply h.bound
  intro x hx z
  by_contra r
  obtain ⟨k,b,u,a,w⟩ := e _ hx r
  rw [w] at z
  exact f.detect m p a k (z k b)

lemma Flow.weight (f : Flow F D) (z : K) (d : F) (h : D z = d • z) (n : ℕ) :
    D (z^n) = ((n:F)*d) • (z^n) := by
  cases n with
  | zero => simp [f.unit]
  | succ n =>
    rw [f.pow,h]
    simp only [Algebra.smul_def,Nat.cast_succ,map_mul,map_add,map_natCast,map_one,pow_succ]
    ring

#print axioms Flow.compare
#print axioms Flow.weight
end
end SigmaContact

/-! Monomials in the three coordinates span a differential space even for a varying slope. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}

abbrev Cube (d : ℕ) := Fin (d+1) × Fin (d+1) × Fin (d+1)

def powers (a q r : K) (d : ℕ) (b : Cube d) := a^b.1.val*q^b.2.1.val*r^b.2.2.val

def box (F : Type) [Field F] [Algebra F K] (a q r : K) (d : ℕ) :=
  Submodule.span F (Set.range (powers a q r d))

instance : FiniteDimensional F (box F a q r d) := by
  unfold box
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

lemma box_dim (h : LinearIndependent F (powers a q r d)) :
    finrank F (box F a q r d) = (d+1)^3 := by
  rw [box,finrank_span_eq_card h]
  simp only [Cube,Fintype.card_prod,Fintype.card_fin]
  ring

lemma Flow.combine (f : Flow F D) {c b : F} (p : D x=c • x) (h : D y=b • y) :
    D (x*y) = (c+b) • (x*y) := by
  rw [f.prod,p,h,add_smul,smul_mul_assoc,mul_smul_comm]

lemma Flow.stable (f : Flow F D) {c b : F}
    (e : D a=c • a) (p : D q=b • q) (h : D r=s • r)
    (g : x∈box F a q r d) : D x∈box F a q r d := by
  induction g using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    unfold powers
    rw [f.combine (f.combine (f.weight _ _ e _) (f.weight _ _ p _)) (f.weight _ _ h _)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ px py => rw [map_add]; exact Submodule.add_mem _ px py
  | smul k x hx ih =>
    obtain ⟨l,hl⟩ := f.smul k
    rw [hl]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ hx)

#print axioms box_dim
#print axioms Flow.combine
#print axioms Flow.stable
end
end SigmaContact

/-! At a critical value, eliminate the cofactor using the geometric sums. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}

def G (z : K) := z^2+z+1

def output (a q r : K) := (a+1)*G q*G r-1

lemma Flow.geom (f : Flow F D) (z : K) (c : F) (h : D z = c • z) :
    D (G z) = algebraMap F K c * (2*G z-(z+2)) := by
  unfold G
  rw [map_add,map_add,f.unit,f.weight z c h,h]
  simp only [Algebra.smul_def,map_mul,map_natCast]
  ring

lemma Flow.advance (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) :
    D (output a q r)* (G q*G r) =
      2*(1+algebraMap F K s)*(G q*G r)^2 -
      (output a q r+1)*((q+2)*G r+algebraMap F K s*(r+2)*G q) := by
  unfold output
  have t : D q=(1:F) • q := by rwa [one_smul]
  rw [map_sub,f.unit,f.prod,f.prod,map_add,f.unit,e,f.geom q 1 t,f.geom r s h]
  simp only [Algebra.smul_def,map_mul,map_neg,map_add,map_one,map_ofNat]
  ring

lemma mapped (φ : K →ₐ[F] R) (q : K) : φ (G q)=G (φ q) := by simp [G]

lemma critical (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (l : φ (D (output a q r))=0) :
    2*(1+algebraMap F R s)*(G (φ q)*G (φ r))^2 =
      (φ q+2)*G (φ r)+algebraMap F R s*(φ r+2)*G (φ q) := by
  have t := congrArg φ (f.advance e p h)
  simp only [map_mul,map_add,map_pow,map_sub,map_one,map_ofNat,AlgHom.commutes,mapped,
    m,l,zero_add,zero_mul,one_mul] at t
  exact sub_eq_zero.mp t.symm

#print axioms Flow.geom
#print axioms Flow.advance
#print axioms mapped
#print axioms critical
end
end SigmaContact

/-! A residue map gives a Taylor series intertwining a derivation with the formal derivative. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
variable {F R E : Type} [Field F] [CommRing R] [Algebra F R] [Field E] [CharZero E]
variable (D : Derivation F R R) (f : R →+* E)

def taylor (x : R) : E⟦X⟧ :=
  PowerSeries.mk (fun n => f (D^[n] x) / (n.factorial:E))

omit [CharZero E] in
lemma start (x : R) : coeff 0 (taylor D f x)=f x := by
  simp [taylor]

lemma shiftedTaylor (x : R) : (@PowerSeries.derivative E _) (taylor D f x)=taylor D f (D x) := by
  ext n
  rw [coeff_derivative,taylor,taylor,coeff_mk,coeff_mk,Function.iterate_succ_apply,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have h : (n:E)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

omit [CharZero E] in
lemma atConstant {x : R} (z : D x=0) : taylor D f x=C (f x) := by
  ext n
  cases n with
  | zero => simp [start]
  | succ n =>
    have u : ∀ k : ℕ,D^[k] 0=0 := fun k => Function.iterate_fixed D.map_zero k
    simp [taylor,Function.iterate_succ_apply,z,u]

omit [CharZero E] in
lemma sumTaylor (x y : R) : taylor D f (x+y)=taylor D f x+taylor D f y := by
  ext n
  have e : D^[n] (x+y)=D^[n] x+D^[n] y := by
    induction n with
    | zero => rfl
    | succ n h => simp only [Function.iterate_succ_apply',h,map_add]
  simp only [taylor,coeff_mk,map_add,e,add_div]

#print axioms start
#print axioms shiftedTaylor
#print axioms atConstant
#print axioms sumTaylor
end
end SigmaGeometric

/-! Leibniz gives multiplicativity by induction on the coefficient. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
variable {F R E : Type} [Field F] [CommRing R] [Algebra F R] [Field E] [CharZero E]
variable (D : Derivation F R R) (f : R →+* E)

lemma prodCoeff (n : ℕ) (x y : R) :
    coeff n (taylor D f (x*y)) = coeff n (taylor D f x*taylor D f y) := by
  induction n generalizing x y with
  | zero => rw [coeff_mul]; simp [start]
  | succ n h =>
    have w : (n:E)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_right_cancel₀ w
    rw [←coeff_derivative,←coeff_derivative,shiftedTaylor,D.leibniz,
      smul_eq_mul,smul_eq_mul,sumTaylor,map_add,h,h,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul,shiftedTaylor,shiftedTaylor,map_add]

def lift : R →+* E⟦X⟧ where
  toFun := taylor D f
  map_one' := by rw [atConstant D f D.map_one_eq_zero,map_one,map_one]
  map_zero' := by rw [atConstant D f D.map_zero,map_zero,map_zero]
  map_add' := sumTaylor D f
  map_mul' := fun x y => PowerSeries.ext fun n => prodCoeff D f n x y

lemma vanishes {x : R} (e : D x=0) (h : f x=0) : lift D f x=0 := by
  change taylor D f x=0
  rw [atConstant D f e,h,map_zero]

lemma detected {x : R} (h : (@PowerSeries.derivative E _) (lift D f x)=0) : f (D x)=0 := by
  change (@PowerSeries.derivative E _) (taylor D f x)=0 at h
  rw [shiftedTaylor] at h
  rw [←start D f (D x),h,map_zero]

#print axioms prodCoeff
#print axioms vanishes
#print axioms detected
end
end SigmaGeometric

/-! Bidegree bounds for spans of powers of the two residues. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

def panel (F : Type) [Field F] [Algebra F R] (Q T : R) (i j : ℕ) :=
  Submodule.span F {b | ∃ x≤ i, ∃ y≤ j, Q^x*T^y=b}

lemma tile (e : i≤ i') (h : j≤ j') :
    Q^i*T^j∈panel F Q T i' j' := Submodule.subset_span ⟨_,e,_,h,rfl⟩

lemma panel_le (e : i≤ i') (h : j≤ j') : panel F Q T i j ≤ panel F Q T i' j' := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,a,_,b,rfl⟩
  exact tile (a.trans e) (b.trans h)

lemma panel_mul (u : z∈panel F Q T i j) (v : w∈panel F Q T i' j') :
    z*w∈panel F Q T (i+i') (j+j') := by
  induction u using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    induction v using Submodule.span_induction with
    | mem w e =>
      obtain ⟨l,hl,m,hm,rfl⟩ := e
      rw [mul_mul_mul_comm,←pow_add,←pow_add]
      exact tile (Nat.add_le_add hx hl) (Nat.add_le_add hy hm)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a

lemma panel_one : (1:R)∈panel F Q T i j := by
  simpa using (tile (F:=F) (Q:=Q) (T:=T) (Nat.zero_le i) (Nat.zero_le j))

lemma panel_pow (h : z∈panel F Q T i j) (n : ℕ) :
    z^n∈panel F Q T (n*i) (n*j) := by
  induction n with
  | zero => rw [pow_zero]; exact panel_one
  | succ n ih => rw [pow_succ,Nat.succ_mul,Nat.succ_mul]; exact panel_mul ih h

#print axioms tile
#print axioms panel_le
#print axioms panel_mul
#print axioms panel_one
#print axioms panel_pow
end
end SigmaContact

/-! Subtract the unique term of bidegree four in each variable. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

lemma flip (h : z∈panel F Q T i j) : z∈panel F T Q j i := by
  apply (show panel F Q T i j ≤ panel F T Q j i from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨a,e,b,g,rfl⟩
  rw [mul_comm]
  exact tile g e

lemma along (e : k≤ i) : Q^k∈panel F Q T i j := by
  simpa using (tile (F:=F) (Q:=Q) (T:=T) e (Nat.zero_le j))

lemma first : Q∈panel F Q T 1 0 := by
  simpa using (along (F:=F) (Q:=Q) (T:=T) (j:=0) le_rfl : Q^1∈panel F Q T 1 0)

lemma plus_two : Q+2∈panel F Q T 1 0 := by
  rw [←one_add_one_eq_two]
  exact Submodule.add_mem _ first (Submodule.add_mem _ panel_one panel_one)

lemma geo : G Q∈panel F Q T 2 0 :=
  Submodule.add_mem _ (Submodule.add_mem _ (along le_rfl)
    (panel_le (by decide : 1≤2) le_rfl first)) panel_one

lemma low : G Q^2 - Q^4∈panel F Q T 3 0 := by
  have t : G Q^2 - Q^4 = (2:F) • (Q^3)+(3:F) • (Q^2)+(2:F) • Q+1 := by
    simp only [G,Algebra.smul_def,map_ofNat]
    ring
  rw [t]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (along le_rfl)) (Submodule.smul_mem _ _ (along (by decide))))
    (Submodule.smul_mem _ _ (panel_le (by decide : 1≤3) le_rfl first))) panel_one

lemma geo_prod : G Q*G T∈panel F Q T 2 2 := by
  have h := panel_mul (geo (F:=F) (Q:=Q) (T:=T)) (flip (geo (F:=F) (Q:=T) (T:=Q)))
  exact h

lemma joined : Q^4*T^4-(G Q*G T)^2∈panel F Q T 3 4 ⊔ panel F Q T 4 3 := by
  have e : Q^4*T^4-(G Q*G T)^2 = -((G Q^2-Q^4)*G T^2)-Q^4*(G T^2-T^4) := by ring
  rw [e]
  refine Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.mem_sup_left ?_))
    (Submodule.mem_sup_right ?_)
  · have h := panel_mul (low (F:=F) (Q:=Q) (T:=T))
      (panel_pow (flip (geo (F:=F) (Q:=T) (T:=Q))) 2)
    exact h
  have h := panel_mul (along (F:=F) (Q:=Q) (T:=T) (i:=4) (j:=0) le_rfl)
    (flip (low (F:=F) (Q:=T) (T:=Q)))
  exact h

#print axioms flip
#print axioms along
#print axioms first
#print axioms plus_two
#print axioms geo
#print axioms low
#print axioms geo_prod
#print axioms joined
end
end SigmaContact

/-! The critical relation reduces the common fourth powers to two narrow strips. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

def edge (F : Type) [Field F] [Algebra F R] (Q T : R) (n : ℕ) :=
  panel F Q T 3 n ⊔ panel F Q T n 3

lemma right_side (s : F) :
    (Q+2)*G T+algebraMap F R s*(T+2)*G Q∈panel F Q T 2 2 := by
  have h := panel_mul (plus_two (F:=F) (Q:=Q) (T:=T)) (flip (geo (F:=F) (Q:=T) (T:=Q)))
  have e := panel_mul (flip (plus_two (F:=F) (Q:=T) (T:=Q))) (geo (F:=F) (Q:=Q) (T:=T))
  rw [mul_assoc (algebraMap F R s),←Algebra.smul_def]
  exact Submodule.add_mem _ (panel_le (by decide : 1≤2) le_rfl h)
    (Submodule.smul_mem _ _ (panel_le le_rfl (by decide : 1≤2) e))

lemma corner [CharZero F] (hs : 1+s≠0)
    (h : 2*(1+algebraMap F R s)*(G Q*G T)^2 = (Q+2)*G T+algebraMap F R s*(T+2)*G Q) :
    Q^4*T^4∈edge F Q T 4 := by
  have n : (2:F)*(1+s)≠0 := mul_ne_zero (by norm_num) hs
  have z : (2*(1+s)) • (G Q*G T)^2∈panel F Q T 2 2 := by
    rw [Algebra.smul_def, map_mul, map_add, map_one, map_ofNat,h]
    exact right_side s
  have p := (panel F Q T 2 2).smul_mem ((2*(1+s))⁻¹) z
  rw [inv_smul_smul₀ n] at p
  have e := Submodule.add_mem (edge F Q T 4) joined (Submodule.mem_sup_left
    (panel_le (by decide : 2≤3) (by decide : 2≤4) p))
  rwa [sub_add_cancel] at e

#print axioms right_side
#print axioms corner
end
end SigmaContact

/-! Repeated reduction at the corner retains only powers with one exponent below four. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

lemma reduce (h : Q^4*T^4∈edge F Q T 4) (i j : ℕ) :
    Q^(i+4)*T^(j+4) ∈ panel F Q T (i+3) (j+4) ⊔ panel F Q T (i+4) (j+3) := by
  obtain ⟨x,a,y,b,e⟩ := Submodule.mem_sup.mp h
  have z : Q^i*T^j∈panel F Q T i j := tile le_rfl le_rfl
  have g := Submodule.add_mem (panel F Q T (i+3) (j+4) ⊔ panel F Q T (i+4) (j+3))
    (Submodule.mem_sup_left (panel_mul z a)) (Submodule.mem_sup_right (panel_mul z b))
  rw [←mul_add,e] at g
  rw [pow_add,pow_add,mul_mul_mul_comm]
  exact g

lemma strips (h : Q^4*T^4∈edge F Q T 4) (n : ℕ) :
    panel F Q T n n ≤ edge F Q T n := by
  have key (k : ℕ) (i j : ℕ) (lo : i≤ n) (hi : j≤ n) (bound : i+j≤ k) :
      Q^i*T^j∈edge F Q T n := by
    induction k using Nat.strong_induction_on generalizing i j with
    | h k ih =>
      by_cases e : i≤3
      · exact Submodule.mem_sup_left (tile e hi)
      by_cases f : j≤3
      · exact Submodule.mem_sup_right (tile lo f)
      obtain ⟨i,rfl⟩ : ∃ i', i=i'+4 := ⟨i-4,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j', j=j'+4 := ⟨j-4,by omega⟩
      refine (show panel F Q T (i+3) (j+4) ⊔ panel F Q T (i+4) (j+3) ≤
        edge F Q T n from ?_) (reduce h i j)
      apply sup_le <;> apply Submodule.span_le.mpr <;> rintro _ ⟨u,h₁,v,h₂,rfl⟩ <;>
        exact ih (u+v) (by omega) u v (by omega) (by omega) le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨i,a,j,b,rfl⟩
  exact key _ i j a b le_rfl

#print axioms reduce
#print axioms strips
end
end SigmaContact

/-! Two strips have linear dimension in the width of the square of exponents. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

def flat (Q T : R) (i j : ℕ) (z : Fin (i+1) × Fin (j+1)) := Q^z.1.val*T^z.2.val

lemma as_flat : panel F Q T i j = Submodule.span F (Set.range (flat Q T i j)) := by
  apply congrArg (Submodule.span F)
  ext x
  constructor
  · rintro ⟨l,a,m,b,rfl⟩
    exact ⟨(⟨l,Nat.lt_succ_iff.mpr a⟩,⟨m,Nat.lt_succ_iff.mpr b⟩),rfl⟩
  rintro ⟨⟨l,m⟩,rfl⟩
  exact ⟨l.val,Nat.lt_succ_iff.mp l.isLt,m.val,Nat.lt_succ_iff.mp m.isLt,rfl⟩

instance : FiniteDimensional F (panel F Q T i j) := by
  rw [as_flat]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

lemma panel_dim : finrank F (panel F Q T i j) ≤ (i+1)*(j+1) := by
  rw [as_flat]
  have h := finrank_range_le_card (R:=F) (flat Q T i j)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

instance : FiniteDimensional F (edge F Q T n) := by unfold edge; infer_instance

lemma edge_dim : finrank F (edge F Q T n) ≤ 8*(n+1) := by
  unfold edge
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    ((Nat.add_le_add panel_dim panel_dim).trans ?_)
  omega

#print axioms as_flat
#print axioms panel_dim
#print axioms edge_dim
end
end SigmaContact

/-! After clearing one common denominator the entire box maps to bidegree at most three times its side. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

lemma cancelled (m : (A+1)*z=1) (e : i≤ d) :
    z^d*A^i=(1-z)^i*z^(d-i) := by
  have h : 1-z=z*A := by linear_combination m.symm
  rw [h,mul_pow,mul_right_comm,←pow_add,Nat.add_sub_of_le e]

lemma bidegrees (m : (A+1)*(G Q*G T)=1) (e : i≤ d) (u : j≤ d) (v : k≤ d) :
    (G Q*G T)^d*(A^i*Q^j*T^k)∈panel F Q T (3*d) (3*d) := by
  rw [←mul_assoc,←mul_assoc,cancelled m e,mul_assoc _ (Q^j)]
  have c := geo_prod (F:=F) (Q:=Q) (T:=T)
  have l := panel_mul (panel_mul (panel_pow (Submodule.sub_mem _ panel_one c) i)
    (panel_pow c (d-i))) (tile (F:=F) (Q:=Q) (T:=T) u v)
  exact panel_le (by omega : i*2+(d-i)*2+d≤3*d) (by omega : i*2+(d-i)*2+d≤3*d) l

lemma after (m : φ (output a q r)=0) :
    (φ a+1)*(G (φ q)*G (φ r)) = 1 := by
  unfold output at m
  rw [map_sub,map_one,map_mul,map_mul,map_add,map_one,mapped,mapped,mul_assoc] at m
  exact sub_eq_zero.mp m

lemma clear (m : φ (output a q r)=0) (h : x∈box F a q r d) :
    (G (φ q)*G (φ r))^d*φ x∈panel F (φ q) (φ r) (3*d) (3*d) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i,j,k⟩,rfl⟩ := hx
    simp only [powers,map_mul,map_pow]
    exact bidegrees (after m) (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ k.isLt)
  | zero => rw [map_zero,mul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ u v => rw [map_add,mul_add];exact Submodule.add_mem _ u v
  | smul _ _ _ u => rw [map_smul,mul_smul_comm];exact Submodule.smul_mem _ _ u

#print axioms cancelled
#print axioms bidegrees
#print axioms after
#print axioms clear
end
end SigmaContact

/-! Scale the residue map by the common denominator and count the surviving dimensions. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

theorem Flow.scaled [CharZero R] [FiniteDimensional F W] [FiniteDimensional F U]
    (f : Flow F D) (st : ∀ ⦃x⦄, x∈W → D x∈W)
    (g : z≠0) (inc : ∀ ⦃x⦄, x∈W → z*φ x∈U) (e : ShortOrder φ t n W)
    (m : φ t=0) (p : φ (D t)≠0) :
    finrank F W ≤ n * finrank F U := by
  have h : Test W U D (fun x => z*φ x) :=
    ⟨st,f.smul,inc,fun _ _ _ _ => by rw [map_add,mul_add],
      fun _ _ _ => by rw [map_smul,mul_smul_comm]⟩
  apply h.bound
  intro x hx w
  by_contra r
  obtain ⟨k,b,u,a,v⟩ := e _ hx r
  rw [v] at w
  exact mul_ne_zero g (f.detect m p a k) (w k b)

theorem Flow.clamp [CharZero F] [CharZero R] (f : Flow F D) (hs : 1+s≠0)
    (e : D a=(-2*(1+s)) • a) (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (l : φ (D (output a q r))=0)
    (o : ShortOrder φ t n (box F a q r d)) (v : φ t=0) (w : φ (D t)≠0) :
    finrank F (box F a q r d) ≤ n*(8*(3*d+1)) := by
  have u := corner hs (critical f e p h m l)
  have g := right_ne_zero_of_mul_eq_one (after m)
  have st : ∀ ⦃x⦄, x∈box F a q r d → D x∈box F a q r d :=
    fun _ k => f.stable e (show D q=(1:F) • q by rwa [one_smul]) h k
  have b := f.scaled (φ:=φ) (U:=edge F (φ q) (φ r) (3*d)) st (pow_ne_zero d g)
    (fun _ a => strips u _ (clear m a)) o v w
  exact b.trans (Nat.mul_le_mul_left n edge_dim)

#print axioms Flow.scaled
#print axioms Flow.clamp
end
end SigmaContact

/-! Degrees at most 72 in each variable suffice when the order is at most 216. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

theorem dependence [CharZero F] [CharZero R] (f : Flow F D) (hs : 1+s≠0)
    (e : D a=(-2*(1+s)) • a) (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (l : φ (D (output a q r))=0)
    (o : ShortOrder φ t 217 (box F a q r 72)) (v : φ t=0) (w : φ (D t)≠0) :
    ¬LinearIndependent F (powers a q r 72) := by
  intro i
  have y := f.clamp hs e p h m l o v w
  rw [box_dim i] at y
  exact (by decide : ¬(72+1)^3 ≤ 217 * (8 * (3*72+1))) y

lemma Flow.square 
    (f : Flow F D) (b : K) (r₀ : output a q r=b*t^2) (v : φ t=0) :
    φ (output a q r)=0 ∧ φ (D (output a q r))=0 := by
  rw [r₀,pow_two,f.prod,f.prod t t]
  simp [v]

#print axioms dependence
#print axioms Flow.square
end
end SigmaContact

/-! A dependence among logarithmic eigenvectors differentiates to coefficient equations. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {I V : Type} [AddCommGroup V] [Module F V] {g : K →ₗ[F] V} {u : I → K}
variable {α : F} {β c b : I → F} {B : Submodule F V}

def Ratio (D : K →+ K) (w : F) : Prop :=
  ∃ c : F, c≠0 ∧ D (algebraMap F K c) = algebraMap F K (w*c)

lemma Flow.one_term (f : Flow F D) (z : K) (h : D z=α • z) {a₀ b₀ : F}
    (p : D (algebraMap F K a₀)=algebraMap F K b₀) :
    D (a₀ • z)=(b₀+α*a₀) • z := by
  rw [Algebra.smul_def,f.prod,p,h,Algebra.smul_def,Algebra.smul_def,map_add,map_mul]
  ring

lemma equations [Fintype I] (f : Flow F D) (clean : ∀ z, g z=0 → g (D z)=0)
    (e : D x=α • x) (p : ∀ i, D (u i)=β i • u i)
    (h : LinearIndependent F (g ∘ u)) (a₀ : ∑ i, c i • g (u i)=g x)
    (r : ∀ i, D (algebraMap F K (c i))=algebraMap F K (b i)) :
    ∀ i, b i=(α-β i)*c i := by
  have w : g (∑ i, c i • u i - x)=0 := by
    rw [map_sub,map_sum]
    simp only [map_smul,a₀,sub_self]
  have l := clean _ w
  rw [map_sub,map_sum] at l
  simp only [fun i => f.one_term _ (p i) (r i),e,map_sub,map_sum,map_smul] at l
  rw [←a₀,Finset.smul_sum] at l
  simp only [smul_smul,←Finset.sum_sub_distrib,←sub_smul] at l
  intro i
  have k := Fintype.linearIndependent_iff.mp h
    (fun j => b j+β j*c j-α*c j) l i
  linear_combination k

#print axioms Flow.one_term
#print axioms equations
end
end SigmaContact

/-! A spanning relation only uses vectors whose weights differ by a logarithmic derivative. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {I V : Type} [AddCommGroup V] [Module F V] {g : K →ₗ[F] V} {u : I → K}
variable {α : F} {β c b : I → F} {B : Submodule F V}

lemma project [Finite I] (f : Flow F D) (clean : ∀ z, g z=0 → g (D z)=0)
    (e : D x=α • x) (p : ∀ i, D (u i)=β i • u i)
    (l : g x∈Submodule.span F (Set.range (g ∘ u)))
    (h : ∀ i, Ratio D (α-β i) → g (u i)∈B) : g x∈B := by
  obtain ⟨J,m,j,w,a₀⟩ := exists_linearIndependent' F (g ∘ u)
  have : Finite J := Finite.of_injective m j
  let := Fintype.ofFinite J
  rw [←w] at l
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp l
  choose b hb using fun i => f.scalar (c i)
  have k := equations (g:=g) (u:=u ∘ m) (β:=β ∘ m) (c:=c)
    f clean e (fun i => p (m i)) a₀ hc hb
  rw [←hc]
  apply Submodule.sum_mem
  intro i _
  by_cases r : c i=0
  · rw [r,zero_smul]; exact B.zero_mem
  exact B.smul_mem _ (h _ ⟨c i,r,(hb i).trans (congrArg (algebraMap F K) (k i))⟩)

lemma project_set [Finite I] (f : Flow F D) (clean : ∀ z, g z=0 → g (D z)=0)
    (e : D x=α • x) (p : ∀ i, D (u i)=β i • u i)
    {S : Set I} (l : g x∈Submodule.span F ((g ∘ u) '' S))
    (h : ∀ i∈S, Ratio D (α-β i) → g (u i)∈B) : g x∈B := by
  apply project (u:=fun i : S => u i.val) (β:=fun i => β i.val)
    f clean e (fun i => p i.val) _ (fun i => h _ i.property)
  refine Submodule.span_mono ?_ l
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨⟨i,hi⟩,rfl⟩

#print axioms project
#print axioms project_set
end
end SigmaContact

/-! The two weights of a monomial after the starting state is held fixed. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

def left (b : Cube d) := (b.2.1.val:ℤ)-2*b.1.val
def right (b : Cube d) := (b.2.2.val:ℤ)-2*b.1.val
def rate (s : F) (b : Cube d) : F := (left b : F) + (right b : F)*s
def source (a q r : K) := a*(q*r)^2
def adjust (q r : K) (b : Cube d) :=
  q^(2*d+b.2.1.val-2*b.1.val)*r^(2*d+b.2.2.val-2*b.1.val)

lemma measured (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (b : Cube d) :
    D (powers a q r d b)=rate s b • powers a q r d b := by
  unfold powers
  rw [f.combine (f.combine (f.weight _ _ e _)
    (f.weight _ _ (show D q=(1:F) • q by rwa [one_smul]) _)) (f.weight _ _ h _)]
  congr 1
  unfold rate left right
  push_cast
  ring

lemma lifted (a q r : K) (b : Cube d) :
    powers a q r d b * (q*r)^(2*d) = source a q r ^ b.1.val * adjust q r b := by
  have p : 2*b.1.val≤2*d := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ b.1.isLt)
  unfold powers source adjust
  rw [mul_pow a,←pow_mul,mul_pow,mul_pow,mul_assoc (a^_),mul_assoc (a^_),mul_assoc (a^_)]
  rw [mul_mul_mul_comm (q^(2*b.1.val)),←pow_add,←pow_add,
    Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)]
  rw [pow_add,pow_add]
  ring

lemma same (u : left b=left c) (v : right b=right c) (q r : K) :
    adjust q r b=adjust q r c := by
  unfold left at u
  unfold right at v
  unfold adjust
  congr 2 <;> omega

lemma different (u : left b=left c) (v : right b=right c) (h : b≠c) :
    b.1.val≠c.1.val := by
  unfold left at u
  unfold right at v
  intro e
  apply h
  exact Prod.ext (Fin.ext e) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

#print axioms measured
#print axioms lifted
#print axioms same
#print axioms different
end
end SigmaContact

/-! Within a pair of weights, independence reduces to the powers of the known input. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

def others (F : Type) [Field F] [Algebra F K] (z : K) (i : ℕ) :=
  Submodule.span F ((fun j : ℕ => z^j) '' (Set.univ \ {i}))

def slab (F : Type) [Field F] [Algebra F K] (a q r : K) (b : Cube d) :=
  ((others F (source a q r) b.1.val).map ((LinearMap.mul F K) (adjust q r b))).comap
    ((LinearMap.mul F K) ((q*r)^(2*d)))

lemma allow (u : left b=left c) (v : right b=right c) (h : b≠c) :
    powers a q r d c∈slab F a q r b := by
  refine ⟨source a q r ^ c.1.val,Submodule.subset_span
    ⟨_,⟨Set.mem_univ _,(different u v h).symm⟩,rfl⟩,?_⟩
  change adjust q r b*source a q r^c.1.val=(q*r)^(2*d)*powers a q r d c
  rw [mul_comm _ (powers ..),lifted,same u v,mul_comm]

lemma deny [IsDomain K] (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (u : q≠0) (v : r≠0) (b : Cube d) :
    powers a q r d b∉slab F a q r b := by
  rintro ⟨z,h,e⟩
  change adjust q r b*z=(q*r)^(2*d)*powers a q r d b at e
  rw [mul_comm _ (powers ..),lifted,mul_comm (source .. ^ _)] at e
  have m : adjust q r b≠0 := mul_ne_zero (pow_ne_zero _ u) (pow_ne_zero _ v)
  have j := mul_left_cancel₀ m e
  subst z
  exact linearIndependent_iff_notMem_span.mp l _ h

#print axioms allow
#print axioms deny
end
end SigmaContact

/-! A bounded relation forces a short integral combination of the two rates to be a logarithmic derivative. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

def Resonance (D : K →+ K) (s : F) (N : ℕ) :=
  ∃ m n : ℤ, m.natAbs≤ N ∧ n.natAbs≤ N ∧ (m≠0 ∨ n≠0) ∧ Ratio D ((m:F)+(n:F)*s)

lemma aligned (h : ¬Resonance D s (3*d)) (p : Ratio D (rate s b-rate s c)) :
    left b=left c ∧ right b=right c := by
  by_contra t
  apply h
  refine ⟨left b-left c,right b-right c,?_,?_,?_,?_⟩
  · unfold left
    omega
  · unfold right
    omega
  · omega
  convert! p using 1
  unfold rate
  push_cast
  ring

theorem resonance [IsDomain K] (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (m : q≠0) (n : r≠0) (bad : ¬LinearIndependent F (powers a q r d)) :
    Resonance D s (3*d) := by
  by_contra z
  apply bad
  apply linearIndependent_iff_notMem_span.mpr
  intro b w
  apply deny l m n b
  refine project_set (B:=slab F a q r b) (β:=rate s) (g:=LinearMap.id (R:=F) (M:=K)) (S:=Set.univ \ {b}) (u:=powers a q r d)
    f ?_ (measured f e p h b) (measured f e p h) w ?_
  · exact fun x u => by change x=0 at u;change D x=0;rw [u,map_zero]
  intro c hc k
  obtain ⟨u,v⟩ := aligned z k
  exact allow u v (Ne.symm hc.2)

#print axioms aligned
#print axioms resonance
end
end SigmaContact

/-! Removing the constant term leaves seventeen distinct pairs of weights. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

def terms : Finset (Cube 2) := (Finset.univ.filter fun j => j.1.val≤1).erase (0,0,0)

lemma expansion (a q r : K) : ∑ b∈terms, powers a q r 2 b=output a q r := by
  let U : Finset (Cube 2) := Finset.univ.filter fun j => j.1.val≤1
  have p : ((0,0,0) : Cube 2)∈U := by simp [U]
  have t := Finset.sum_erase_add _ (powers a q r 2) p
  change ∑ b∈U.erase (0,0,0), powers a q r 2 b = _
  rw [eq_sub_iff_add_eq.mpr t]
  unfold U
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [powers,output,G]
  ring

lemma support {i : Cube 2} (h : i∈terms) :
    i.1.val≤1 ∧ 0< i.1.val+i.2.1.val+i.2.2.val := by
  obtain ⟨e,p⟩ := Finset.mem_erase.mp h
  refine ⟨(Finset.mem_filter.mp p).2,?_⟩
  by_contra t
  exact e (Prod.ext (Fin.ext (by simp only [Fin.val_zero];omega))
    (Prod.ext (Fin.ext (by simp only [Fin.val_zero];omega))
      (Fin.ext (by simp only [Fin.val_zero];omega))))

lemma unique {i j : Cube 2} (h : i∈terms) (g : j∈terms)
    (a : left i=left j) (b : right i=right j) : i=j := by
  obtain ⟨m,n⟩ := support h
  obtain ⟨p,q⟩ := support g
  unfold left at a
  unfold right at b
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

#print axioms expansion
#print axioms support
#print axioms unique
end
end SigmaContact

/-! If the derivative preserves the residue ideal, the same constraint follows from the expansion alone. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

lemma relation {I : Type} (u : I → R) {B : Finset I} {i : I}
    (h : i∈B) (e : ∑ j∈B,u j=0) :
    u i∈Submodule.span F (u '' (↑B \ {i})) := by
  have t := Finset.sum_erase_add _ u h
  rw [e,add_comm] at t
  rw [eq_neg_of_add_eq_zero_left t]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨a,b⟩ := Finset.mem_erase.mp hj
  exact Submodule.subset_span ⟨j,⟨b,a⟩,rfl⟩

theorem fixed (f : Flow F D) (e : D a=(-2*(1+s)) • a) (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (g : ∀ z, φ z=0 → φ (D z)=0)
    {i : Cube 2} (j : i∈terms) (nz : φ (powers a q r 2 i)≠0) :
    Resonance D s 6 := by
  by_contra z
  apply nz
  have l : ∑ k∈terms,φ (powers a q r 2 k)=0 := by rw [←map_sum,expansion,m]
  change φ.toLinearMap (powers a q r 2 i)∈(⊥ : Submodule F R)
  refine project_set (B:=⊥) (β:=rate s) (g:=φ.toLinearMap) (S:=↑terms \ {i})
    (u:=powers a q r 2) f g (measured f e p h i) (measured f e p h)
    (relation (φ.toLinearMap ∘ powers a q r 2) j l) ?_
  intro k hk a₀
  obtain ⟨u,v⟩ := aligned (d:=2) z a₀
  exact (hk.2 (unique hk.1 j u.symm v.symm)).elim

#print axioms relation
#print axioms fixed
end
end SigmaContact

/-! A common bound for preserved and moving principal residue ideals. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

lemma fixed_root (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (m : φ (output a q r)=0)
    (g : ∀ z, φ z=0 → φ (D z)=0) (u : φ q≠0 ∨ φ r≠0) :
    Resonance D s 6 := by
  rcases u with u|u
  · exact fixed f e p h m g (i:=(0,1,0)) (by simp [terms]) (by simpa [powers] using u)
  exact fixed f e p h m g (i:=(0,0,1)) (by simp [terms]) (by simpa [powers] using u)

lemma Resonance.mono {m n : ℕ} (g : Resonance D s m) (h : m≤ n) : Resonance D s n := by
  obtain ⟨a,b,p,q,u,v⟩ := g
  exact ⟨a,b,p.trans h,q.trans h,u,v⟩

theorem alternatives [CharZero F] [CharZero R] [IsDomain K]
    (f : Flow F D) (hs : 1+s≠0) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (u : q≠0) (w : r≠0)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (m : φ (output a q r)=0) (z : φ (D (output a q r))=0)
    (g : ∀ x, φ x=0 → t∣x) (v : φ t=0) (b : φ q≠0 ∨ φ r≠0)
    (o : ShortOrder φ t 217 (box F a q r 72)) :
    Resonance D s 216 := by
  by_cases j : φ (D t)=0
  · refine (fixed_root f e p h m ?_ b).mono (by decide)
    intro x hx
    obtain ⟨c,rfl⟩ := g _ hx
    rw [f.prod,map_add,map_mul,map_mul,j,v,zero_mul,zero_mul,add_zero]
  exact resonance f e p h l u w (dependence f hs e p h m z o v j)

#print axioms fixed_root
#print axioms Resonance.mono
#print axioms alternatives
end
end SigmaContact

/-! Transversality in a valuation ring makes a generator of the residue kernel available. -/

namespace SigmaEcho
noncomputable section
open SigmaContact Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}

lemma generator (f : Flow F D) (ch : ∀ x y : K,x∣y ∨ y∣x)
    (uv : ∀ x, φ x≠0 → IsUnit x)
    (h : φ (D t)≠0) (z : φ x=0) : t∣x := by
  rcases ch t x with u|⟨b,k⟩
  · exact u
  have m : φ b≠0 := by
    intro g
    apply h
    rw [k,f.prod,map_add,map_mul,map_mul,z,g,mul_zero,zero_mul,zero_add]
  rw [k]
  simpa only [mul_one] using mul_dvd_mul (dvd_refl x) ((uv b m).dvd : b∣(1:K)) 

lemma divide (g : ∀ x, φ x=0 → t∣x) (n : ℕ) (e : ¬t^n∣x) :
    ∃ k< n,∃ b, φ b≠0 ∧ x=b*t^k := by
  induction n generalizing x with
  | zero => exact (e (by simp)).elim
  | succ n ih =>
    by_cases h : φ x=0
    · obtain ⟨v,rfl⟩ := g _ h
      have a : ¬t^n∣v := by
        intro p
        apply e
        rw [pow_succ']
        exact mul_dvd_mul_left _ p
      obtain ⟨k,p,b,u,d⟩ := ih a
      exact ⟨k+1,by omega,b,u,by rw [d,pow_succ];ring⟩
    exact ⟨0,by omega,x,h,by simp⟩

#print axioms generator
#print axioms divide
end
end SigmaEcho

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
    change (@PowerSeries.derivative L _) (ser w f x)=0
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
  have u : x≠0 := by intro w;rw [w] at t;exact t isAlgebraic_zero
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

/-! Two independent exponents for a moving triple with no fixed signed monomial. -/

/-! Projection onto the zero eigenspace inside a finite span. -/

namespace SigmaCherry
noncomputable section
open Module Function
open scoped Classical
variable {F I V : Type} [Field F] [AddCommGroup V] [Module F V]

lemma spectral [Finite I] (T : V →ₗ[F] V) (B : Submodule F V) {u : I → V} {x : V} {S : Set I}
    (h : x ∈ Submodule.span F (u '' S)) (e : T x=0)
    (a : ∀ i∈S, ∃ r : F, T (u i)=r • u i ∧ (r=0 → u i∈B)) : x ∈ B := by
  let v : S → V := fun i => u i.val
  have g : x∈Submodule.span F (Set.range v) := by
    refine Submodule.span_mono ?_ h
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨J,m,j,w,b⟩ := exists_linearIndependent' F v
  have : Finite J := Finite.of_injective m j
  let := Fintype.ofFinite J
  rw [←w] at g
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp g
  choose r p k using fun i => a (m i).val (m i).property
  have q : ∑ i,(c i*r i) • (v ∘ m) i=0 := by
    rw [←hc,map_sum] at e
    simpa only [comp_apply,v,map_smul,p,smul_smul] using e
  rw [←hc]
  apply Submodule.sum_mem
  intro i _
  rcases mul_eq_zero.mp (Fintype.linearIndependent_iff.mp b _ q i) with g|g
  · rw [g,zero_smul]
    exact B.zero_mem
  exact B.smul_mem _ (k i g)

#print axioms spectral
end
end SigmaCherry

/-! Parallel integer vectors are detected by one logarithmic direction. -/

namespace SigmaCherry
noncomputable section
open Module Function
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K]
variable {m n j k : ℤ} {x y : K}

lemma parallel (h : m≠0 ∨ n≠0) (e : m*k=n*j)
    (r : (m:K)*x+n*y=(m:K)^2+(n:K)^2) :
    (j:K)*x+k*y=(m:K)*j+n*k := by
  have v : (m:K)*k=n*j := by exact_mod_cast e
  rcases h with t|t
  · apply mul_left_cancel₀ (show (m:K)≠0 by exact_mod_cast t)
    linear_combination (j:K)*r+(y-(n:K))*v
  · apply mul_left_cancel₀ (show (n:K)≠0 by exact_mod_cast t)
    linear_combination (k:K)*r-(x-(m:K))*v

lemma detect (h : m≠0 ∨ n≠0) (e : m*k=n*j)
    (r : m*j+n*k=0) : j=0 ∧ k=0 := by
  have v : m^2+n^2≠0 := by
    rcases h with h|h
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg n)).ne'
    exact (add_pos_of_nonneg_of_pos (sq_nonneg m) (sq_pos_of_ne_zero h)).ne'
  constructor
  · apply mul_left_cancel₀ v
    linear_combination m*r-n*e
  apply mul_left_cancel₀ v
  linear_combination n*r+m*e

#print axioms parallel
#print axioms detect
end
end SigmaCherry

/-! An auxiliary derivation fixing the input measures each monomial by its two reduced weights. -/

namespace SigmaCherry
noncomputable section
open Module Function
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K]
variable {m n j k : ℤ} {x y : K}
variable [Algebra F K] {q r a : K}
variable {P : Derivation ℚ K K}
open SigmaContact
variable {d : ℕ} {b c : Cube d}

def speed (P : Derivation ℚ K K) (x : K) := P x/x

lemma mul (P : Derivation ℚ K K) (h : x≠0) (k : y≠0) :
    speed P (x*y)=speed P x+speed P y := by
  simp only [speed,Derivation.leibniz,smul_eq_mul]
  field_simp
  ring

lemma power (P : Derivation ℚ K K) (h : x≠0) (m : ℤ) :
    speed P (x^m)=m*speed P x := by
  rw [speed,P.leibniz_zpow,zpow_sub₀ h,zpow_one,smul_eq_mul,zsmul_eq_mul,speed]
  field_simp

lemma nat (P : Derivation ℚ K K) (h : x≠0) (m : ℕ) :
    speed P (x^m)=m*speed P x := by simpa using power P h m

lemma read (h : a≠0) (v : q≠0) (u : r≠0) (e : P (source a q r)=0) (b : Cube d) :
    speed P (powers a q r d b)=(left b:K)*speed P q+(right b:K)*speed P r := by
  have z : speed P (source a q r)=0 := by rw [speed,e,zero_div]
  rw [source,mul _ h (pow_ne_zero _ (mul_ne_zero v u)),nat _ (mul_ne_zero v u),mul _ v u] at z
  rw [powers,mul _ (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ v)) (pow_ne_zero _ u),
    mul _ (pow_ne_zero _ h) (pow_ne_zero _ v),nat _ h,nat _ v,nat _ u,left,right]
  push_cast at z ⊢
  linear_combination (b.1.val:K)*z

#print axioms speed
#print axioms mul
#print axioms power
#print axioms nat
#print axioms read
end
end SigmaCherry

/-! Shift the auxiliary derivation to kill one chosen term. -/

namespace SigmaCherry
noncomputable section
open Module Function
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K]
variable {m n j k : ℤ} {x y : K}
variable [Algebra F K] {q r a : K}
variable {P : Derivation ℚ K K}
open SigmaContact
variable {d : ℕ} {b c : Cube d}
variable {D : K →+ K} {s : F}

def centre (z : K) (e : ∀ t : F,P (algebraMap F K t)=0) : K →ₗ[F] K where
  toFun w := speed P z*w-P w
  map_add' x y := by rw [map_add,mul_add];ring
  map_smul' t w := by
    rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,P.leibniz,e,smul_eq_mul,smul_eq_mul]
    ring

lemma centre_self (e : ∀ t : F,P (algebraMap F K t)=0) (v : x≠0) :
    centre x e x=0 := by
  change P x/x*x-P x=0
  rw [div_mul_cancel₀ _ v,sub_self]

lemma centre_scale (e : ∀ t : F,P (algebraMap F K t)=0) (v : y≠0) (i : ℤ)
    (t : speed P x-speed P y=(i:K)) :
    centre x e y=(i:F) • y := by
  change speed P x*y-P y=_
  rw [Algebra.smul_def,map_intCast,←t,sub_mul,show speed P y=P y/y from rfl,div_mul_cancel₀ _ v]

omit [CharZero K] in
lemma nz (h : a≠0) (v : q≠0) (u : r≠0) (b : Cube d) :
    powers a q r d b≠0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ v)) (pow_ne_zero _ u)

#print axioms centre
#print axioms centre_self
#print axioms centre_scale
#print axioms nz
end
end SigmaCherry

/-! Every difference parallel to the selected vector gives a scalar eigenvalue. -/

namespace SigmaCherry
noncomputable section
open Module Function
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K]
variable {m n j k : ℤ} {x y : K}
variable [Algebra F K] {q r a : K}
variable {P : Derivation ℚ K K}
open SigmaContact
variable {d : ℕ} {b c : Cube d}
variable {D : K →+ K} {s : F}

def onLine (m n : ℤ) (b c : Cube d) :=
  m*(right b-right c)=n*(left b-left c)

lemma at_line (h : a≠0) (v : q≠0) (u : r≠0)
    (e : ∀ t : F,P (algebraMap F K t)=0) (i : P (source a q r)=0)
    (w : m≠0 ∨ n≠0)
    (g : (m:K)*speed P q+n*speed P r=(m:K)^2+(n:K)^2)
    (j : onLine m n b c) (k : b≠c) :
    ∃ t : F, centre (powers a q r d b) e (powers a q r d c)=t • powers a q r d c ∧
      (t=0 → powers a q r d c∈slab F a q r b) := by
  unfold onLine at j
  let z := m*(left b-left c)+n*(right b-right c)
  refine ⟨(z:F),centre_scale e (nz h v u c) z ?_,?_⟩
  · rw [read h v u i,read h v u i]
    have t := parallel w j g
    simp only [z,Int.cast_add,Int.cast_mul,Int.cast_sub] at t ⊢
    linear_combination t
  intro s
  have v₀ : (z:K)=0 := by simpa only [map_intCast,map_zero] using congrArg (algebraMap F K) s
  have r₀ := detect w j (show z=0 by exact_mod_cast v₀)
  exact allow (sub_eq_zero.mp r₀.1) (sub_eq_zero.mp r₀.2) k

#print axioms onLine
#print axioms at_line
end
end SigmaCherry

/-! A relation along a single projected line cannot exist if its monomial is movable. -/

namespace SigmaCherry
noncomputable section
open Module Function
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K]
variable {m n j k : ℤ} {x y : K}
variable [Algebra F K] {q r a : K}
variable {P : Derivation ℚ K K}
open SigmaContact
variable {d : ℕ} {b c : Cube d}
variable {D : K →+ K} {s : F}

theorem no_span (h : a≠0) (v : q≠0) (u : r≠0)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (e : ∀ t : F,P (algebraMap F K t)=0) (i : P (source a q r)=0)
    (w : m≠0 ∨ n≠0)
    (g : (m:K)*speed P q+n*speed P r=(m:K)^2+(n:K)^2)
    (b : Cube d) :
    powers a q r d b∉Submodule.span F (powers a q r d '' {c | b≠c ∧ onLine m n b c}) := by
  intro t
  apply deny l v u b
  exact spectral (centre (powers a q r d b) e) _ t (centre_self e (nz h v u b))
    (fun _ p => at_line h v u e i w g p.2 p.1)

#print axioms no_span
end
end SigmaCherry

/-! A bounded relation forces a logarithmic derivative away from each movable direction. -/

namespace SigmaCherry
noncomputable section
open Module Function
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K]
variable {m n j k : ℤ} {x y : K}
variable [Algebra F K] {q r a : K}
variable {P : Derivation ℚ K K}
open SigmaContact
variable {d : ℕ} {b c : Cube d}
variable {D : K →+ K} {s : F}

def Outside (D : K →+ K) (s : F) (B : ℕ) (m n : ℤ) :=
  ∃ j k : ℤ,j.natAbs≤ B ∧ k.natAbs≤ B ∧ m*k≠n*j ∧ Ratio D ((j:F)+(k:F)*s)

omit [CharZero K] in
lemma collinear (h : ¬Outside D s (3*d) m n) (p : Ratio D (rate s b-rate s c)) :
    onLine m n b c := by
  by_contra t
  apply h
  refine ⟨left b-left c,right b-right c,?_,?_,t,?_⟩
  · unfold left
    omega
  · unfold right
    omega
  convert! p using 1
  unfold rate
  push_cast
  ring

theorem outside (f : Flow F D) (da : D a=(-2*(1+s)) • a)
    (dq : D q=q) (dr : D r=s • r) (h : a≠0) (v : q≠0) (u : r≠0)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (bad : ¬LinearIndependent F (powers a q r d))
    (e : ∀ t : F,P (algebraMap F K t)=0) (i : P (source a q r)=0)
    (w : m≠0 ∨ n≠0)
    (g : (m:K)*speed P q+n*speed P r=(m:K)^2+(n:K)^2) :
    Outside D s (3*d) m n := by
  by_contra z
  apply bad
  apply linearIndependent_iff_notMem_span.mpr
  intro b t
  apply no_span h v u l e i w g b
  refine project_set (β:=rate s) (g:=LinearMap.id (R:=F) (M:=K))
    (S:=Set.univ \ {b}) (u:=powers a q r d)
    f ?_ (measured f da dq dr b) (measured f da dq dr) t ?_
  · exact fun x u => by change x=0 at u;change D x=0;rw [u,map_zero]
  intro c hc k
  exact Submodule.subset_span ⟨c,⟨Ne.symm hc.2,collinear z k⟩,rfl⟩

#print axioms Outside
#print axioms collinear
#print axioms outside
end
end SigmaCherry

/-! Logarithmic derivatives of nonzero coefficients form an additive subgroup. -/

namespace SigmaCherry
noncomputable section
open Module Function SigmaContact
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {m n j k : ℤ} {x y s : F}
variable {D : K →+ K}

def ratios (f : Flow F D) : AddSubgroup F where
  carrier := {x | Ratio D x}
  zero_mem' := ⟨1,one_ne_zero,by rw [map_one,f.unit,zero_mul,map_zero]⟩
  add_mem' := by
    rintro x y ⟨a,v,g⟩ ⟨b,w,h⟩
    refine ⟨a*b,mul_ne_zero v w,?_⟩
    rw [map_mul,f.prod,g,h,map_mul,map_mul,map_mul,map_mul,map_add]
    ring
  neg_mem' := by
    rintro x ⟨a,v,g⟩
    refine ⟨a⁻¹,inv_ne_zero v,?_⟩
    have t := f.prod (algebraMap F K a) (algebraMap F K a⁻¹)
    rw [←map_mul,mul_inv_cancel₀ v,map_one,f.unit,g,map_mul] at t
    apply mul_left_cancel₀ (show algebraMap F K a≠0 from (map_ne_zero _).mpr v)
    rw [map_mul,map_neg]
    linear_combination -t

lemma combine (f : Flow F D) (a : Ratio D x) (b : Ratio D y) (i j : ℤ) :
    Ratio D ((i:F)*x-(j:F)*y) := by
  change _∈ratios f
  simpa only [zsmul_eq_mul] using
    (show (i • x-j • y)∈ratios f from
      (ratios f).sub_mem ((ratios f).zsmul_mem a i) ((ratios f).zsmul_mem b j))

#print axioms ratios
#print axioms combine
end
end SigmaCherry

/-! Two nonparallel relations give the same nonzero exponent on both rates. -/

namespace SigmaCherry
noncomputable section
open Module Function SigmaContact
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {m n j k : ℤ} {x y s : F}
variable {D : K →+ K}

def Sync (D : K →+ K) (s : F) (B : ℕ) :=
  ∃ t : ℤ,t≠0 ∧ t.natAbs≤ B ∧ Ratio D (t:F) ∧ Ratio D ((t:F)*s)

lemma determinant (f : Flow F D)
    (g : Ratio D ((m:F)+n*s)) (h : Ratio D ((j:F)+k*s)) :
    Ratio D ((m*k-n*j:ℤ):F) ∧ Ratio D (((m*k-n*j:ℤ):F)*s) := by
  constructor
  · convert! combine f g h k n using 1
    push_cast
    ring
  convert! combine f h g m j using 1
  push_cast
  ring

theorem sync (f : Flow F D) {B : ℕ} (h : Resonance D s B)
    (w : ∀ m n : ℤ,m≠0 ∨ n≠0 → Outside D s B m n) : Sync D s (B*B+B*B) := by
  obtain ⟨m,n,a,b,z,g⟩ := h
  obtain ⟨j,k,c,d,r,e⟩ := w m n z
  refine ⟨m*k-n*j,sub_ne_zero.mpr r,?_,determinant f g e⟩
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact add_le_add (Nat.mul_le_mul a d) (Nat.mul_le_mul b c)

#print axioms Sync
#print axioms determinant
#print axioms sync
end
end SigmaCherry

/-! A dependence with movable signed monomials synchronizes the two logarithmic rates. -/

namespace SigmaCherry
noncomputable section
open Module Function
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K]
variable {m n j k : ℤ} {x y : K}
variable [Algebra F K] {q r a : K}
variable {P : Derivation ℚ K K}
open SigmaContact
variable {d : ℕ} {b c : Cube d}
variable {D : K →+ K} {s : F}

def Movable (F : Type) [Field F] [Algebra F K] (a q r : K) :=
  ∀ m n : ℤ,m≠0 ∨ n≠0 → ∃ P : Derivation ℚ K K,(∀ t : F,P (algebraMap F K t)=0) ∧
    P (source a q r)=0 ∧ P (q^m*r^n)=((m:K)^2+(n:K)^2)*(q^m*r^n)

lemma measure (v : q≠0) (u : r≠0)
    (g : P (q^m*r^n)=((m:K)^2+(n:K)^2)*(q^m*r^n)) :
    (m:K)*speed P q+n*speed P r=(m:K)^2+(n:K)^2 := by
  have t := mul_ne_zero (zpow_ne_zero m v) (zpow_ne_zero n u)
  rw [←power _ v,←power _ u,←mul P (zpow_ne_zero m v) (zpow_ne_zero n u),
    speed,g,mul_div_cancel_right₀ _ t]

theorem twice (f : Flow F D) (da : D a=(-2*(1+s)) • a) (dq : D q=q) (dr : D r=s • r)
    (h : a≠0) (v : q≠0) (u : r≠0) (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (bad : ¬LinearIndependent F (powers a q r d)) (t : Movable F a q r) :
    Sync D s (3*d*(3*d)+3*d*(3*d)) := by
  refine sync f (resonance f da dq dr l v u bad) ?_
  intro m n w
  obtain ⟨P,e,i,g⟩ := t m n w
  exact outside f da dq dr h v u l bad e i w (measure v u g)

#print axioms Movable
#print axioms measure
#print axioms twice
end
end SigmaCherry
