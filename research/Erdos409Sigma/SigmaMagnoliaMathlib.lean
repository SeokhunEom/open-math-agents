import Mathlib

/-! Standalone Mathlib proof of the rank-two gradient obstruction SigmaMagnolia.obstruction. -/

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


/-! A derivation preserves the elements algebraic over a field on which its values are controlled. -/

namespace SigmaSharp
noncomputable section
open IntermediateField Polynomial
open scoped Classical
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
variable {B K : IntermediateField F L} {x : L} {D : Derivation F L L}

lemma adjoin_values {S : Set L} (s : adjoin F S ≤ K)
    (p : ∀ y∈S,D y∈K) (h : x∈adjoin F S) : D x∈K := by
  induction h using IntermediateField.adjoin_induction with
  | mem y hy => exact p y hy
  | algebraMap y => rw [D.map_algebraMap];exact zero_mem _
  | add _ _ _ _ a b => rw [map_add];exact add_mem a b
  | inv y h f =>
    rw [D.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem (s h)) _)) f
  | mul y z h k a b =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem (s h) b) (mul_mem (s k) a)

lemma evaluate_mem (s : B≤K) (h : x∈K) (p : Polynomial B) : aeval x p∈K := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add];exact add_mem a b
  | monomial n a => rw [aeval_monomial];exact mul_mem (s a.property) (pow_mem h n)

lemma remainder_mem (d : ∀ y∈B,D y∈K) (h : x∈K) (p : Polynomial B) :
    D (aeval x p)-aeval x (derivative p)*D x∈K := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact add_mem a b
  | monomial n a =>
    simp only [aeval_monomial,derivative_monomial,Derivation.leibniz,
      Derivation.leibniz_pow,smul_eq_mul,map_mul,map_natCast]
    convert mul_mem (pow_mem h n) (d _ a.property) using 1
    change _=x^n*D (algebraMap B L a)
    ring

lemma preserve [CharZero L] (s : B≤K) (d : ∀ y∈B,D y∈K)
    (h : x∈K) (a : IsAlgebraic B x) : D x∈K := by
  let p := minpoly B x
  have e : aeval x p=0 := minpoly.aeval B x
  have t := remainder_mem d h p
  rw [e,map_zero,zero_sub,neg_mem_iff] at t
  have n := (minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero e
  have b := div_mem t (evaluate_mem s h (derivative p))
  rwa [mul_div_cancel_left₀ _ n] at b

#print axioms adjoin_values
#print axioms preserve
end
end SigmaSharp

/-! A valuation obstruction for the six logarithmic ratios at a double contact. -/

/-! The logarithmic numerator of the quadratic at a small value. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}

lemma root (h : ν (G x) < 1) : ν x = 1 := by
  rcases lt_trichotomy (ν x) 1 with i|i|i
  · exact (h.ne (tiny ν i)).elim
  · exact i
  · rw [big ν i] at h
    exact (h.not_ge (one_le_pow₀ i.le)).elim

lemma adjacent (h : ν (x+1) < 1) : ν x = 1 := by
  rcases lt_trichotomy (ν x) 1 with i|i|i
  · exact (h.ne (small ν i)).elim
  · exact i
  · rw [large ν i] at h
    exact (h.not_ge i.le).elim

lemma unit (s : ν 2 = 1) (t : ν 3 = 1) (h : ν (G x) < 1) :
    ν (2*x+1) = 1 := by
  have i : ν ((2*x+1)^2-(-3)) < ν (-3) := by
    rw [show (2*x+1)^2-(-3)=2^2*G x by unfold G;ring, map_mul, map_pow, s,
      one_pow, one_mul, Valuation.map_neg, t]
    exact h
  have e := ν.map_eq_of_sub_lt i
  rw [map_pow, Valuation.map_neg, t] at e
  exact (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp (by simpa using e)

#print axioms root
#print axioms adjacent
#print axioms unit
end
end SigmaHemlock

/-! Comparison of a coordinate and its factor using the logarithmic derivative. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}

def first (x : K) := x / (x+1)
def second (x : K) := x * (2*x+1) / G x

lemma dominate {u v w : Γ} (p : 0 < v) (i : 1 < u → u = v)
    (h : v < 1 → u = 1 ∧ w = 1/v) : u ≤ v * max 1 w := by
  by_cases f : 1 < u
  · exact (i f).le.trans (le_mul_of_one_le_right zero_le (le_max_left _ _))
  by_cases g : v < 1
  · obtain ⟨m,n⟩ := h g
    rw [m,n]
    exact (le_of_eq (mul_one_div_cancel p.ne').symm).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)
  exact (le_of_not_gt f).trans (one_le_mul_of_one_le_of_one_le
    (le_of_not_gt g) (le_max_left _ _))

lemma linear (h : x+1 ≠ 0) : ν x ≤ ν (x+1) * max 1 (ν (first x)) := by
  apply dominate ((lt_of_le_of_ne zero_le (Ne.symm ((_root_.map_ne_zero _).mpr h))))
    (fun i => (large ν i).symm)
  intro i
  exact ⟨adjacent ν i,by rw [first,map_div₀,adjacent ν i]⟩

lemma quadratic (s : ν 2 = 1) (t : ν 3 = 1) (h : G x ≠ 0) :
    ν x^2 ≤ ν (G x) * max 1 (ν (second x)) := by
  apply dominate (lt_of_le_of_ne zero_le (Ne.symm ((_root_.map_ne_zero _).mpr h)))
  · intro i
    exact (big ν (lt_of_not_ge fun e => i.not_ge (pow_le_one₀ zero_le e))).symm
  intro i
  simp only [second,map_div₀,map_mul,root ν i,unit ν s t i,one_pow,one_mul,and_self]

#print axioms first
#print axioms second
#print axioms dominate
#print axioms linear
#print axioms quadratic
end
end SigmaHemlock

/-! One of the three logarithmic derivatives has value one at infinity. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}

lemma high (s : ν 2 = 1) (p : 1 < ν x) : ν (second x) = 1 := by
  have b : 1 < ν (2*x) := by rw [map_mul,s,one_mul]; exact p
  rw [second,map_div₀,map_mul,large ν b,map_mul,s,one_mul,big ν p,pow_two,
    div_self (mul_pos (zero_lt_one.trans p) (zero_lt_one.trans p)).ne']

lemma maximum (s : ν 2 = 1) (p : 1 < ν (a*(q*r)^2)) :
    ν (first a) = 1 ∨ ν (second q) = 1 ∨ ν (second r) = 1 := by
  by_cases i : 1 < ν a
  · left
    rw [first,map_div₀,large ν i,div_self (zero_lt_one.trans i).ne']
  by_cases j : 1 < ν q
  · exact Or.inr (Or.inl (high ν s j))
  refine Or.inr (Or.inr (high ν s (lt_of_not_ge ?_)))
  intro k
  rw [map_mul,map_pow,map_mul] at p
  exact p.not_ge ((mul_le_of_le_one_right zero_le
    (pow_le_one₀ zero_le ((mul_le_of_le_one_right zero_le k).trans (le_of_not_gt j)))).trans
    (le_of_not_gt i))

lemma product (s : ν 2 = 1) (t : ν 3 = 1) (m : (a+1)*G q*G r = 1) :
    ν (a*(q*r)^2) ≤ max 1 (ν (first a)) * max 1 (ν (second q)) * max 1 (ν (second r)) := by
  obtain ⟨h,k⟩ := mul_ne_zero_iff.mp (ne_zero_of_eq_one m : (a+1)*G q*G r ≠ 0)
  obtain ⟨i,j⟩ := mul_ne_zero_iff.mp h
  rw [map_mul,map_pow,map_mul,mul_pow,←mul_assoc]
  apply (mul_le_mul (mul_le_mul (linear ν i) (quadratic ν s t j) zero_le zero_le)
    (quadratic ν s t k) zero_le zero_le).trans
  conv_lhs => equals ν ((a+1)*G q*G r) *
      (max 1 (ν (first a)) * max 1 (ν (second q)) * max 1 (ν (second r))) =>
        rw [map_mul,map_mul]; ac_rfl
  rw [m,map_one,one_mul]

#print axioms high
#print axioms maximum
#print axioms product
end
end SigmaHemlock

/-! Six pairwise bounds contradict the height of the product. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}

def Tight (X u v : K) := ν u = 1 → ν v ^ 2 < ν X

lemma below {w b c : Γ} (p : 1 < w) (i : b^2 < w) (j : c^2 < w) :
    max 1 b * max 1 c < w := by
  have k (u : Γ) (h : u^2 < w) : max 1 u ^ 2 < w := by
    rcases le_total 1 u with e|e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e,one_pow]
  rcases le_total (max 1 b) (max 1 c) with e|e
  · exact (mul_le_mul_of_nonneg_right e zero_le).trans_lt (by simpa [sq] using k c j)
  · exact (mul_le_mul_of_nonneg_left e zero_le).trans_lt (by simpa [sq] using k b i)

lemma exclusion (s : ν 2 = 1) (t : ν 3 = 1) (m : (a+1)*G q*G r = 1)
    (x : X = a*(q*r)^2) (p : 1 < ν X)
    (aq : Tight ν X (first a) (second q)) (ar : Tight ν X (first a) (second r))
    (qa : Tight ν X (second q) (first a)) (qr : Tight ν X (second q) (second r))
    (ra : Tight ν X (second r) (first a)) (rq : Tight ν X (second r) (second q)) : False := by
  subst X
  have d := product ν s t m
  rcases maximum ν s p with u|u|u
  · rw [u,max_self,one_mul] at d
    exact (below p (aq u) (ar u)).not_ge d
  · rw [u,max_self,mul_one] at d
    exact (below p (qa u) (qr u)).not_ge d
  · rw [u,max_self,mul_one] at d
    exact (below p (ra u) (rq u)).not_ge d

#print axioms Tight
#print axioms below
#print axioms exclusion
end
end SigmaHemlock

/-! Strict inequalities from a subfield survive in some valuation of the ambient field. -/

namespace SigmaHemlock
noncomputable section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}
variable {R : Type} [Field R]

lemma prolong (φ : K →+* R) :
    ∃ B : ValuationSubring R, (∀ z, ν z = 1 → B.valuation (φ z) = 1) ∧ ∀ x y : K, ν x < ν y → B.valuation (φ x) < B.valuation (φ y) := by
  let f : ν.valuationSubring →+* R := φ.comp ν.valuationSubring.toSubring.subtype
  obtain ⟨B,h,k⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict B.toSubring h
  have m (x : K) (i : ν x < 1) : B.valuation (φ x) < 1 := by
    let w : ν.valuationSubring := ⟨x,(ν.mem_valuationSubring_iff _).mpr i.le⟩
    have j : w ∈ IsLocalRing.maximalIdeal _ := (ν.mem_maximalIdeal_iff _).mpr i
    exact B.mem_nonunits_iff.mp (ValuationSubring.coe_mem_nonunits_iff.mpr
      (show g w ∈ IsLocalRing.maximalIdeal B from fun u => j (IsUnit.of_map g w u)))
  have d (z : K) (a : ν z ≤ 1) : B.valuation (φ z) ≤ 1 :=
    (B.valuation_le_one_iff _).mpr (h ⟨z,(ν.mem_valuationSubring_iff _).mpr a⟩)
  refine ⟨B,fun z e => ?_,fun x y i => ?_⟩
  · apply le_antisymm (d _ e.le)
    have l := d z⁻¹ (by rw [map_inv₀,e,inv_one])
    rw [map_inv₀,map_inv₀] at l
    have nz : z ≠ 0 := fun a => by simp [a] at e
    exact (inv_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm
      ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr nz))))).mp l
  have hy : 0 < ν y := zero_le.trans_lt i
  have ny : y ≠ 0 := fun e => by simp [e] at hy
  have n := m (x/y) (by rw [map_div₀];exact (div_lt_one₀ hy).mpr i)
  rw [map_div₀,map_div₀] at n
  exact (div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm
    ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr ny))))).mp n

#print axioms prolong
end
end SigmaHemlock

/-! Transfer bounds on the coefficients of proportional gradients through a residue embedding. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}
variable {R : Type} [Field R]

def Ratio (φ : K →+* R) (X : K) (u v : R) :=
  u ≠ 0 → ∃ c : K, ν c ^ 2 < ν X ∧ v + φ c * u = 0

theorem contradiction (φ : K →+* R) {a q r : R} (s : ν 2 = 1) (t : ν 3 = 1)
    (m : (a+1)*G q*G r = 1) (x : φ X = a*(q*r)^2) (p : 1 < ν X)
    (aq : Ratio ν φ X (first a) (second q)) (ar : Ratio ν φ X (first a) (second r))
    (qa : Ratio ν φ X (second q) (first a)) (qr : Ratio ν φ X (second q) (second r))
    (ra : Ratio ν φ X (second r) (first a)) (rq : Ratio ν φ X (second r) (second q)) : False := by
  obtain ⟨B,e,l⟩ := prolong ν φ
  let w := B.valuation
  have d {u v : R} (h : Ratio ν φ X u v) : Tight w (φ X) u v := by
    intro a
    obtain ⟨c,i,b⟩ := h (fun y => by simp [y] at a)
    have j := l (c^2) X (by rwa [map_pow])
    rw [map_pow,map_pow] at j
    rw [eq_neg_of_add_eq_zero_left b,Valuation.map_neg,map_mul,a,mul_one]
    exact j
  exact exclusion w (by simpa only [map_ofNat] using e _ s) (by simpa only [map_ofNat] using e _ t) m x
    (by simpa using l 1 X (by rwa [map_one])) (d aq) (d ar) (d qa) (d qr) (d ra) (d rq)

#print axioms Ratio
#print axioms contradiction
end
end SigmaHemlock

/-! Transfer of double contact in a differential ring of transcendence degree two. -/

/-! A transient parameter is transcendental over a coordinate with transcendental residue. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}

omit [IsDomain K] in
lemma faithful (h : Transcendental F (φ z)) (a : x ∈ Algebra.adjoin F {z}) (b : x ≠ 0) :
    φ x ≠ 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at a
  obtain ⟨p,rfl⟩ := a
  intro m
  have e : p = 0 := transcendental_iff_injective.mp h (by
    rw [aeval_algHom_apply, map_zero]
    exact m)
  exact b (by rw [e,map_zero])

lemma coordinate (h : Transcendental F (φ z)) (b : φ t = 0) (n : t ≠ 0) :
    Transcendental (Algebra.adjoin F {z}) t := by
  intro e
  obtain ⟨a,u,w,d⟩ := e.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
  apply faithful h a.property (fun j => u (Subtype.ext j))
  change a.val=t*w at d
  rw [d,map_mul,b,zero_mul]

#print axioms faithful
#print axioms coordinate
end
end SigmaSycamore

/-! The first nonzero coefficient determines the order in the parameter. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}

omit [IsDomain K] in
lemma lowest (h : Transcendental F (φ z)) (b : φ t = 0)
    (g : x ∈ Algebra.adjoin F ({z} ∪ {t} : Set K)) (n : x ≠ 0) :
    ∃ k : ℕ, ∃ w : K, φ w ≠ 0 ∧ x=w*t^k := by
  let A := Algebra.adjoin F {z}
  rw [Algebra.adjoin_union_eq_adjoin_adjoin] at g
  change x ∈ Algebra.adjoin A {t} at g
  rw [Algebra.adjoin_singleton_eq_range_aeval] at g
  obtain ⟨p,rfl⟩ := g
  have a : p ≠ 0 := fun e => n (by rw [e,map_zero])
  obtain ⟨q,m,j⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p a 0
  simp only [C_0,sub_zero,X_pow_mul,X_dvd_iff] at m j
  refine ⟨rootMultiplicity 0 p,aeval t q,?_,
    (congrArg (aeval t) m).trans (by rw [map_mul,aeval_X_pow])⟩
  obtain ⟨u,d⟩ := X_dvd_sub_C (p:=q)
  have c := congrArg (aeval t) d
  rw [map_sub,aeval_C,map_mul,aeval_X] at c
  rw [eq_add_of_sub_eq c,map_add,map_mul,b,zero_mul,zero_add]
  exact faithful h (q.coeff 0).property (fun e => j (Subtype.ext e))

#print axioms lowest
end
end SigmaSycamore

/-! A nonzero stationary zero is transcendental over the two coordinates. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable [Algebra ℚ K]

omit [IsDomain K] in
lemma vanish (f : Flow ℚ Z) (d : Z y = 0) (u : φ y = 0) (a : y ∣ x) (n : ℕ) :
    φ (Z^[n] x)=0 := by
  induction n generalizing x with
  | zero =>
    obtain ⟨w,rfl⟩ := a
    rw [Function.iterate_zero_apply,map_mul,u,zero_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    obtain ⟨w,rfl⟩ := a
    rw [f.prod,d,zero_mul,zero_add]
    exact dvd_mul_right .. 

lemma stationary [CharZero R] (h : Transcendental F (φ z)) (b : φ t = 0)
    (f : Flow ℚ Z) (c : φ (Z t) ≠ 0) (d : Z y = 0) (u : φ y = 0) (m : y ≠ 0) :
    Transcendental (Algebra.adjoin F ({z} ∪ {t} : Set K)) y := by
  intro g
  obtain ⟨a,i,p⟩ := g.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero m)
  obtain ⟨n,w,j,e⟩ := lowest h b a.property (fun r => i (Subtype.ext r))
  have k := vanish f d u (x:=a.val) p n
  rw [e] at k
  exact f.detect (φ:=φ.toRingHom.toRatAlgHom) (t:=t) (x:=w) b c j n k

#print axioms vanish
#print axioms stationary
end
end SigmaSycamore

/-! Motion of one parameter along a stationary divisor forces three independent elements. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable [Algebra ℚ K] [CharZero R]

def triple (y t z : K) (i : Option (Option Unit)) : K :=
  i.elim y (fun j => j.elim t (fun _ => z))

lemma freedom (h : Transcendental F (φ z)) (b : φ t = 0)
    (f : Flow ℚ Z) (c : φ (Z t) ≠ 0) (d : Z y = 0) (u : φ y = 0) (m : y ≠ 0) :
    AlgebraicIndependent F (triple y t z) := by
  have p : Transcendental F z := fun ⟨g,n,e⟩ =>
    h ⟨g,n,by rw [aeval_algHom_apply,e,map_zero]⟩
  have r : t ≠ 0 := fun e => by simp [e] at c
  unfold triple
  apply AlgebraicIndependent.option_iff.mpr
  constructor
  · apply AlgebraicIndependent.option_iff.mpr
    rw [Set.range_const]
    exact ⟨algebraicIndependent_unique_type_iff.mpr p,coordinate h b r⟩
  · have e : Set.range (fun j : Option Unit => j.elim t (fun _ => z)) =
        ({z} ∪ {t} : Set K) := by
      ext v
      constructor
      · rintro ⟨_|_,rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl|rfl)
        · exact ⟨some (),rfl⟩
        · exact ⟨none,rfl⟩
    rw [e]
    exact stationary h b f c d u m

#print axioms triple
#print axioms freedom
end
end SigmaSycamore

/-! An auxiliary derivation preserving the ring must share the double contact. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable [Algebra ℚ K] [CharZero R]

omit [IsDomain K] in
lemma cross (f : Flow F D) (g : Flow F T) (y : K) :
    Flow ℚ (T y • D - D y • T) := by
  let Z := T y • D - D y • T
  have p (x : K) : Z x = T y * D x - D y * T x := rfl
  constructor
  · intro c
    refine ⟨0,?_⟩
    change Z _ = _
    rw [show algebraMap ℚ K c = c • (1:K) by rw [Algebra.smul_def,mul_one],map_rat_smul,p,f.unit,g.unit,mul_zero,mul_zero,
      sub_zero,smul_zero,map_zero]
  · intro a b
    change Z _ = Z _ * _ + _ * Z _
    rw [p,p,p,f.prod,g.prod]
    ring

theorem transfer (f : Flow F D) (g : Flow F T)
    (h : Transcendental F (φ z)) (b : φ t = 0) (c : φ (D t) ≠ 0)
    (d : φ (D y) = 0) (u : φ y = 0) (m : y ≠ 0)
    (l : ∀ v : Option (Option Unit) → K, ¬AlgebraicIndependent F v) :
    φ (T y) = 0 := by
  by_contra e
  let Z := T y • D - D y • T
  have p (x : K) : Z x = T y * D x - D y * T x := rfl
  apply l (triple y t z)
  apply freedom h b (cross f g y) _ _ u m
  · change φ (Z t) ≠ 0
    rw [p,map_sub,map_mul,map_mul,d,zero_mul,sub_zero]
    exact mul_ne_zero e c
  · change Z y = 0
    rw [p,mul_comm,sub_self]

#print axioms cross
#print axioms transfer
end
end SigmaSycamore

/-! Detect dependence by the algebraic rank of a finite list, including repeated entries. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat
open AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}

lemma rank_iff : AlgebraicIndependent F v ↔
    (matroid F L).eRk (Set.range v) = (Fintype.card I : ℕ∞) := by
  rw [← ENat.card_eq_coe_fintype_card]
  constructor
  · intro h
    have k : (matroid F L).Indep (Set.range v) := matroid_indep_iff.mpr h.to_subtype_range
    rw [k.eRk_eq_encard,← Set.image_univ,h.injective.encard_image,Set.encard_univ]
  intro h
  have j : (Set.range v).encard ≤ ENat.card I := by
    simpa only [Set.image_univ,Set.encard_univ] using Set.encard_image_le v Set.univ
  have i : (Set.range v).encard = ENat.card I :=
    j.antisymm (h.ge.trans ((matroid F L).eRk_le_encard _))
  have k : (matroid F L).Indep (Set.range v) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range v)).mpr (h.trans i.symm)
  have m : Function.Injective v := by
    apply Set.injOn_univ.mp
    apply Set.finite_univ.injOn_of_encard_image_eq
    rwa [Set.image_univ,Set.encard_univ]
  exact (algebraicIndependent_subtype_range m).mp (matroid_indep_iff.mp k)

lemma enclosed (F : Type) [Field F] [Algebra F L] :
    (matroid F L).closure S = {x | IsAlgebraic (IntermediateField.adjoin F S) x} := by
  rw [matroid_closure_eq]
  ext x
  exact IntermediateField.isAlgebraic_adjoin_iff.symm

#print axioms rank_iff
#print axioms enclosed
end
end SigmaSycamore

/-! Products with distinct exponent vectors on an independent tuple are linearly independent. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat

variable {F L : Type} [Field F] [CommRing L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}

open MvPolynomial in
lemma products (h : AlgebraicIndependent F v) {J : Type} (p : J → I → ℕ)
    (e : Function.Injective p) :
    LinearIndependent F (fun j => ∏ i, v i ^ p j i) := by
  let b := Finsupp.equivFunOnFinite (α:=I) (M:=ℕ)
  have i := (basisMonomials I F).linearIndependent.map' (aeval v).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp h))
  have m := i.comp _ (b.symm.injective.comp e)
  suffices t : (aeval v).toLinearMap ∘ (basisMonomials I F) ∘ b.symm ∘ p =
      (fun j => ∏ i, v i ^ p j i) by
    rw [← t]
    exact m
  funext j
  simp only [Function.comp_apply,coe_basisMonomials,AlgHom.toLinearMap_apply,aeval_monomial,
    map_one,one_mul]
  rw [Finsupp.prod_fintype _ _ (by intro t; rw [pow_zero])]
  exact Finset.prod_congr rfl (fun w _ => congrArg (fun k => v w ^ k)
    (congrFun (b.apply_symm_apply (p j)) w))

#print axioms products
end
end SigmaSycamore

/-! A dependence in any coordinate cube bounds the algebraic rank of the three entries. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat
open AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}
open SigmaContact

lemma cube {d : ℕ} (h : AlgebraicIndependent F ![a,q,r]) :
    LinearIndependent F (powers a q r d) := by
  let f (c : Cube d) := ![c.1.val,c.2.1.val,c.2.2.val]
  have e : Function.Injective f := by
    intro c b i
    exact Prod.ext (Fin.ext (congrFun i 0)) (Prod.ext
      (Fin.ext (congrFun i 1)) (Fin.ext (congrFun i 2)))
  simpa [Fin.prod_univ_three,f] using! products h f e

lemma upper {d : ℕ} (n : ¬LinearIndependent F (powers a q r d)) :
    (matroid F L).eRk {a,q,r} < 3 := by
  have e : Set.range ![a,q,r] = {a,q,r} := by
    ext x
    simp [eq_comm,or_comm,or_left_comm]
  have k := mt (rank_iff (F:=F) (v:=![a,q,r])).mpr (mt cube n)
  rw [e,Fintype.card_fin] at k
  refine lt_of_le_of_ne (((matroid F L).eRk_le_encard _).trans ?_) (by simpa using k)
  calc
    _ ≤ ({q,r} : Set L).encard + 1 := Set.encard_insert_le _ _
    _ ≤ ({r} : Set L).encard + 1 + 1 := add_le_add_left (Set.encard_insert_le _ _) _
    _ = 3 := by norm_num

#print axioms cube
#print axioms upper
end
end SigmaSycamore

/-! Read both bounds on the algebraic rank inside a subfield. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat
open AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}

lemma count (h : AlgebraicIndependent F v)
    (i : ∀ j, IsAlgebraic (IntermediateField.adjoin F S) (v j)) :
    (Fintype.card I : ℕ∞) ≤ (matroid F L).eRk S := by
  have e : Set.range v ⊆ (matroid F L).closure S := by
    rw [enclosed]
    rintro _ ⟨j,rfl⟩
    exact i j
  rw [← rank_iff.mp h,← (matroid F L).eRk_closure_eq S]
  exact (matroid F L).eRk_mono e

lemma at_least {v : Bool → L} (h : AlgebraicIndependent F v)
    (i : ∀ j, v j ∈ IntermediateField.adjoin F S) :
    2 ≤ (matroid F L).eRk S := by
  simpa using count (S:=S) h (fun j =>
    isAlgebraic_algebraMap (⟨_,i j⟩ : IntermediateField.adjoin F S))

lemma sparse {K : Type} [CommRing K] [Algebra F K] (f : K →ₐ[F] L)
    (e : Function.Injective f) (b : (matroid F L).eRk S < 3)
    (d : ∀ x, IsAlgebraic (IntermediateField.adjoin F S) (f x)) :
    ∀ v : Option (Option Unit) → K, ¬AlgebraicIndependent F v := by
  intro v h
  have l := count (S:=S) (h.map' e) (fun j => d (v j))
  exact b.not_ge (by simpa using l)

#print axioms count
#print axioms at_least
#print axioms sparse
end
end SigmaSycamore

/-! If one coordinate is algebraic over the other two, the remaining pair supplies two independent directions. -/

namespace SigmaSycamore
noncomputable section
open scoped Classical ENat
open AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {I : Type} [Fintype I] {v : I → L}
variable {a q r : L} {S : Set L}

lemma remove (h : IsAlgebraic (IntermediateField.adjoin F S) a) :
    (matroid F L).eRk (insert a S) ≤ (matroid F L).eRk S := by
  have i : a ∈ (matroid F L).closure S := by rw [enclosed]; exact h
  exact ((matroid F L).eRk_mono (Set.insert_subset i
    ((matroid F L).subset_closure S (by simp)))).trans ((matroid F L).eRk_closure_eq S).le

lemma remaining (l : 2 ≤ (matroid F L).eRk {a,q,r})
    (h : IsAlgebraic (IntermediateField.adjoin F {q,r}) a) :
    Transcendental (IntermediateField.adjoin F {r}) q := by
  intro j
  have i := (((l.trans (remove h)).trans (remove j)).trans
    ((matroid F L).eRk_le_encard {r}))
  norm_num at i

#print axioms remove
#print axioms remaining
end
end SigmaSycamore

/-! Use the two independent coordinates to produce quadratically many directions. -/

namespace SigmaSycamore
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra

def pair (x q : K) (j : Bool) := if j then x else q
abbrev Index (d : ℕ) := Fin (d+1) × Fin (d+1)
def pairPowers (x q : K) (d : ℕ) (i : Index d) := x^i.1.val*q^i.2.val

def rect (F : Type) [Field F] [Algebra F K] (x q : K) (d : ℕ) :=
  Submodule.span F (Set.range (pairPowers x q d))

instance : FiniteDimensional F (rect F x q d) := Module.Finite.span_of_finite _ (Set.finite_range _)

lemma pair_free (h : AlgebraicIndependent F (pair x q)) :
    LinearIndependent F (pairPowers x q d) := by
  let p (i : Index d) (j : Bool) := if j then i.1.val else i.2.val
  have e : Function.Injective p := fun _ _ a =>
    Prod.ext (Fin.ext (congrFun a true)) (Fin.ext (congrFun a false))
  simpa [Fintype.prod_bool,p,pair,mul_comm] using! products h p e

lemma size (h : AlgebraicIndependent F (pair x q)) (d : ℕ) :
    finrank F (rect F x q d) = (d+1)^2 := by
  rw [rect,finrank_span_eq_card (pair_free h)]
  simp [Index,pow_two]

#print axioms pair
#print axioms pairPowers
#print axioms rect
#print axioms pair_free
#print axioms size
end
end SigmaSycamore

/-! The rectangle is stable and its image lies in the algebra of the two residues. -/

namespace SigmaSycamore
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra

lemma invariant (f : Flow F D) (b : D x = 0) (e : D q=q)
    (p : y ∈ rect F x q d) : D y ∈ rect F x q d := by
  induction p using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u,rfl⟩ := hy
    have i : D x=(0:F) • x := by rwa [zero_smul]
    have j : D q=(1:F) • q := by rwa [one_smul]
    unfold pairPowers
    rw [f.combine (f.weight _ _ i _) (f.weight _ _ j _)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ px py => rw [map_add]; exact Submodule.add_mem _ px py
  | smul k x hx ih =>
    obtain ⟨l,hl⟩ := f.smul k
    rw [hl]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ hx)

lemma contained (φ : K →ₐ[F] R) (p : y ∈ rect F x q d) :
    φ y ∈ Algebra.adjoin F ({φ x,φ q} : Set R) := by
  let B := Algebra.adjoin F ({φ x,φ q} : Set R)
  induction p using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    rw [pairPowers,map_mul,map_pow,map_pow]
    exact B.mul_mem (B.pow_mem (subset_adjoin (Or.inl rfl)) _)
      (B.pow_mem (subset_adjoin (Or.inr rfl)) _)
  | zero => rw [map_zero];exact B.zero_mem
  | add x y _ _ px py => rw [map_add];exact B.add_mem px py
  | smul k x _ ih => rw [map_smul];exact B.smul_mem ih _

#print axioms invariant
#print axioms contained
end
end SigmaSycamore

/-! Quadratic growth of the rectangle forces at least one transcendental residue. -/

namespace SigmaSycamore
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra

theorem survival [CharZero R] (h : AlgebraicIndependent F (pair x q)) (f : Flow F D)
    (b : D x = 0) (e : D q=q) (v : φ t=0) (c : φ (D t)≠0)
    (o : ∀ d, ShortOrder φ t (7*d+1) (rect F x q d)) :
    Transcendental F (φ x) ∨ Transcendental F (φ q) := by
  by_contra! g
  let B := Algebra.adjoin F ({φ x,φ q} : Set R)
  have i : IsAlgebraic F (φ x) := not_not.mp g.1
  have j : IsAlgebraic F (φ q) := not_not.mp g.2
  have : FiniteDimensional F B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (by simp) (by
      rintro _ (rfl|rfl)
      · exact i.isIntegral
      · exact j.isIntegral)
  let n := finrank F B.toSubmodule
  let d := 7*n
  have k := f.compare (U:=B.toSubmodule) (fun _ u => invariant f b e u)
    (fun _ u => contained φ u) (o d) v c
  rw [size h] at k
  change (7*n+1)^2 ≤ (7*(7*n)+1)*n at k
  nlinarith

#print axioms survival
end
end SigmaSycamore

/-! A transcendental residue at a balanced split transfers contact to every derivation preserving the coordinate ring. -/

namespace SigmaSycamore
noncomputable section
open Polynomial SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [IsDomain K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable [Algebra ℚ K] [CharZero R]
variable [CharZero F] {a q r : K} {s : F}

theorem consequence (w : Flow F D) (f : Flow F T)
    (p : D q=q) (s₀ : s≠0) (h : D r=s • r) (e : D a=(-2*(1+s)) • a)
    (z : Transcendental F (φ (source a q r)) ∨ Transcendental F (φ q))
    (o : φ (output a q r)=0) (d : φ (D (output a q r))=0) (m : output a q r ≠ 0)
    (l : ∀ v : Option (Option Unit) → K, ¬AlgebraicIndependent F v) :
    φ (T (output a q r)) = 0 := by
  have mt : ∃ t : K, φ t=0 ∧ φ (D t)≠0 := by
    by_contra! b
    obtain ⟨⟨Q,i⟩,⟨P,j⟩,⟨A,k⟩⟩ := SigmaYew.residues w p s₀ h e b o
    rcases z with u|u
    · have v : φ (source a q r) = algebraMap F R (source A Q P) := by
        simp only [source,map_mul,map_pow,i,j,k]
      rw [v] at u
      exact u (isAlgebraic_algebraMap (source A Q P))
    · rw [i] at u
      exact u (isAlgebraic_algebraMap Q)
  obtain ⟨t,b,c⟩ := mt
  exact z.elim (fun k => transfer w f k b c d o m l) (fun k => transfer w f k b c d o m l)

#print axioms consequence
end
end SigmaSycamore

/-! Constants of finite order at a moving place cannot vanish there. -/

namespace SigmaSycamore
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra

lemma unit [CharZero R] (f : Flow F D) (u : φ t = 0) (v : φ (D t) ≠ 0)
    (m : D x = 0) (w : ∃ k : ℕ, ∃ a, φ a ≠ 0 ∧ x=a*t^k) : φ x ≠ 0 := by
  obtain ⟨k,a,h,r⟩ := w
  have b := f.detect u v h k
  rw [← r] at b
  cases k with
  | zero => exact b
  | succ k =>
    rw [Function.iterate_succ_apply,m,
      Function.iterate_fixed (map_zero D) k,map_zero] at b
    exact (b rfl).elim

#print axioms unit
end
end SigmaSycamore

/-! A cost obstruction for the partial derivatives on a balanced logarithmic split. -/

/-! Constants of a logarithmic flow inside a chosen subfield. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}

def constants (w : Flow F D) (B : IntermediateField F L) : Subfield L where
  carrier := {z | z∈B ∧ D z=0}
  zero_mem' := ⟨zero_mem _,map_zero _⟩
  one_mem' := ⟨one_mem _,w.unit⟩
  add_mem' := fun p q => ⟨add_mem p.1 q.1,by rw [map_add,p.2,q.2,add_zero]⟩
  mul_mem' := fun p q => ⟨mul_mem p.1 q.1,by rw [w.prod,p.2,q.2,mul_zero,zero_mul,add_zero]⟩
  neg_mem' := fun p => ⟨neg_mem p.1,by rw [map_neg,p.2,neg_zero]⟩
  inv_mem' := by
    intro x h
    refine ⟨inv_mem h.1,?_⟩
    by_cases n : x=0
    · rw [n,inv_zero,map_zero]
    have i := w.prod x x⁻¹
    rw [mul_inv_cancel₀ n,w.unit,h.2,zero_mul,zero_add] at i
    exact (mul_eq_zero.mp i.symm).resolve_left n

lemma asFlow (T : Derivation F L L) : Flow F T.toLinearMap.toAddMonoidHom := by
  refine ⟨fun c => ⟨0,(T.map_algebraMap c).trans (map_zero _).symm⟩,?_⟩
  intro x y
  change T (x*y)=T x*y+x*T y
  rw [T.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,add_comm]

#print axioms constants
#print axioms asFlow
end
end SigmaMagnolia

/-! Vanishing on a field extends to all algebraic elements in characteristic zero. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}

lemma zero_field (e : ∀ y∈S,T y=0) (h : x∈adjoin F S) : T x=0 := by
  induction h using IntermediateField.adjoin_induction with
  | mem y hy => exact e y hy
  | algebraMap y => exact T.map_algebraMap _
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | inv y _ f => rw [T.leibniz_inv,f,smul_zero]
  | mul y z _ _ a b => rw [T.leibniz,a,b,smul_zero,smul_zero,add_zero]

open Polynomial in
lemma algebraic [CharZero L] (e : ∀ y∈B,T y=0) (h : IsAlgebraic B x) : T x=0 := by
  have j (p : Polynomial B) : T (aeval x p) = aeval x (derivative p)*T x := by
    induction p using Polynomial.induction_on' with
    | add p q a b => rw [map_add,map_add,map_add,map_add,add_mul,a,b]
    | monomial n a =>
      have z : T (algebraMap B L a)=0 := e _ a.property
      simp only [aeval_monomial,derivative_monomial,Derivation.leibniz,
        Derivation.leibniz_pow,smul_eq_mul,map_mul,map_natCast,z]
      ring
  have d : aeval x (minpoly B x)=0 := minpoly.aeval B x
  have l := j (minpoly B x)
  rw [d,map_zero] at l
  exact (mul_eq_zero.mp l.symm).resolve_left
    ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero d)

#print axioms zero_field
#print axioms algebraic
end
end SigmaMagnolia

/-! Differentiating the coefficient field does not obstruct linearity of the commutator. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}

lemma scale (T : Derivation F L L) (c : F) (x : L) : T (c • x)=c • T x :=
  T.toLinearMap.map_smul c x

def bracket (w : Flow F D) (T : Derivation F L L) : Derivation F L L :=
  Derivation.mk'
    { toFun := fun x => D (T x) - T (D x)
      map_add' := by
        intro x y
        simp only [map_add]
        ring
      map_smul' := by
        intro c x
        obtain ⟨b,i⟩ := w.smul c
        simp only [scale,i,map_add,RingHom.id_apply,smul_sub]
        abel }
    (by
      intro x y
      change D (T (x*y))-T (D (x*y)) = x*(D (T y)-T (D y)) + y*(D (T x)-T (D x))
      simp only [T.leibniz,smul_eq_mul,w.prod,map_add]
      ring)

lemma coordinate (w : Flow F D) (h : D x=s • x) (b : T x=0 ∨ T x=x) :
    bracket w T x=0 := by
  change D (T x)-T (D x)=0
  rcases b with p|p
  · rw [p,map_zero,h,scale,p,smul_zero,sub_zero]
  · rw [p,h,scale,p,sub_self]

#print axioms bracket
#print axioms coordinate
end
end SigmaMagnolia

/-! Commuting logarithmic derivatives are constants in the field generated by the original coordinates. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}

def closure (w : Flow F D) (S : Set L) := constants w (adjoin F S)

structure Action (w : Flow F D) (S : Set L) (T : Derivation F L L) : Prop where
  stable : ∀ x∈S,T x∈adjoin F S
  commute : ∀ x∈S,bracket w T x=0

variable {w : Flow F D}

lemma Action.closed (h : Action w S T) (n : x∈closure w S) : T x ∈ closure w S := by
  refine ⟨SigmaSharp.adjoin_values le_rfl h.stable n.1,?_⟩
  have i : D (T x)-T (D x) = 0 := zero_field h.commute n.1
  rwa [n.2,map_zero,sub_zero] at i

lemma Action.ratio (h : Action w S T) (n : x∈S) (e : D x=s • x) :
    T x/x ∈ closure w S := by
  refine ⟨div_mem (h.stable _ n) (subset_adjoin _ _ n),?_⟩
  by_cases p : x=0
  · rw [p,div_zero,map_zero]
  have i : D (T x)-T (D x)=0 := h.commute _ n
  have b := w.prod (T x/x) x
  rw [div_mul_cancel₀ _ p,sub_eq_zero.mp i,e,scale,Algebra.smul_def,Algebra.smul_def] at b
  rw [mul_left_comm,div_mul_cancel₀ _ p] at b
  exact (mul_eq_zero.mp (add_right_cancel (b.symm.trans (zero_add _).symm))).resolve_right p

#print axioms closure
#print axioms Action.closed
#print axioms Action.ratio
end
end SigmaMagnolia

/-! Extend a logarithmic action through an algebraic coordinate without introducing new elements. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}

def Weights (F : Type) [Field F] [Algebra F L] (D : L →+ L) (S : Set L) :=
  ∀ x∈S,∃ c : F, D x=c • x

lemma diagonal (i : Weights F D S) (e : ∀ x∈S,T x=0 ∨ T x=x) :
    Action w S T where
  stable x h := by
    rcases e _ h with t|t
    · rw [t];exact zero_mem _
    · rw [t];exact subset_adjoin _ _ h
  commute x h := by
    obtain ⟨_,g⟩ := i _ h
    exact coordinate w g (e _ h)

lemma Action.extend [CharZero L] (h : Action w S T) (i : IsAlgebraic (adjoin F S) a) :
    Action w (insert a S) T := by
  have p : adjoin F S ≤ adjoin F (insert a S) :=
    adjoin_le_iff.mpr (fun x hx => subset_adjoin _ _ (Or.inr hx))
  constructor
  · rintro x (rfl|j)
    · apply SigmaSharp.preserve p _ (subset_adjoin _ _ (Or.inl rfl)) i
      exact fun y k => p (SigmaSharp.adjoin_values le_rfl h.stable k)
    · exact p (h.stable _ j)
  · rintro x (rfl|j)
    · exact algebraic (fun _ v => zero_field h.commute v) i
    · exact h.commute _ j

#print axioms Weights
#print axioms diagonal
#print axioms Action.extend
end
end SigmaMagnolia

/-! Adjoin the constants of the generated field to obtain one ring for all the derivations. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}

def ringOf (w : Flow F D) (S : Set L) : Subalgebra F L :=
  Algebra.adjoin F ((closure w S : Set L) ∪ S)

lemma from_coord (h : x ∈ S) : x ∈ ringOf w S := Algebra.subset_adjoin (Or.inr h)
lemma from_constant (h : x ∈ closure w S) : x ∈ ringOf w S := Algebra.subset_adjoin (Or.inl h)

lemma inside (i : x ∈ ringOf w S) : x ∈ adjoin F S := by
  suffices h : ringOf w S ≤ (adjoin F S).toSubalgebra from h i
  apply Algebra.adjoin_le
  rintro t (h|h)
  · exact h.1
  · exact subset_adjoin _ _ h

lemma preserve {V : L →+ L} (f : Flow F V) (k : ∀ z∈closure w S,V z ∈ closure w S)
    (p : ∀ z∈S,V z ∈ ringOf w S) (i : x∈ringOf w S) : V x ∈ ringOf w S := by
  induction i using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h|h
    · exact from_constant (k _ h)
    · exact p _ h
  | algebraMap c =>
    obtain ⟨b,e⟩ := f.scalar c
    rw [e]
    exact (ringOf w S).algebraMap_mem b
  | add a b _ _ i j => rw [map_add];exact add_mem i j
  | mul a b m n i j => rw [f.prod];exact add_mem (mul_mem i n) (mul_mem m j)

#print axioms ringOf
#print axioms from_coord
#print axioms from_constant
#print axioms inside
#print axioms preserve
end
end SigmaMagnolia

/-! Both operators preserve the ring, even where a logarithmic rate has to be supplied implicitly. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}

lemma Weights.flow (u : Weights F D S) (i : x∈ringOf w S) : D x∈ringOf w S := by
  apply preserve w _ _ i
  · intro z e
    rw [e.2]
    exact zero_mem _
  · intro z e
    obtain ⟨c,j⟩ := u z e
    rw [j]
    exact (ringOf w S).smul_mem (from_coord e) c

lemma Action.flow (u : Weights F D S) (h : Action w S T) (i : x∈ringOf w S) :
    T x ∈ ringOf w S := by
  refine preserve (asFlow T) (fun _ e => h.closed e) ?_ i
  intro z e
  change T z ∈ _
  obtain ⟨c,j⟩ := u z e
  by_cases m : z=0
  · rw [m,map_zero]; exact zero_mem _
  exact (div_mul_cancel₀ (T z) m) ▸
    (mul_mem (from_constant (h.ratio e j)) (from_coord e) : T z/z*z ∈ ringOf w S)

variable {A : Subalgebra F L}

def op (D : L →+ L) (s : ∀ x∈A,D x∈A) : A →+ A where
  toFun x := ⟨D x.val,s _ x.property⟩
  map_zero' := Subtype.ext (map_zero D)
  map_add' x y := Subtype.ext (map_add D x.val y.val)

lemma restrict (f : Flow F D) (s : ∀ x∈A,D x∈A) : Flow F (op D s) := by
  constructor
  · intro c
    obtain ⟨b,j⟩ := f.scalar c
    exact ⟨b,Subtype.ext j⟩
  exact fun x y => Subtype.ext (f.prod x.val y.val)

#print axioms Weights.flow
#print axioms Action.flow
#print axioms op
#print axioms restrict
end
end SigmaMagnolia

/-! The partial logarithmic derivatives of the three factors annihilate every tangent direction. -/

namespace SigmaMagnolia
noncomputable section
open SigmaContact SigmaHemlock
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R] [Algebra F K] [Algebra F R]
variable {φ : K →ₐ[F] R} {P : K →+ K} {a q r i j k : K}

lemma evaluate (f : Flow F P) (x : K) : P (G x) = P x * (2*x+1) := by
  rw [G,pow_two,map_add,map_add,f.prod,f.unit]
  ring

lemma gradient (f : Flow F P) (o : φ (output a q r)=0) (d : φ (P (output a q r))=0)
    (u : P a=i*a) (v : P q=j*q) (l : P r=k*r) :
    φ i * first (φ a) + φ j * second (φ q) + φ k * second (φ r) = 0 := by
  have m : (φ a+1)*G (φ q)*G (φ r)=1 := by
    simpa only [output,G,map_sub,map_mul,map_add,map_pow,map_one,sub_eq_zero] using o
  have n := mul_ne_zero_iff.mp (ne_zero_of_eq_one m)
  obtain ⟨g,h⟩ := mul_ne_zero_iff.mp n.1
  have b := n.2
  rw [output,map_sub,f.unit,sub_zero,f.prod,f.prod,map_add P a 1,f.unit,add_zero,evaluate f,
    evaluate f,u,v,l] at d
  simp only [G,map_mul,map_add,map_pow,map_one,map_ofNat] at d
  change φ i * (φ a/(φ a+1)) + φ j * (φ q*(2*φ q+1)/G (φ q)) +
    φ k * (φ r*(2*φ r+1)/G (φ r)) = 0
  field_simp
  unfold G
  linear_combination d

#print axioms evaluate
#print axioms gradient
end
end SigmaMagnolia

/-! A direction on the coordinate field and the inequality required of its logarithmic derivative. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}
open SigmaHemlock AlgebraicIndependent
variable {R Γ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ]
variable {ψ : closure w S →+* R} {ν : Valuation (closure w S) Γ} {X : closure w S}
variable {A Q P : R}

def Directions (F L : Type) [Field F] [Field L] [Algebra F L] :=
  ∀ (B : IntermediateField F L) (x : L), Transcendental B x →
    ∃ T : Derivation F L L, (∀ z∈B,T z=0) ∧ T x=x

def Cost {w : Flow F D} {S : Set L} (ν : Valuation (closure w S) Γ) (X : closure w S) :=
  ∀ a q r : L, S = {a,q,r} → IsAlgebraic (adjoin F {q,r}) a →
    ∀ T : Derivation F L L, T q=q → T r=0 →
    ∀ c : closure w S, c.val=T a/a → ν c^2 < ν X

def Tangent {w : Flow F D} {S : Set L} (ψ : closure w S →+* R) (a q r : L) (A Q P : R) :=
  ∀ T, Action w S T → ∀ i j k : closure w S, T a=i.val*a → T q=j.val*q → T r=k.val*r →
    ψ i * A + ψ j * Q + ψ k * P = 0

lemma Tangent.swap (h : Tangent ψ a q r A Q P) : Tangent ψ q a r Q A P := by
  intro T b i j k l m n
  rw [add_comm (ψ i * Q)]
  exact h T b j i k m l n

lemma Tangent.flip (h : Tangent ψ a q r A Q P) : Tangent ψ a r q A P Q := by
  intro T b i j k l m n
  rw [add_right_comm]
  exact h T b i k j l n m

#print axioms Directions
#print axioms Cost
#print axioms Tangent
#print axioms Tangent.swap
#print axioms Tangent.flip
end
end SigmaMagnolia

/-! A nonzero gradient component rules out an independent variation of that coordinate. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}
open SigmaHemlock AlgebraicIndependent
variable {R Γ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ]
variable {ψ : closure w S →+* R} {ν : Valuation (closure w S) Γ} {X : closure w S}
variable {A Q P : R}

lemma Tangent.algebraic (h : Tangent ψ a q r A Q P) (g : Directions F L)
    (u : Weights F D S) (i : S={a,q,r}) (n : A ≠ 0) :
    IsAlgebraic (adjoin F {q,r}) a := by
  subst S
  by_contra m
  obtain ⟨T,e,f⟩ := g _ _ m
  have k : Action w {a,q,r} T := by
    apply diagonal u
    rintro z (rfl|j)
    · exact Or.inr f
    · exact Or.inl (e _ (subset_adjoin _ _ j))
  have b := h T k 1 0 0 (by simpa using f)
    (by rw [e _ (subset_adjoin F {q,r} (Or.inl rfl))];simp)
    (by rw [e _ (subset_adjoin F {q,r} (Or.inr rfl))];simp)
  exact n (by simpa using b)

lemma Tangent.ratio [CharZero L] (h : Tangent ψ a q r A Q P) (g : Directions F L)
    (u : Weights F D S) (l : 2 ≤ (matroid F L).eRk S) (k : Cost ν X)
    (i : S={a,q,r}) : Ratio ν ψ X A Q := by
  intro n
  have e := h.algebraic g u i n
  subst S
  obtain ⟨T,b,d⟩ := g _ _ (SigmaSycamore.remaining l e)
  have m := b r (subset_adjoin F {r} rfl)
  have j : Action w {a,q,r} T := by
    apply Action.extend _ e
    apply diagonal (fun z p => u z (Or.inr p))
    rintro z (rfl|rfl)
    · exact Or.inr d
    · exact Or.inl m
  obtain ⟨c,p⟩ := u a (Or.inl rfl)
  let v : closure w {a,q,r} := ⟨T a/a,j.ratio (Or.inl rfl) p⟩
  have t : T a=v.val*a := by
    change T a=T a/a*a
    by_cases f : a=0
    · rw [f,map_zero,mul_zero]
    exact (div_mul_cancel₀ _ f).symm
  refine ⟨v,k a q r rfl e T d m v rfl,?_⟩
  have y := h T j v 1 0 t (by simpa using d) (by simpa using m)
  rw [add_comm]
  simpa using y

#print axioms Tangent.algebraic
#print axioms Tangent.ratio
end
end SigmaMagnolia

/-! The tangent identities in all coordinate directions violate the valuation bound. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}
open SigmaHemlock AlgebraicIndependent
variable {R Γ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ]
variable {ψ : closure w S →+* R} {ν : Valuation (closure w S) Γ} {X : closure w S}
variable {A Q P : R}

theorem impossible [CharZero L] (g : Directions F L) (u : Weights F D S)
    (l : 2 ≤ (matroid F L).eRk S) (k : Cost ν X) (i : S={a,q,r})
    (h : Tangent ψ a q r (first A) (second Q) (second P))
    (s : ν 2=1) (t : ν 3=1) (m : (A+1)*SigmaYew.G Q*SigmaYew.G P = 1)
    (x : ψ X=A*(Q*P)^2) (p : 1 < ν X) : False := by
  apply SigmaHemlock.contradiction ν ψ s t m x p
  · exact h.ratio g u l k i
  · apply h.flip.ratio g u l k
    rw [i];ext;simp [or_comm]
  · apply h.swap.ratio g u l k
    rw [i];ext;simp [or_left_comm]
  · apply h.swap.flip.ratio g u l k
    rw [i];ext;simp [or_comm,or_left_comm]
  · apply h.flip.swap.ratio g u l k
    rw [i];ext;simp [or_comm,or_left_comm]
  · apply h.flip.swap.flip.ratio g u l k
    rw [i];ext;simp [or_comm,or_left_comm]

#print axioms impossible
end
end SigmaMagnolia

/-! A contact identity on the common ring yields the linear relations in its residue field. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}
open SigmaHemlock AlgebraicIndependent
variable {R Γ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ]
variable {ψ : closure w S →+* R} {ν : Valuation (closure w S) Γ} {X : closure w S}
variable [Algebra F R] {φ : ringOf w S →ₐ[F] R} {A Q P : ringOf w S}

def embed (w : Flow F D) (S : Set L) : closure w S →+* ringOf w S where
  toFun c := ⟨c.val,from_constant c.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def image (φ : ringOf w S →ₐ[F] R) : closure w S →+* R :=
  φ.toRingHom.comp (embed w S)

def induced (u : Weights F D S) (h : Action w S T) : ringOf w S →+ ringOf w S :=
  op T.toLinearMap.toAddMonoidHom (fun _ i => h.flow u i)

lemma tangent (u : Weights F D S) (o : φ (output A Q P)=0)
    (d : ∀ T : Derivation F L L, ∀ h : Action w S T, φ (induced u h (output A Q P))=0) :
    Tangent (image φ) A.val Q.val P.val (first (φ A)) (second (φ Q)) (second (φ P)) := by
  intro T h i j k li lj lk
  have f : Flow F (induced u h) := restrict (asFlow T) (fun _ v => h.flow u v)
  exact gradient (i:=embed w S i) (j:=embed w S j) (k:=embed w S k)
    f o (d _ h) (Subtype.ext li) (Subtype.ext lj) (Subtype.ext lk)

#print axioms embed
#print axioms image
#print axioms induced
#print axioms tangent
end
end SigmaMagnolia

/-! The chosen logarithmic rates preserve the product and define a flow on the common ring. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}

lemma weights (i : S={a,q,r}) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) : Weights F D S := by
  subst S
  rintro x (rfl|rfl|rfl)
  · exact ⟨_,e⟩
  · exact ⟨1,by rw [one_smul,p]⟩
  · exact ⟨_,h⟩

lemma fixed (w : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) : D (source a q r)=0 := by
  have f := w.combine e (w.weight _ _ (w.combine (show D q=(1:F) • q by rwa [one_smul]) h) 2)
  rw [show -(2:F)*(1+s)+(↑(2:ℕ):F)*(1+s)=0 by push_cast;ring,zero_smul] at f
  exact f

lemma constant (w : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) : source a q r ∈ closure w {a,q,r} :=
  by
    have i : a ∈ adjoin F {a,q,r} := subset_adjoin F _ (Or.inl rfl)
    have j : q ∈ adjoin F {a,q,r} := subset_adjoin F _ (Or.inr (Or.inl rfl))
    have k : r ∈ adjoin F {a,q,r} := subset_adjoin F _ (Or.inr (Or.inr rfl))
    exact ⟨mul_mem i (pow_mem (mul_mem j k) 2),fixed w e p h⟩

def primary {w : Flow F D} (u : Weights F D S) : ringOf w S →+ ringOf w S :=
  op D (fun _ v => u.flow v)

#print axioms weights
#print axioms fixed
#print axioms constant
#print axioms primary
end
end SigmaMagnolia

/-! A rank two logarithmic split with a transcendental residue must violate a coefficient estimate. -/

namespace SigmaMagnolia
noncomputable section
open scoped Classical
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}
open SigmaHemlock AlgebraicIndependent
variable {R Γ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ]
variable {ψ : closure w S →+* R} {ν : Valuation (closure w S) Γ} {X : closure w S}
variable [Algebra F R] {φ : ringOf w S →ₐ[F] R} {A Q P : ringOf w S}
variable [CharZero L] [CharZero F] [CharZero R]

theorem obstruction (g : Directions F L) (u : Weights F D S)
    (l : 2 ≤ (matroid F L).eRk S) (b : (matroid F L).eRk S < 3)
    (k : Cost ν X) (i : S={A.val,Q.val,P.val})
    (s₂ : ν 2=1) (s₃ : ν 3=1) (p : 1 < ν X)
    (x : X.val=source A.val Q.val P.val)
    (a₀ : D A.val=(-2*(1+s)) • A.val) (q₀ : D Q.val=Q.val)
    (s₀ : s ≠ 0) (r₀ : D P.val=s • P.val)
    (z : Transcendental F (φ (source A Q P)) ∨ Transcendental F (φ Q))
    (o : φ (output A Q P)=0) (d : φ (primary (w:=w) u (output A Q P))=0)
    (m : output A Q P ≠ 0) : False := by
  have j : image φ X=φ A*(φ Q*φ P)^2 := by
    change φ (embed w S X)=_
    rw [show embed w S X=source A Q P from Subtype.ext x,source,map_mul,map_pow,map_mul]
  have r := after o
  rw [← mul_assoc] at r
  apply impossible g u l k i (ψ:=image φ) _ s₂ s₃ r j p
  apply tangent u o
  intro T h
  let _ : Algebra ℚ (ringOf w S) :=
    ((algebraMap F (ringOf w S)).comp (algebraMap ℚ F)).toAlgebra
  have f : Flow F (primary (w:=w) u) := restrict w (fun _ t => u.flow t)
  have t : Flow F (induced u h) := restrict (asFlow T) (fun _ v => h.flow u v)
  apply SigmaSycamore.consequence f t (Subtype.ext q₀) s₀
    (Subtype.ext r₀) (Subtype.ext a₀) z o d m
  apply SigmaSycamore.sparse (ringOf w S).val (fun _ _ e => Subtype.ext e) b
  intro y
  exact isAlgebraic_algebraMap (⟨_,inside y.property⟩ : adjoin F S)

#print axioms obstruction
end
end SigmaMagnolia
