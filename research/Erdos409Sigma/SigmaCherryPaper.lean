import SigmaContactResonance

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
