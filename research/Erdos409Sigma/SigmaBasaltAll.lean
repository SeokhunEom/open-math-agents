import SigmaFlintMixed

/-! A general product of two separable polynomials with a fixed nonzero multiplier and the mixed fourth-power transition. -/

/- A summand with a unique rational weight cannot survive a relation in a stable residue kernel. -/

namespace SigmaBasalt
noncomputable section
open scoped Classical
open Finset Polynomial
variable {K L R : Type} [CommRing K] [Algebra ℚ K] [Field L] [CharZero L] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] L} {φ : K →ₐ[ℚ] R} {D : Derivation ℚ L L}
variable {P Q : ℚ[X]} {A T C : K} {k : ℕ}

def Stable (σ : K →ₐ[ℚ] L) (φ : K →ₐ[ℚ] R) (D : Derivation ℚ L L) : Prop :=
  ∀ z w : K,φ z=0 → D (σ z)=σ w → φ w=0

lemma isolate {ι : Type} {i : ι} {S : Finset ι} {v : ι → ℚ} {x : ι → K}
    (g : Stable σ φ D) (a : i∈S) (b : ∀ j∈S,v j=v i → j=i)
    (d : ∀ j∈S,D (σ (x j))=v j • σ (x j)) (h : φ (∑ j∈S,x j)=0) : φ (x i)=0 := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases t : ∀ j∈S,j=i
    · have e : S={i} := Finset.ext fun j => by
        rw [mem_singleton];exact ⟨t j,fun r => r.symm ▸ a⟩
      simpa only [e,sum_singleton] using h
    push Not at t
    obtain ⟨j,c,n⟩ := t
    let y := fun p => (v p-v j) • x p
    have f : φ (∑ p∈S,y p)=0 := by
      have u : φ (∑ p∈S,v p • x p)=0 := by
        apply g _ _ h
        simp only [map_sum,map_smul]
        exact sum_congr rfl d
      simp only [y,sub_smul,sum_sub_distrib,←Finset.smul_sum,map_sub,map_smul,h,u,smul_zero,sub_zero]
    have t : φ (y i)=0 := by
      apply ih (S.erase j) (erase_ssubset c) (mem_erase.mpr ⟨n.symm,a⟩)
      · intro p e
        exact b _ (mem_of_mem_erase e)
      · intro p e
        rw [show y p=(v p-v j) • x p from rfl,map_smul]
        change D.toLinearMap (_ • _) = _
        rw [map_smul,show D.toLinearMap (σ (x p))=v p • σ (x p) from d _ (mem_of_mem_erase e)]
        exact smul_comm (v p-v j) (v p) (σ (x p))
      rw [sum_erase_eq_sub c,show y j=0 by simp [y],sub_zero]
      exact f
    have v₀ : v i-v j≠0 := sub_ne_zero.mpr (fun e => n (b j c e.symm))
    rw [show y i=(v i-v j) • x i from rfl,map_smul] at t
    exact (smul_eq_zero.mp t).resolve_left v₀

#print axioms Stable
#print axioms isolate

end
end SigmaBasalt

/- Expand a product of two polynomials into logarithmic eigenvectors and detect nonzero extreme weights. -/

namespace SigmaBasalt
noncomputable section
open scoped Classical
open Finset Polynomial
variable {K L R : Type} [CommRing K] [Algebra ℚ K] [Field L] [CharZero L] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] L} {φ : K →ₐ[ℚ] R} {D : Derivation ℚ L L}
variable {P Q : ℚ[X]} {A T C : K} {k : ℕ}

lemma extreme {ι : Type} {i : ι} {S : Finset ι} {v : ι → ℚ} {x : ι → K}
    (g : Stable σ φ D) (a : i∈S) (b : ∀ j∈S,v j=v i → j=i) (c : v i≠0)
    (d : ∀ j∈S,D (σ (x j))=v j • σ (x j)) (h : φ (∑ j∈S,x j)=1) : φ (x i)=0 := by
  have z : φ (∑ j∈S,v j • x j)=0 := by
    apply g ((∑ j∈S,x j)-1) _ (by rw [map_sub,map_one,h,sub_self])
    simp only [map_sub,map_one,D.map_one_eq_zero,sub_zero,map_sum,map_smul]
    exact sum_congr rfl d
  have k := isolate (x:=fun j => v j • x j) g a b (by
    intro j p
    rw [map_smul]
    change D.toLinearMap _=_
    rw [map_smul,show D.toLinearMap (σ (x j))=v j • σ (x j) from d j p]) z
  rw [map_smul] at k
  exact (smul_eq_zero.mp k).resolve_left c

def column (C A T : K) (P Q : ℚ[X]) (p : ℕ × ℕ) : K :=
  C*(algebraMap ℚ K (P.coeff p.1)*A^p.1)*(algebraMap ℚ K (Q.coeff p.2)*T^p.2)

def rate (k : ℕ) (p : ℕ × ℕ) : ℚ := p.2-k*(p.1:ℚ)

lemma rectangle (C A T : K) (P Q : ℚ[X]) :
    ∑ i∈range (P.natDegree+1) ×ˢ range (Q.natDegree+1),column C A T P Q i =
      C*aeval A P*aeval T Q := by
  rw [sum_product,aeval_def,aeval_def,eval₂_eq_sum_range,eval₂_eq_sum_range,
    Finset.mul_sum _ _ C,Finset.sum_mul]
  simp only [Finset.mul_sum,column]

lemma scaled {x b : L} (h : D x=b*x) (n : ℕ) :
    D (x^n)=n*b*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D.leibniz,h,ih,Nat.cast_succ,smul_eq_mul,smul_eq_mul]
    ring

lemma measured (c : D (σ C)=0) (a : D (σ A)=-(k:L)*σ A) (t : D (σ T)=σ T)
    (P Q : ℚ[X]) (p : ℕ × ℕ) :
    D (σ (column C A T P Q p))=rate k p • σ (column C A T P Q p) := by
  have t₀ : D (σ T)=1*σ T := by rwa [one_mul]
  simp only [column,rate,map_mul,map_pow,AlgHom.commutes,D.leibniz,
    D.map_algebraMap,scaled a,scaled t₀,c,smul_eq_mul,Algebra.smul_def,map_sub,map_natCast]
  ring

#print axioms extreme
#print axioms rectangle
#print axioms scaled
#print axioms measured

end
end SigmaBasalt

/- The two opposite corners each have unique weight. Either surviving coordinate rules out stability. -/

namespace SigmaBasalt
noncomputable section
open scoped Classical
open Finset Polynomial
variable {K L R : Type} [CommRing K] [Algebra ℚ K] [Field L] [CharZero L] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] L} {φ : K →ₐ[ℚ] R} {D : Derivation ℚ L L}
variable {P Q : ℚ[X]} {A T C : K} {k : ℕ}

lemma upper {m n : ℕ} (h : 0< k) (x : ℕ × ℕ)
    (b : x∈range (m+1) ×ˢ range (n+1)) (e : rate k x=rate k (0,n)) :
    x=(0,n) := by
  have u := mem_range.mp (mem_product.mp b).2
  simp only [rate,Nat.cast_zero,mul_zero,sub_zero] at e
  have y : x.2=n+k*x.1 := by exact_mod_cast (sub_eq_iff_eq_add.mp e)
  have r : k*x.1=0 := by omega
  exact Prod.ext ((Nat.mul_eq_zero.mp r).resolve_left h.ne') (by change x.2=n;omega)

lemma lower {m n : ℕ} (h : 0< k) (x : ℕ × ℕ)
    (b : x∈range (m+1) ×ˢ range (n+1)) (e : rate k x=rate k (m,0)) :
    x=(m,0) := by
  have u := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp b).1)
  simp only [rate,Nat.cast_zero] at e
  have y : x.2+k*m=0+k*x.1 := by exact_mod_cast (sub_eq_sub_iff_add_eq_add.mp e)
  have r := Nat.mul_le_mul_left k u
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left h (by change k*x.1=k*m;omega)) (by change x.2=0;omega)

lemma unstable (g : Stable σ φ D) (c : D (σ C)=0)
    (a : D (σ A)=-(k:L)*σ A) (t : D (σ T)=σ T)
    (hk : 0< k) (dp : 0< P.natDegree) (dq : 0< Q.natDegree)
    (cp : P.coeff 0≠0) (cq : Q.coeff 0≠0)
    (s : φ T≠0 ∨ φ A≠0) (e : φ (C*aeval A P*aeval T Q)=1) : False := by
  have z : φ C≠0 := by
    intro h
    rw [map_mul,map_mul,h,zero_mul,zero_mul] at e
    exact zero_ne_one e
  rw [←rectangle] at e
  have m := measured c a t P Q
  have v (r : ℚ) (n : r≠0) : algebraMap ℚ R r≠0 :=
    (map_ne_zero_iff _ (algebraMap ℚ R).injective).mpr n
  rcases s with f|f
  · have g₀ := extreme (i:=(0,Q.natDegree)) g (by simp) (upper hk)
      (by simp [rate,dq.ne']) (fun j _ => m j) e
    rw [column,map_mul,map_mul,map_mul,map_mul,AlgHom.commutes,AlgHom.commutes,map_pow,map_pow] at g₀
    simp only [pow_zero,mul_one] at g₀
    exact mul_ne_zero (mul_ne_zero z (v _ cp))
      (mul_ne_zero (v _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt dq))) (pow_ne_zero _ f)) g₀
  have g₀ := extreme (i:=(P.natDegree,0)) g (by simp) (lower hk)
    (by simp [rate,dp.ne',hk.ne']) (fun j _ => m j) e
  rw [column,map_mul,map_mul,map_mul,map_mul,AlgHom.commutes,AlgHom.commutes,map_pow,map_pow] at g₀
  simp only [pow_zero,mul_one] at g₀
  exact mul_ne_zero (mul_ne_zero z
    (mul_ne_zero (v _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt dp))) (pow_ne_zero _ f)))
    (v _ cq) g₀

#print axioms upper
#print axioms lower
#print axioms unstable

end
end SigmaBasalt

/- A vanishing nonzero differential constant would stabilize the entire bounded residue kernel. -/

namespace SigmaBasalt
noncomputable section
open Filter Polynomial
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical NNReal
open SigmaLookup (Base rate_top)
open SigmaSpin (Vanishes local_unit mapped_scalar)
open SigmaPlace SigmaVolumeTest
open SigmaRank (ld)
open SigmaEcho (localRing)
open SigmaFlint (Transition)
variable {u : Ultrafilter ℕ} {M a q c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {w k : ℕ} {P Q : ℚ[X]}
variable {J : Subfield (U u)} {H : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}
variable {x z : U u}
variable {K R : Type} [CommRing K] [Algebra ℚ K] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {A T C : K}

def Pole (H : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u))
    (y : ℕ → ℕ) := ∃ v∈H,invertible u y v ∧ ld D v∉place u y

lemma stable (p : ∀ᶠ i in u,(y i).Prime) (d : Tendsto y u atTop)
    (e : ∀ w,φ w=0 ↔ Vanishes u y (σ w))
    (m : ∀ w,σ w∈H) (h : ∀ w,σ w∈small (rate_top d))
    (n : ¬Pole H D y) (r : z≠0) (v : Vanishes u y z)
    (i : z∈H) (t : z∈small (rate_top d)) (f : D z=0) : Stable σ φ D := by
  intro a b g j
  by_contra u₀
  have l : ¬Vanishes u y (D (σ a)) := j.symm ▸ mt (e b).mpr u₀
  have a₀ : σ a≠0 := by
    intro w
    apply l
    rw [w,map_zero,Vanishes,zero_div]
    exact zero_mem _
  obtain ⟨r₀,s₀,k,q₀⟩ := SigmaSpin.paired p d a₀ r ((e _).mp g) v (h _) t
  exact n ⟨_,H.div_mem (pow_mem (m _) r₀) (pow_mem i s₀),q₀,
    SigmaSpin.pole p d k a₀ r ((e _).mp g) l f⟩

lemma preserve (p : ∀ᶠ i in u,(y i).Prime)
    (h : ∀ z∈J,z≠0 → D z=0 → ¬Vanishes u y z) (i : x∈J) (f : D x=0) : x∈place u y := by
  by_contra n
  have r : x≠0 := fun t => n (t.symm ▸ zero_mem _)
  have g := SigmaLocalization.valuation p n
  have d : D x⁻¹=0 := by rw [D.leibniz_inv,f,smul_zero]
  have k := ((local_unit p g).mp (h _ (inv_mem i) (inv_ne_zero r) d)).2.2
  rw [inv_inv] at k
  exact n k

#print axioms Pole
#print axioms stable
#print axioms preserve

end
end SigmaBasalt

/- Positive integers have growth value at least one. The known product has value strictly above one. -/

namespace SigmaBasalt
noncomputable section
open Filter Polynomial
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical NNReal
open SigmaLookup (Base rate_top)
open SigmaSpin (Vanishes local_unit mapped_scalar)
open SigmaPlace SigmaVolumeTest
open SigmaRank (ld)
open SigmaEcho (localRing)
open SigmaFlint (Transition)
variable {u : Ultrafilter ℕ} {M a q c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {w k : ℕ} {P Q : ℚ[X]}
variable {J : Subfield (U u)} {H : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}
variable {x z : U u}
variable {K R : Type} [CommRing K] [Algebra ℚ K] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {A T C : K}
open SigmaChestnut (level value)
open scoped Topology

lemma value_pos (l : Tendsto M u atTop) (s : N u c∈small (rate_top l)) (p : ∀ᶠ i in u,0< c i) :
    1≤ value M (N u c) := by
  have n : N u c≠0 := mk_ne_zero.mpr (p.mono fun _ e => Nat.cast_ne_zero.mpr e.ne')
  rw [←NNReal.coe_le_coe,NNReal.coe_one,SigmaChestnut.eval _ n,Real.one_le_exp_iff]
  apply ge_of_tendsto (SigmaChestnut.limit (l:=l) s n)
  filter_upwards [p,(rate_top l).eventually (eventually_gt_atTop 0),
    eventually_rep_mk u (fun j => (c j:ℚ))] with j b t e
  rw [SigmaChestnut.index,show (N u c).rep j=(c j:ℚ) from e,Rat.cast_natCast]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast b)) t.le

lemma value_big (l : Tendsto M u atTop) (s : N u a*N u q^k∈small (rate_top l))
    (p : ∀ᶠ i in u,M i≤ a i*q i^k) : 1< value M (N u a*N u q^k) := by
  rw [←SigmaWake.N_pow,←N_mul] at s ⊢
  have c := SigmaCape.price l s p
  rw [←NNReal.coe_lt_coe,NNReal.coe_one,SigmaChestnut.eval _ c.nz,Real.one_lt_exp_iff]
  exact zero_lt_one.trans_le c.large

def fixed (J : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) : Subfield (U u) :=
  SigmaMagnolia.constants (SigmaMagnolia.asFlow D)
    (J.toIntermediateField (fun _ => by simp))

lemma weigh (l : Tendsto M u atTop) (m : J≤ small (rate_top l)) :
    ∃ ν : Valuation (fixed J D) ℝ≥0,(∀ r : ℚ,r≠0 → ν (r:fixed J D)=1) ∧
      ∀ v : fixed J D,ν v=value M v.val := by
  let ν := SigmaChestnut.valuation (l:=l) (fixed J D).subtype (fun v => m v.property.1)
  refine ⟨ν,?_,fun _ => rfl⟩
  intro r d
  change value M ((fixed J D).subtype (r:fixed J D))=1
  rw [map_ratCast]
  exact SigmaChestnut.constant (l:=l) (SubfieldClass.ratCast_mem (Base l) r)
    (Rat.cast_ne_zero.mpr d)

#print axioms value_pos
#print axioms value_big
#print axioms fixed
#print axioms weigh

end
end SigmaBasalt

/- Read the polynomial equation and its logarithmic derivative at the output prime. -/

namespace SigmaBasalt
noncomputable section
open Filter Polynomial
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical NNReal
open SigmaLookup (Base rate_top)
open SigmaSpin (Vanishes local_unit mapped_scalar)
open SigmaPlace SigmaVolumeTest
open SigmaRank (ld)
open SigmaEcho (localRing)
open SigmaFlint (Transition)
variable {u : Ultrafilter ℕ} {M a q c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {w k : ℕ} {P Q : ℚ[X]}
variable {J : Subfield (U u)} {H : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}
variable {x z : U u}
variable {K R : Type} [CommRing K] [Algebra ℚ K] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {A T C : K}
open SigmaChestnut (level value)
open scoped Topology

lemma read_derivative (e : ∀ w,φ w=0 ↔ Vanishes u y (σ w))
    (c₀ : D (σ C)=0) (a₀ : D (σ A)=-(k:U u)*σ A) (t : D (σ T)=σ T)
    (f : Vanishes u y (σ C*aeval (σ A) P*aeval (σ T) Q-1))
    (d : Vanishes u y (D (σ C*aeval (σ A) P*aeval (σ T) Q-1))) :
    φ C*aeval (φ A) P*aeval (φ T) Q=1 ∧
    -(k:R)*φ A*aeval (φ A) (derivative P)*aeval (φ T) Q+
      aeval (φ A) P*(φ T*aeval (φ T) (derivative Q))=0 := by
  have h : φ C*aeval (φ A) P*aeval (φ T) Q=1 := by
    rw [←sub_eq_zero,aeval_algHom_apply,aeval_algHom_apply,←map_one φ,←map_mul,←map_mul,←map_sub,e,
      map_sub,map_mul,map_mul,map_one,←aeval_algHom_apply,←aeval_algHom_apply]
    exact f
  refine ⟨h,?_⟩
  have n : φ C≠0 := by
    intro t
    rw [t,zero_mul,zero_mul] at h
    exact zero_ne_one h
  apply (mul_eq_zero.mp (show φ C*_=0 from ?_)).resolve_left n
  simp only [aeval_algHom_apply]
  rw [←map_natCast φ,←map_neg,←map_mul,←map_mul,←map_mul,←map_mul,←map_mul,←map_add,←map_mul,e]
  simp only [map_mul,map_natCast,map_add,map_neg,←aeval_algHom_apply]
  simp only [map_sub,D.map_one_eq_zero,sub_zero,Derivation.leibniz,D.map_aeval,
    a₀,t,c₀,smul_eq_mul] at d
  convert d using 1
  ring

lemma stationary (c : D (σ C)=0) (a : D (σ A)=-(k:U u)*σ A) (t : D (σ T)=σ T) :
    D (σ (A*T^k))=0 ∧ D (σ C)=0 := by
  refine ⟨?_,c⟩
  have e := scaled (show D (σ T)=1*σ T by rwa [one_mul]) k
  rw [map_mul,map_pow,D.leibniz,e,a,smul_eq_mul,smul_eq_mul]
  ring

#print axioms read_derivative
#print axioms stationary

end
end SigmaBasalt

/- If every fixed element is integral, the two polynomial factors cannot have a stationary product at the residue. -/

namespace SigmaBasalt
noncomputable section
open Filter Polynomial
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical NNReal
open SigmaLookup (Base rate_top)
open SigmaSpin (Vanishes local_unit mapped_scalar)
open SigmaPlace SigmaVolumeTest
open SigmaRank (ld)
open SigmaEcho (localRing)
open SigmaFlint (Transition)
variable {u : Ultrafilter ℕ} {M a q c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {w k : ℕ} {P Q : ℚ[X]}
variable {J : Subfield (U u)} {H : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}
variable {x z : U u}
variable {K R : Type} [CommRing K] [Algebra ℚ K] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {A T C : K}
open SigmaChestnut (level value)
open scoped Topology

def restrict (J : Subfield (U u)) (D : Derivation ℚ (U u) (U u))
    (i : ∀ z∈J,D z=0 → z∈place u y) : fixed J D →+* localRing J y :=
  (fixed J D).subtype.codRestrict _ fun z => ⟨z.property.1,i _ z.property.1 z.property.2⟩

lemma obstruction [Algebra ℚ (localRing J y)] {φ : localRing J y →ₐ[ℚ] R}
    {A T C : localRing J y} (g : Transition u M w k P Q q a c y b)
    (l : Tendsto M u atTop) (m : J≤ small (rate_top l)) (i : ∀ z∈J,D z=0 → z∈place u y)
    (a₁ : A.val=N u a) (t₁ : T.val=N u q) (c₁ : C.val=N u c)
    (f : D (A*T^k).val=0) (d : D C.val=0)
    (r : φ C*aeval (φ A) P*aeval (φ T) Q=1)
    (o : -(k:R)*φ A*aeval (φ A) (derivative P)*aeval (φ T) Q+
      aeval (φ A) P*(φ T*aeval (φ T) (derivative Q))=0) : False := by
  let B : fixed J D := ⟨_,C.property.1,d⟩
  let X : fixed J D := ⟨_,(A*T^k).property.1,f⟩
  let σ := φ.toRingHom.comp (restrict J D i)
  obtain ⟨ν,t,j⟩ := weigh (D:=D) l m
  have z : 1≤ ν B := by
    rw [j,show B.val=N u c from c₁]
    exact value_pos l (g.sizes l).2.2 (g.cap.mono fun _ h => h.2.2.1)
  have x : 1<ν X := by
    rw [j,show X.val=A.val*T.val^k from rfl,a₁,t₁]
    exact value_big l (mul_mem (g.sizes l).2.1 (pow_mem (g.sizes l).1 _))
      (g.cap.mono fun _ h => h.1)
  have h : σ X=φ A*φ T^k := by
    change φ (A*T^k)=_
    rw [map_mul,map_pow]
  exact SigmaFlint.critical ν t σ g.power g.dp g.dq g.sp g.sq g.cp g.cq z x h r o.symm

#print axioms restrict
#print axioms obstruction

end
end SigmaBasalt

/- At a critical output prime either a differential constant has a zero, or reduction embeds the constant field. Both force a pole. -/

namespace SigmaBasalt
noncomputable section
open Filter Polynomial
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical NNReal
open SigmaLookup (Base rate_top)
open SigmaSpin (Vanishes local_unit mapped_scalar)
open SigmaPlace SigmaVolumeTest
open SigmaRank (ld)
open SigmaEcho (localRing)
open SigmaFlint (Transition)
variable {u : Ultrafilter ℕ} {M a q c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {w k : ℕ} {P Q : ℚ[X]}
variable {J : Subfield (U u)} {H : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}
variable {x z : U u}
variable {K R : Type} [CommRing K] [Algebra ℚ K] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {A T C : K}
open SigmaChestnut (level value)
open scoped Topology

lemma obtain_pole [Algebra ℚ (localRing J y)] {φ : localRing J y →ₐ[ℚ] R}
    {A T C : localRing J y} (g : Transition u M w k P Q q a c y b)
    (l : Tendsto M u atTop) (m : J≤ small (rate_top l)) (j : J≤ H.toSubfield)
    (h : J≤ small (rate_top (g.to_top l)))
    (σ : localRing J y →ₐ[ℚ] U u) (i : ∀ v,σ v=v.val)
    (e : ∀ v,φ v=0 ↔ Vanishes u y (σ v))
    (a₁ : A.val=N u a) (t₁ : T.val=N u q) (c₁ : C.val=N u c)
    (f : D (N u a)=-(k:U u)*N u a) (r : D (N u q)=N u q) (t : D (N u c)=0)
    (d : Vanishes u y (D (N u b*N u y^2))) : Pole H D y := by
  have da : D (σ A)=-(k:U u)*σ A := by rwa [i,a₁]
  have dt : D (σ T)=σ T := by rwa [i,t₁]
  have dc : D (σ C)=0 := by rwa [i,c₁]
  have z : σ C*aeval (σ A) P*aeval (σ T) Q-1=N u b*N u y^2 := by
    rw [i,i,i,a₁,t₁,c₁,g.eq]
  have v := SigmaEcho.zero_at g.py z
  rw [←z] at d
  obtain ⟨b₀,d₀⟩ := read_derivative e dc da dt v d
  have q₀ := stationary dc da dt
  simp only [i] at q₀
  by_contra n
  refine obstruction g l m (fun _ a => preserve g.py ?_ a) a₁ t₁ c₁ q₀.1 q₀.2 b₀ d₀
  intro z u₀ z₀ z₁ z₂
  have k₀ := stable g.py (g.to_top l) e
    (H:=H) (fun w => by rw [i];exact j w.property.1)
    (fun w => by rw [i];exact h w.property.1) n z₀ z₂ (j u₀) (h u₀) z₁
  refine unstable k₀ dc da dt g.power g.dp g.dq g.cp g.cq ?_ ?_
  · simp only [ne_eq,e,i,t₁,a₁]
    exact SigmaWake.survive g.py g.cop
  rw [map_mul,map_mul,←aeval_algHom_apply,←aeval_algHom_apply]
  exact b₀

#print axioms obtain_pole

end
end SigmaBasalt

/- The local exceptional case for two nonconstant separable polynomials with a known multiplier. -/

namespace SigmaBasalt
noncomputable section
open Filter Polynomial
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical NNReal
open SigmaLookup (Base rate_top)
open SigmaSpin (Vanishes local_unit mapped_scalar)
open SigmaPlace SigmaVolumeTest
open SigmaRank (ld)
open SigmaEcho (localRing)
open SigmaFlint (Transition)
variable {u : Ultrafilter ℕ} {M a q c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {w k : ℕ} {P Q : ℚ[X]}
variable {J : Subfield (U u)} {H : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}
variable {x z : U u}
variable {K R : Type} [CommRing K] [Algebra ℚ K] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {A T C : K}
open SigmaChestnut (level value)
open scoped Topology

lemma at_output (g : Transition u M w k P Q q a c y b) (l : Tendsto M u atTop) :
    N u q∈small (rate_top (g.to_top l)) ∧ N u a∈small (rate_top (g.to_top l)) ∧
    N u c∈small (rate_top (g.to_top l)) := by
  have e : ∀ᶠ i in u,a i*q i^k≤ y i^w ∧ c i≤ y i^w := by
    filter_upwards [g.cap,g.high] with i t h
    exact ⟨t.2.1.trans (Nat.pow_le_pow_left h _),t.2.2.2.trans (Nat.pow_le_pow_left h _)⟩
  refine ⟨SigmaDouble.nat_small (k:=w) (g.to_top l) ?_,
    SigmaDouble.nat_small (k:=w) (g.to_top l) ?_,
    SigmaDouble.nat_small (k:=w) (g.to_top l) (e.mono fun _ t => t.2)⟩
  · filter_upwards [g.cop,e] with i r t
    exact (Nat.le_self_pow g.power.ne' _).trans ((Nat.le_mul_of_pos_left _ r.2.1).trans t.1)
  filter_upwards [g.cop,e] with i r t
  exact (Nat.le_mul_of_pos_right _ (pow_pos r.1 _)).trans t.1

theorem ready : SigmaFlint.Ready := by
  intro u M w k P Q q a c y b g l H D ma mq mc da dq dc e
  let J := H.toSubfield ⊓ small (rate_top l) ⊓ small (rate_top (g.to_top l))
  let K := localRing J y
  have py : ∀ z : K,z.val∈place u y := fun z => z.property.2
  have rq : ∀ r : ℚ,algebraMap ℚ (U u) r∈K := by
    intro r
    rw [show algebraMap ℚ (U u) r=(r:U u) by simp]
    exact ⟨SubfieldClass.ratCast_mem J r,mapped_scalar g.py (g.to_top l) r⟩
  let _ : Algebra ℚ K := ((algebraMap ℚ (U u)).codRestrict K rq).toAlgebra
  let σ : K →ₐ[ℚ] U u := { K.subtype with commutes' := fun _ => rfl }
  obtain ⟨R,_,alg,_,φ,f⟩ := SigmaEcho.residue (F:=ℚ) g.py σ.toRingHom py
  have unique : alg=DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  obtain ⟨v,t,z⟩ := g.sizes l
  obtain ⟨v',t',z'⟩ := at_output g l
  let A : K := ⟨N u a,⟨⟨ma,t⟩,t'⟩,nat_place ..⟩
  let T : K := ⟨N u q,⟨⟨mq,v⟩,v'⟩,nat_place ..⟩
  let C : K := ⟨N u c,⟨⟨mc,z⟩,z'⟩,nat_place ..⟩
  exact obtain_pole (A:=A) (T:=T) (C:=C) (φ:=φ) (J:=J) (H:=H) g l
    (fun _ h => h.1.2) (fun _ h => h.1.1) inf_le_right σ (fun _ => rfl) f
    rfl rfl rfl da dq dc e

#print axioms at_output
#print axioms ready

end
end SigmaBasalt

/- Recover a split through two separable polynomials, including all three ways of fixing a prime of a mixed fourth and second power. -/

namespace SigmaBasalt
noncomputable section
open Filter Polynomial
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical NNReal
open SigmaLookup (Base rate_top)
open SigmaSpin (Vanishes local_unit mapped_scalar)
open SigmaPlace SigmaVolumeTest
open SigmaRank (ld)
open SigmaEcho (localRing)
open SigmaFlint (Transition)
variable {u : Ultrafilter ℕ} {M a q c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {w k : ℕ} {P Q : ℚ[X]}
variable {J : Subfield (U u)} {H : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}
variable {x z : U u}
variable {K R : Type} [CommRing K] [Algebra ℚ K] [Field R] [CharZero R]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {A T C : K}
open SigmaChestnut (level value)
open scoped Topology

theorem full {E : IntermediateField ℚ (U u)}
    (g : Transition u M w k P Q q a c y b) (l : Tendsto M u atTop)
    (c₀ : N u c∈E.acl) (e : N u a*N u q^k∈E.acl) (t : N u q∉E.acl) :
    SigmaReef.Full l E :=
  g.full_of l (ready g l) c₀ e t

theorem forward {E : IntermediateField ℚ (U u)}
    (g : Transition u M w k P Q q a c y b) (l : Tendsto M u atTop)
    (h : ¬SigmaReef.Full l E) (c₀ : N u c∈E.acl) (e : N u a*N u q^k∈E.acl) :
    N u a∈E.acl ∧ N u q∈E.acl ∧ N u b*N u y^2∈E.acl :=
  g.forward l (ready g l) h c₀ e

theorem mixed {E : IntermediateField ℚ (U u)} {x Y r : ℕ → ℕ}
    (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,SigmaFlint.Mixed (M i) (x i) (Y i) (a i) (q i) (r i) (y i) (b i))
    (h : ¬SigmaReef.Full l E) (p : N u x∈E.acl)
    (known : N u a∈E.acl ∨ N u q∈E.acl ∨ N u r∈E.acl) :
    N u a∈E.acl ∧ N u q∈E.acl ∧ N u r∈E.acl ∧ N u Y∈E.acl ∧ SigmaSail.All u E.acl x :=
  SigmaFlint.mixed ready l g h p known

#print axioms full
#print axioms forward
#print axioms mixed

end
end SigmaBasalt
