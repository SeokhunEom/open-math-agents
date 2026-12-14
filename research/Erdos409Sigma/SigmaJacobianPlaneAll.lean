import SigmaSpectrumAll

/-! A weighted two-variable determinant of commuting derivations defines a Poisson bracket. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

def coord (c : K) (P Q : Derivation F K K) (u : K) : Derivation F K K :=
  (c * P u) • Q - (c * Q u) • P

lemma eval_coord (c : K) (P Q : Derivation F K K) (u v : K) :
    coord c P Q u v = c * (P u * Q v - Q u * P v) := by
  simp only [coord,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
def plane (c : K) (h : Function.Commute P Q) : SigmaWeight.Bracket F K where
  act := coord c P Q
  skew u v := by rw [eval_coord,eval_coord]; ring
  jac u v w := by
    simp only [eval_coord,map_sub,Derivation.leibniz,smul_eq_mul,h u,h v,h w]
    ring

lemma plane_act (c : K) (h : Function.Commute P Q) (u v : K) :
    (plane c h).act u v = c * (P u * Q v - Q u * P v) :=
  eval_coord c P Q u v

#print axioms plane
#print axioms plane_act
end
end SigmaJacobianPlane

/-! Over a characteristic-zero field, lift derivations along any algebraic field extension. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E : Type} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [CharZero K] [Algebra.IsAlgebraic K E]

theorem lift_derivation (E : Type) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    [Algebra.IsAlgebraic K E] (P : Derivation F K K) :
    ∃ d : Derivation F E E, ∀ x : K, d (algebraMap K E x) = algebraMap K E (P x) := by
  have := Algebra.FormallyEtale.of_isSeparable K E
  let e := tensorKaehlerEquivOfFormallyEtale F K E
  let g := (Algebra.linearMap K E).comp P.liftKaehlerDifferential
  let f := (LinearMap.liftBaseChange E g).comp e.symm.toLinearMap
  refine ⟨f.compDer (D F E),fun x => ?_⟩
  change LinearMap.liftBaseChange E g (e.symm (D F E (algebraMap K E x))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,one_smul]
  change algebraMap K E (P.liftKaehlerDifferential (D F K x)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

#print axioms lift_derivation
end
end SigmaJacobianPlane

/-! Algebraic constants have zero derivative, and commuting derivations still commute after lifting. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra H E]

def raiseBase (H : Type) [Field H] [Algebra H E] (d : Derivation F E E)
    (hd : ∀ x : H, d (algebraMap H E x)=0) : Derivation H E E where
  toFun := d
  map_add' := map_add d
  map_smul' t x := by
    rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def]
    rw [d.leibniz,hd,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

lemma zero_alg [CharZero F] (d : Derivation F E E) {x : E} (hx : IsAlgebraic F x) :
    d x = 0 := by
  have hs := (minpoly.irreducible hx.isIntegral).separable
  have m := d.map_aeval (minpoly F x) x
  rw [minpoly.aeval,map_zero,smul_eq_mul] at m
  exact (mul_eq_zero.mp m.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ..))

lemma commute_lift [Algebra K E] [CharZero K] [Algebra.IsAlgebraic K E]
    (h : Function.Commute P Q) (d e : Derivation F E E)
    (hd : ∀ x, d (algebraMap K E x)=algebraMap K E (P x))
    (he : ∀ x, e (algebraMap K E x)=algebraMap K E (Q x)) :
    Function.Commute d e := by
  have z (x : K) : ⁅d,e⁆ (algebraMap K E x)=0 := by
    rw [Derivation.commutator_apply,he,hd,hd,he,h x,sub_self]
  intro x
  exact sub_eq_zero.mp (zero_alg (raiseBase K ⁅d,e⁆ z) (Algebra.IsAlgebraic.isAlgebraic x))

#print axioms raiseBase
#print axioms zero_alg
#print axioms commute_lift
end
end SigmaJacobianPlane

/-! Lift the weighted bracket and change its field of constants at the same time. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

theorem lift_plane (E H : Type) [Field E] [Field H] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [Algebra F H] [Algebra H E] [IsScalarTower F H E]
    [CharZero K] [CharZero F] [Algebra.IsAlgebraic K E] [Algebra.IsAlgebraic F H]
    (c : K) (h : Function.Commute P Q) :
    ∃ L : SigmaWeight.Bracket H E, ∀ x y : K,
      L.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E ((plane c h).act x y) := by
  obtain ⟨d,hd⟩ := lift_derivation E P
  obtain ⟨e,he⟩ := lift_derivation E Q
  have z (g : Derivation F E E) (x : H) : g (algebraMap H E x)=0 :=
    zero_alg g (Algebra.IsAlgebraic.isAlgebraic x).algebraMap
  have w : Function.Commute (raiseBase H d (z d)) (raiseBase H e (z e)) :=
    commute_lift h d e hd he
  refine ⟨plane (algebraMap K E c) w,fun x y => ?_⟩
  rw [plane_act,plane_act]
  have e' (g : Derivation F E E) (x : E) : raiseBase H g (z g) x=g x := rfl
  simp only [e',hd,he,map_mul,map_sub]

#print axioms lift_plane
end
end SigmaJacobianPlane

/-! Taking linear combinations preserves closure under the bracket. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

lemma span_right {S : Set K} {x : K} (L : SigmaWeight.Bracket F K)
    (h : ∀ y∈S, L.act x y ∈ Submodule.span F S) :
    ∀ y∈Submodule.span F S, L.act x y ∈ Submodule.span F S := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y m => exact h y m
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add];exact Submodule.add_mem _ hy hz
  | smul t y _ hy => rw [Derivation.map_smul];exact Submodule.smul_mem _ t hy

lemma span_stable {S : Set K} (L : SigmaWeight.Bracket F K)
    (h : ∀ x∈S, ∀ y∈S, L.act x y ∈ Submodule.span F S) :
    stable L (Submodule.span F S) := by
  intro x hx
  apply span_right
  intro y hy
  rw [L.skew]
  exact Submodule.neg_mem _ (span_right L (h y hy) x hx)

#print axioms span_right
#print axioms span_stable
end
end SigmaJacobianPlane

/-! A finite-dimensional space remains finite-dimensional after taking its span over a larger field. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

theorem finite_span [FiniteDimensional F V] :
    FiniteDimensional H (Submodule.span H (algebraMap K E '' (V : Set K))) := by
  obtain ⟨S,hs,e⟩ := Submodule.fg_def.mp ((Submodule.fg_iff_finiteDimensional V).mpr inferInstance)
  let W := Submodule.span H (algebraMap K E '' S)
  have sub : Submodule.span H (algebraMap K E '' (V : Set K)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ V at hx
    rw [←e] at hx
    change algebraMap K E x ∈ W
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span ⟨x,h,rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ xw yw => rw [map_add]; exact W.add_mem xw yw
    | smul t x _ xw =>
      rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply F K E,
        IsScalarTower.algebraMap_apply F H E,←Algebra.smul_def]
      exact W.smul_mem _ xw
  have : FiniteDimensional H W := Module.Finite.span_of_finite H (hs.image _)
  exact Submodule.finiteDimensional_of_le sub

#print axioms finite_span
end
end SigmaJacobianPlane

/-! If the inverse of an element is integral over a subalgebra containing the element, the inverse already belongs to the subalgebra. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

lemma recover (A : Subalgebra F K) {x : K} (hx : x∈A) (nx : x≠0)
    (hi : IsIntegral A x⁻¹) : x⁻¹ ∈ A := by
  let C := integralClosure A K
  let u : A := ⟨x,hx⟩
  let v : C := ⟨x⁻¹,(mem_integralClosure_iff A K).mpr hi⟩
  have e : algebraMap A C u * v = 1 := Subtype.ext (mul_inv_cancel₀ nx)
  have it : (algebraMap A C).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have : IsLocalHom (algebraMap A C) :=
    it.isLocalHom (fun _ _ h => Subtype.ext (congrArg (fun t : C => (t : K)) h))
  have hu := isUnit_of_map_unit (algebraMap A C) u (isUnit_iff_exists_inv.mpr ⟨v,e⟩)
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  have eq : x * (y : K) = 1 := congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right eq]
  exact y.property

#print axioms recover
end
end SigmaJacobianPlane

/-! Inverting an original generator after an algebraic extension of constants gives an inverse in the original algebra. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

lemma descend [Algebra.IsAlgebraic F H] {x : K} {S : Set K} (hx : x∈S) (nx : x≠0)
    (hi : (algebraMap K E x)⁻¹ ∈
      Algebra.adjoin H (Submodule.span H (algebraMap K E '' S) : Set E)) :
    x⁻¹ ∈ Algebra.adjoin F S := by
  let A := Algebra.adjoin F S
  apply recover A (Algebra.subset_adjoin hx) nx
  have s : Submodule.span H (algebraMap K E '' S) ≤
      (Algebra.adjoin H (algebraMap K E '' S)).toSubmodule :=
    Submodule.span_le.mpr (fun _ h => Algebra.subset_adjoin h)
  have m := Algebra.adjoin_le (S := Algebra.adjoin H (algebraMap K E '' S))
    (s := (Submodule.span H (algebraMap K E '' S) : Set E)) (fun _ h => s h) hi
  apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K E) (algebraMap K E).injective).mp
  change IsIntegral A (algebraMap K E x⁻¹)
  rw [map_inv₀]
  generalize (algebraMap K E x)⁻¹ = t at m ⊢
  induction m using Algebra.adjoin_induction with
  | mem y h =>
    obtain ⟨z,hz,rfl⟩ := h
    have hz' : IsIntegral A z := isIntegral_algebraMap (x := (⟨z,Algebra.subset_adjoin hz⟩ : A))
    exact hz'.algebraMap
  | algebraMap u =>
    have hm : IsIntegral F (algebraMap H E u) :=
      (Algebra.IsAlgebraic.isAlgebraic u).isIntegral.algebraMap
    exact hm.tower_top
  | add _ _ _ _ h g => exact h.add g
  | mul _ _ _ _ h g => exact h.mul g

#print axioms descend
end
end SigmaJacobianPlane

/-! The square transition obstruction descends through a bracket-preserving field extension. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

theorem pull [Algebra.IsAlgebraic F H] [IsAlgClosed H] [CharZero H]
    [FiniteDimensional F V] (L : SigmaWeight.Bracket H E)
    (B : SigmaWeight.Bracket F K)
    (compat : ∀ x y : K, L.act (algebraMap K E x) (algebraMap K E y) =
      algebraMap K E (B.act x y))
    (l : stable B V)
    (vq : q∈V) (va : a∈V) (vr : r∈V) (vb : b∈V) (nr : r≠0) (nb : b≠0)
    (row : b*r^2+1=(a+1)*(q^2+q+1)) (pair : B.act q a = r) :
    r⁻¹ ∈ Algebra.adjoin F (V : Set K) ∨ b⁻¹ ∈ Algebra.adjoin F (V : Set K) := by
  let I := algebraMap K E
  let W := Submodule.span H (I '' (V : Set K))
  have : FiniteDimensional H W := finite_span
  have m (x : K) (hx : x∈V) : I x∈W := Submodule.subset_span ⟨x,hx,rfl⟩
  have s : stable L W := by
    apply span_stable
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [compat]
    exact m _ (l _ hx _ hy)
  have row' : I b*I r^2+1=(I a+1)*(I q^2+I q+1) := by
    simpa only [map_add,map_mul,map_pow,map_one] using congrArg I row
  have pair' : L.act (I q) (I a)=I r := (compat q a).trans (congrArg I pair)
  rcases SigmaSpectrum.transition s (m q vq) (m a va) (m r vr) (m b vb)
      ((map_ne_zero_iff I I.injective).mpr nr)
      ((map_ne_zero_iff I I.injective).mpr nb)
      row' pair' with h|h
  · exact Or.inl (descend vr nr h)
  exact Or.inr (descend vb nb h)

#print axioms pull
end
end SigmaJacobianPlane

/-! For a weighted Jacobian bracket it suffices that the field of constants have characteristic zero. -/

namespace SigmaJacobianPlane
noncomputable section
open scoped Classical
open SigmaWeight KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

theorem transition [CharZero F] [FiniteDimensional F V]
    (h : Function.Commute P Q) (l : stable (plane c h) V)
    (vq : q∈V) (va : a∈V) (vr : r∈V) (vb : b∈V) (nr : r≠0) (nb : b≠0)
    (row : b*r^2+1=(a+1)*(q^2+q+1))
    (pair : c * (P q * Q a - Q q * P a) = r) :
    r⁻¹ ∈ Algebra.adjoin F (V : Set K) ∨ b⁻¹ ∈ Algebra.adjoin F (V : Set K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let E := AlgebraicClosure K
  let H := algebraicClosure F E
  have : IsAlgClosed H := IsAlgClosure.isAlgClosed F
  obtain ⟨L,u⟩ := lift_plane E H c h
  exact pull L (plane c h) u l vq va vr vb nr nb row ((plane_act ..).trans pair)

#print axioms transition
end
end SigmaJacobianPlane
