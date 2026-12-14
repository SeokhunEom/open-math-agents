import SigmaGenericPairAll
import SigmaDenominatorsAll
import SigmaJacobianPlaneAll

/-! A finite-dimensional stable span would invert one large output. Regular functions exclude both possibilities. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

variable {q a r b : ℕ → ℕ}

abbrev Partial (l : Tendsto N u atTop) := Derivation (Base l) (U u) (U u)

def jac (P Q : Partial l) (c x y : U u) :=
  c * (P x * Q y - Q x * P y)

variable {P Q : Partial l} {w v s t : U u}

theorem obstruction (h : Function.Commute P Q)
    (S : Set (U u)) (reg : ∀ x∈S,x∈regular l)
    (dim : FiniteDimensional (Base l) (Submodule.span (Base l) S))
    (mw : w∈S) (mv : v∈S) (ms : s∈S) (mt : t∈S)
    (ns : s≠0) (nt : t≠0) (hs : s⁻¹∉regular l) (ht : t⁻¹∉regular l)
    (eq : t*s^2+1=(v+1)*(w^2+w+1)) (pairing : jac P Q s w v=s) :
    ∃ x∈S,∃ y∈S,jac P Q s x y∉S := by
  by_contra! all
  let V := Submodule.span (Base l) S
  have le : V≤(regular l).toSubmodule := Submodule.span_le.mpr (fun x hx => reg x hx)
  have sub : Algebra.adjoin (Base l) (V : Set (U u))≤ regular l :=
    Algebra.adjoin_le (fun _ i => le i)
  have act : SigmaWeight.stable (plane s h) V := by
    apply span_stable
    intro x hx y hy
    rw [plane_act]
    exact Submodule.subset_span (all x hx y hy)
  rcases transition h act (Submodule.subset_span mw) (Submodule.subset_span mv)
      (Submodule.subset_span ms) (Submodule.subset_span mt) ns nt eq pairing with a|a
  · exact hs (sub a)
  exact ht (sub a)

#print axioms obstruction
end
end SigmaBracketBound

/-! The commutator with a derivation killing the generating set shows that the algebraic closure is closed under differentiation. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

variable {q a r b : ℕ → ℕ}

theorem alg_deriv {E F : Type} [Field E] [Field F] [CharZero E] [Algebra F E]
    {A : Set E} (P : Derivation F E E) (a : ∀ t∈A,IsAlgebraic (IntermediateField.adjoin F A) (P t))
    {x : E} (h : IsAlgebraic (IntermediateField.adjoin F A) x) :
    IsAlgebraic (IntermediateField.adjoin F A) (P x) := by
  apply isAlgebraic_iff_deriv_zero.mpr
  intro d
  let L := d.restrictScalars F
  have z (y : E) (v : IsAlgebraic (IntermediateField.adjoin F A) y) : L y=0 :=
    deriv_zero_of_isAlgebraic d v
  have k (y : E) (hy : y∈A) : ⁅L,P⁆ y=0 := by
    have m : L y=0 := d.map_algebraMap ⟨y,IntermediateField.subset_adjoin F A hy⟩
    rw [Derivation.commutator_apply,m,map_zero,z _ (a _ hy),sub_zero]
  have u := deriv_zero_of_isAlgebraic_adjoin h k
  rw [Derivation.commutator_apply,z _ h,map_zero,sub_zero] at u
  exact u

#print axioms alg_deriv
end
end SigmaBracketBound

/-! Only finitely many elements of a generating set are needed for any one algebraic dependence. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

variable {q a r b : ℕ → ℕ}

open IntermediateField

lemma finite_mem {E F : Type} [Field E] [Field F] [CharZero E] [Algebra F E]
    {A : Set E} {x : E} (h : IsAlgebraic (adjoin F A) x) :
    ∃ T : Set E,T.Finite ∧ T ⊆ A ∧ IsAlgebraic (adjoin F T) x := by
  have t : D F E x ∈ dSpan F A := mem_dSpan.mpr (mem_acl.mpr h)
  obtain ⟨s,v,b,e⟩ := (Submodule.mem_span_image_iff_exists_fun E).mp t
  refine ⟨s,s.finite_toSet,v,mem_acl.mp (mem_dSpan.mp ?_)⟩
  rw [←e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (D_mem_dSpan i.property)

lemma base_iff {E F : Type} [Field E] [Field F] [Algebra F E]
    {A : Set E} {K : IntermediateField F E} {x : E} :
    IsAlgebraic (adjoin K A) x ↔ IsAlgebraic (adjoin F ((K : Set E) ∪ A)) x := by
  rw [←restrictScalars_adjoin]
  rfl

def baseField (l : Tendsto N u atTop) : IntermediateField ℚ (U u) :=
  (Base l).toIntermediateField (fun t => by
    rw [show algebraMap ℚ (U u) t=(t:U u) by simp]
    exact SubfieldClass.ratCast_mem (Base l) t)

#print axioms finite_mem
#print axioms base_iff
#print axioms baseField
end
end SigmaBracketBound

/-! A common finite set of constants works for the surface and for both partial derivatives. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u}

variable {q a r b : ℕ → ℕ}

variable {P Q : Partial l} {w v s t : U u}

variable {A : Set (U u)} {z : Bool → U u}
open IntermediateField

abbrev Surface (l : Tendsto N u atTop) (z : Bool → U u) :=
  adjoin (Base l) (Set.range z)

abbrev fieldAt (A : Set (U u)) := (adjoin ℚ A).acl

theorem presentation (a : IsAlgebraic (Surface l z) s) :
    ∃ A : Set (U u), A.Finite ∧ Set.range z ⊆ A ∧
      A ⊆ (Base l : Set (U u)) ∪ Set.range z ∧ s∈fieldAt A := by
  have h := (base_iff (K := baseField l) (A := Set.range z) (x := s)).mp a
  obtain ⟨T,f,i,m⟩ := finite_mem h
  refine ⟨T ∪ Set.range z,f.union (Set.finite_range z), Set.subset_union_right,
    Set.union_subset i Set.subset_union_right,?_⟩
  exact acl_mono (adjoin.mono ℚ _ _ Set.subset_union_left) (mem_acl.mpr m)

lemma within (a : A ⊆ (Base l : Set (U u)) ∪ Set.range z) (m : x∈fieldAt A) :
    IsAlgebraic (Surface l z) x := by
  apply (base_iff (K := baseField l) (A := Set.range z) (x := x)).mpr
  exact mem_acl.mp (acl_mono (adjoin.mono ℚ _ _ a) m)

lemma closed (a : A ⊆ (Base l : Set (U u)) ∪ Set.range z)
    (w : ∀ i,P (z i)=0 ∨ P (z i)=1) (m : x∈fieldAt A) :
    P x∈fieldAt A := by
  apply mem_acl.mpr
  have rt (q : ℚ) : P (algebraMap ℚ (U u) q)=0 :=
    P.map_algebraMap ⟨_,(baseField l).algebraMap_mem q⟩
  refine alg_deriv (raiseBase ℚ P rt) ?_ (mem_acl.mp m)
  intro y hy
  apply mem_acl.mp
  change P y ∈ fieldAt A
  rcases a hy with c | ⟨i,rfl⟩
  · have v : P y=0 := P.map_algebraMap ⟨y,c⟩
    rw [v]
    exact zero_mem _
  rcases w i with g|g
  · rw [g];exact zero_mem _
  rw [g];exact one_mem _

#print axioms presentation
#print axioms within
#print axioms closed
end
end SigmaBracketBound

/-! Ordinary coordinate partials preserve the chosen finite algebraic presentation. The second cofactor also belongs to it. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u}

variable {q a r b : ℕ → ℕ}

variable {P Q : Partial l} {w v s t : U u}

variable {A : Set (U u)} {z : Bool → U u}
open IntermediateField

def axes (P Q : Partial l) (z : Bool → U u) :=
  P (z true)=1 ∧ P (z false)=0 ∧ Q (z true)=0 ∧ Q (z false)=1

lemma axes.norm (a : axes P Q z) (s : U u) : jac P Q s (z true) (z false)=s := by
  simp only [jac,a.1,a.2.1,a.2.2.1,a.2.2.2,mul_one,zero_mul,sub_zero]

lemma axes.member (a : axes P Q z) (r : A ⊆ (Base l : Set (U u)) ∪ Set.range z)
    (ms : s∈fieldAt A) (mx : x∈fieldAt A) (my : y∈fieldAt A) :
    jac P Q s x y∈fieldAt A := by
  have hp (i) : P (z i)=0 ∨ P (z i)=1 := by
    cases i
    · exact Or.inl a.2.1
    exact Or.inr a.1
  have hq (i) : Q (z i)=0 ∨ Q (z i)=1 := by
    cases i
    · exact Or.inr a.2.2.2
    exact Or.inl a.2.2.1
  exact mul_mem ms (sub_mem (mul_mem (closed r hp mx) (closed r hq my))
    (mul_mem (closed r hq mx) (closed r hp my)))

lemma cofactor (m : w∈fieldAt A) (n : v∈fieldAt A) (f : s∈fieldAt A)
    (ns : s≠0) (e : t*s^2+1=(v+1)*(w^2+w+1)) : t∈fieldAt A := by
  have h : t=((v+1)*(w^2+w+1)-1)/s^2 := by
    rw [eq_div_iff (pow_ne_zero _ ns)]
    exact eq_sub_of_add_eq e
  rw [h]
  exact div_mem (sub_mem (mul_mem (add_mem n (one_mem _))
    (add_mem (add_mem (pow_mem m _) m) (one_mem _))) (one_mem _)) (pow_mem f _)

#print axioms axes.norm
#print axioms axes.member
#print axioms cofactor
end
end SigmaBracketBound

/-! The square transition forces a failure of the normalized Jacobian bound on two light algebraic functions. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u}

variable {q a r b : ℕ → ℕ}

variable {P Q : Partial l} {w v s t : U u}

variable {A : Set (U u)} {z : Bool → U u}
open IntermediateField

def Light (l : Tendsto N u atTop) (y : U u) := y∈regular l ∧ fits u N y

def Test (l : Tendsto N u atTop) (z : Bool → U u) (y : U u) :=
  IsAlgebraic (Surface l z) y ∧ Light l y

theorem escape (ai : Generic l 100 z) (a : axes P Q z) (h : Function.Commute P Q)
    (mw : Light l (z true)) (mv : Light l (z false)) (ms : Light l s) (mt : Light l t)
    (ns : s≠0) (nt : t≠0) (hs : s⁻¹∉regular l) (ht : t⁻¹∉regular l)
    (eq : t*s^2+1=(z false+1)*((z true)^2+z true+1))
    (alg : IsAlgebraic (Surface l z) s) :
    ∃ x y,Test l z x ∧ Test l z y ∧ ¬Light l (jac P Q s x y) := by
  obtain ⟨A,f,p,i,j⟩ := presentation alg
  let S := {x | x∈fieldAt A ∧ Light l x}
  have dim : FiniteDimensional (Base l) (Submodule.span (Base l) S) :=
    SigmaDenominators.span ai S A f (fun _ m => mem_acl.mp m.1)
      (fun _ m => within i m.1) (fun _ m => m.2.1) (fun _ m => m.2.2)
  have d (v) : z v∈fieldAt A :=
    le_acl _ (subset_adjoin ℚ A (p ⟨v,rfl⟩))
  have e := cofactor (d true) (d false) j ns eq
  obtain ⟨x,hx,y,hy,out⟩ := obstruction h S (fun _ k => k.2.1) dim
    ⟨d true,mw⟩ ⟨d false,mv⟩ ⟨j,ms⟩ ⟨e,mt⟩ ns nt hs ht eq (a.norm _)
  exact ⟨x,y,⟨within i hx.1,hx.2⟩,⟨within i hy.1,hy.2⟩,
    fun w => out ⟨a.member i j hx.1 hy.1,w⟩⟩

#print axioms escape
end
end SigmaBracketBound

/-! Extend the two independent coordinates to a transcendence basis and choose commuting coordinate partials. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u}

variable {q a r b : ℕ → ℕ}

variable {P Q : Partial l} {w v s t : U u}

variable {A : Set (U u)} {z : Bool → U u}
open IntermediateField

theorem axes_exist (a : AlgebraicIndependent (Base l) z) :
    ∃ P Q : Partial l, axes P Q z ∧ Function.Commute P Q := by
  obtain ⟨S,i,f⟩ := exists_isTranscendenceBasis_superset a.to_subtype_range
  let k (b : Bool) : S := ⟨z b,i ⟨b,rfl⟩⟩
  let e (b : Bool) (s : S) := if s.val=z b then (1:U u) else 0
  obtain ⟨P,p⟩ := exists_derivation f.1 (e true)
  obtain ⟨Q,q⟩ := exists_derivation f.1 (e false)
  refine ⟨P,Q,?_,?_⟩
  · have ne := a.injective.ne (by decide : true≠false)
    exact ⟨(p (k true)).trans (ite_eq_left rfl),(p (k false)).trans (ite_eq_right ne.symm),
      (q (k true)).trans (ite_eq_right ne),(q (k false)).trans (ite_eq_left rfl)⟩
  have u1 : ⁅P,Q⁆=0 := by
    apply deriv_ext f
    intro s
    rw [Derivation.commutator_apply,p,q]
    unfold e
    split_ifs <;> simp
  intro x
  apply sub_eq_zero.mp
  rw [←Derivation.commutator_apply,u1]
  rfl

lemma original (ai : Generic l 100 z) : AlgebraicIndependent (Base l) z := by
  have k : Short 100 u N (fun _ => ()) := by
    refine ⟨fun _ => {()},?_,by simp⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using hn
  exact (ai _ k).restrictScalars (algebraMap (Base l) (lookup l (fun _ => ()))).injective

#print axioms axes_exist
#print axioms original
end
end SigmaBracketBound

/-! Both coordinate derivatives and the escaping determinant are independent of all auxiliary choices off the algebraic surface. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u}

variable {q a r b : ℕ → ℕ}

variable {P Q : Partial l} {w v s t : U u}

variable {A : Set (U u)} {z : Bool → U u}
open IntermediateField

lemma agree {P' : Partial l} (a : ∀ i,P (z i)=P' (z i))
    (g : IsAlgebraic (Surface l z) x) : P x=P' x := by
  apply deriv_eq_of_isAlgebraic_adjoin (s := Set.range z) g
  rintro _ ⟨i,rfl⟩
  exact a i

lemma axes.compare {P' Q' : Partial l} (a : axes P Q z) (a' : axes P' Q' z)
    (gx : IsAlgebraic (Surface l z) x) (gy : IsAlgebraic (Surface l z) y) :
    jac P Q s x y=jac P' Q' s x y := by
  have p : ∀ i,P (z i)=P' (z i) := by
    intro i
    cases i
    · exact a.2.1.trans a'.2.1.symm
    exact a.1.trans a'.1.symm
  have q : ∀ i,Q (z i)=Q' (z i) := by
    intro i
    cases i
    · exact a.2.2.2.trans a'.2.2.2.symm
    exact a.2.2.1.trans a'.2.2.1.symm
  rw [jac,jac,agree p gx,agree p gy,agree q gx,agree q gy]

def Obstruction (l : Tendsto N u atTop) (z : Bool → U u) (s : U u) :=
  (∃ P Q : Partial l,axes P Q z) ∧
  ∃ x y,Test l z x ∧ Test l z y ∧ ∀ P Q : Partial l,axes P Q z → ¬Light l (jac P Q s x y)

#print axioms agree
#print axioms axes.compare
end
end SigmaBracketBound

/-! Pass an actual integer transition and bounds at the given scale to the ultrafield. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u}

variable {q a r b : ℕ → ℕ}

variable {P Q : Partial l} {w v s t : U u}

variable {A : Set (U u)} {z : Bool → U u}
open IntermediateField

open SigmaThreeMin (Step)

lemma step (e : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)) :
    variableAt u b * variableAt u r ^ 2 + 1 =
      (variableAt u a+1)*(variableAt u q ^ 2+variableAt u q+1) := by
  suffices t : variableAt u b * variableAt u r ^ 2 + 1 -
      (variableAt u a+1)*(variableAt u q ^ 2+variableAt u q+1)=0 from sub_eq_zero.mp t
  let f (x : ℕ → ℕ) : ℕ → ℚ := fun i => (x i:ℚ)
  have h : liftQ u (f b * (f r)^2 + 1 - (f a+1)*((f q)^2+f q+1))=0 := by
    apply mk_eq_zero.mpr
    filter_upwards [e] with i hi
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.one_apply,f,sub_eq_zero]
    exact_mod_cast (show b i*r i^2+1=(a i+1)*(q i^2+q i+1) from hi.eq)
  simp only [map_sub,map_add,map_mul,map_pow,map_one] at h
  exact h

lemma light_bound (l : Tendsto N u atTop) {C : ℕ} (p : 0< C)
    (h : ∀ᶠ i in u,N i< q i ∧ q i≤ C*N i) :
    Light l (variableAt u q) := by
  refine ⟨nat_mem l q,nat_fits l (h.mono fun _ hi => Nat.zero_lt_of_lt hi.1)
    (show 0<(C:ℝ) by exact_mod_cast p) ?_⟩
  filter_upwards [h] with i hi
  exact_mod_cast hi.2

lemma cubic_bound {m C x : ℕ} (p : 0< m) (g : C^3≤ m) (h : x≤ C*m) :
    x^3≤ m^5 := by
  apply (Nat.pow_le_pow_left h 3).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ g).trans
    (by rw [←pow_succ'];exact Nat.pow_le_pow_right p (by decide))

#print axioms step
#print axioms light_bound
#print axioms cubic_bound
end
end SigmaBracketBound

/-! The first three variables on diffuse balanced two-step chains are independent, or two algebraic functions violate a normalized Jacobian bound. -/

namespace SigmaBracketBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaDenominators SigmaGenericPair SigmaJacobianPlane
open KaehlerDifferential
open OAI.NumberTheory.Transcendence.FieldDerivation

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u}

variable {q a r b : ℕ → ℕ}

variable {P Q : Partial l} {w v s t : U u}

variable {A : Set (U u)} {z : Bool → U u}
open IntermediateField

open SigmaThreeMin (Step)

structure Window (C m q a r b : ℕ) : Prop where
  edge : Step m q a r b
  next : ∃ z t, Step m r b z t
  away : ¬3 ∣ r
  upper : q≤ C*m ∧ a≤ C*m ∧ r≤ C*m ∧ b≤ C*m

theorem alternative (l : Tendsto N u atTop) {C : ℕ} (cp : 0< C)
    (d : Diffuse u N q a) (h : ∀ᶠ i in u, Window C (N i) (q i) (a i) (r i) (b i)) :
    AlgebraicIndependent (Base l) (pair u q a) ∧
    (Transcendental (Surface l (pair u q a)) (variableAt u r) ∨
      Obstruction l (pair u q a) (variableAt u r)) := by
  have w : ∀ᶠ i in u,SigmaGenericPair.Balanced (N i) (q i,a i) := by
    filter_upwards [h,l.eventually (eventually_ge_atTop (C^3))] with i e g
    have m := e.edge.src.scale
    obtain ⟨v,y,hv⟩ := e.next
    exact ⟨cubic_bound m g e.upper.1,cubic_bound m g e.upper.2.1,
      r i,b i,v,y,e.edge,hv,e.away⟩
  have ai : Generic l 100 (pair u q a) := generic l d w
  have li := original ai
  refine ⟨li,or_iff_not_imp_left.mpr fun n => ?_⟩
  have alg : IsAlgebraic (Surface l (pair u q a)) (variableAt u r) := not_not.mp n
  obtain ⟨P,Q,j,m⟩ := axes_exist li
  have xq := light_bound l cp (q := q) (h.mono fun i e => ⟨e.edge.src.lq,e.upper.1⟩)
  have xa := light_bound l cp (q := a) (h.mono fun i e => ⟨e.edge.src.la,e.upper.2.1⟩)
  have xr := light_bound l cp (q := r) (h.mono fun i e => ⟨e.edge.dst.lq,e.upper.2.2.1⟩)
  have xb := light_bound l cp (q := b) (h.mono fun i e => ⟨e.edge.dst.la,e.upper.2.2.2⟩)
  have rr := large (x := r) l (h.mono fun i e => e.edge.dst.lq.le)
  have rb := large (x := b) l (h.mono fun i e => e.edge.dst.la.le)
  have v := step (h.mono fun i e => e.edge)
  obtain ⟨x,y,hx,hy,ex⟩ := escape ai j m xq xa xr xb rr.1 rb.1 rr.2 rb.2 v alg
  refine ⟨⟨P,Q,j⟩,x,y,hx,hy,fun R S e => ?_⟩
  rw [e.compare j hx.1 hy.1]
  exact ex

#print axioms alternative
end
end SigmaBracketBound
