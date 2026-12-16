import SigmaVolumeTestAll

/-! Ordinary and logarithmic determinants in arbitrary coordinates on a characteristic-zero field. -/

namespace SigmaVolumeModel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators

variable {I J K E : Type} [Fintype I] [Field K] [CharZero K] [Field E] [CharZero E]
variable {x : I → E} {d : I → Derivation ℚ E E} {f : I → E}

def Hull (x : I → E) := (adjoin ℚ (Set.range x)).acl

structure Coordinates (x : I → E) (d : I → Derivation ℚ E E) : Prop where
  ai : AlgebraicIndependent ℚ x
  dual : ∀ i j,d i (x j)=if i=j then 1 else 0

omit [Fintype I] in
lemma coordinates (h : AlgebraicIndependent ℚ x) : ∃ d,Coordinates x d := by
  choose d hd using fun i : I => algebraicIndependent_iff_deriv.mp h (fun j => if i=j then 1 else 0)
  exact ⟨d,h,hd⟩

omit [Fintype I] in
lemma axis (x : I → E) (i : I) : x i∈Hull x :=
  le_acl _ (subset_adjoin ℚ _ ⟨i,rfl⟩)

def ordinary (d : I → Derivation ℚ E E) (f : I → E) :=
  (Matrix.of fun i j => d i (f j)).det

def logdet (d : I → Derivation ℚ E E) (f : I → E) :=
  ordinary d f / ∏ j,f j

theorem nonzero (h : ordinary d f≠0) (j : I) : f j≠0 := by
  intro e
  apply h
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  simp [e]

theorem logged : logdet d f≠0 ↔ ordinary d f≠0 := by
  refine ⟨fun h n => h (by rw [logdet,n,zero_div]),fun h => ?_⟩
  exact div_ne_zero h (prod_ne_zero_iff.mpr fun i _ => nonzero h i)

lemma unlog : logdet d f * (∏ j,f j)=ordinary d f := by
  by_cases h : ordinary d f=0
  · rw [logdet,h,zero_div,zero_mul]
  exact div_mul_cancel₀ _ (prod_ne_zero_iff.mpr fun i _ => nonzero h i)

lemma Coordinates.self (h : Coordinates x d) : ordinary d x=1 := by
  have e : Matrix.of (fun i j => d i (x j))=(1:Matrix I I E) := by
    ext i j
    simp [Matrix.one_apply,h.dual]
  rw [ordinary,e,Matrix.det_one]

#print axioms coordinates
#print axioms axis
#print axioms nonzero
#print axioms logged
#print axioms unlog
#print axioms Coordinates.self
end
end SigmaVolumeModel

/-! Independent variables in the model and their dual derivations in the ambient field. -/

namespace SigmaVolumeModel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators

variable {I J K E : Type} [Fintype I] [Field K] [CharZero K] [Field E] [CharZero E]
variable {x : I → E} {d : I → Derivation ℚ E E} {f : I → E}

variable {e : I → K} {φ : K →+* E}

omit [Fintype I] in
lemma reflects (φ : K →+* E) {y : K} :
    φ y∈Hull (φ ∘ e) ↔ y∈Hull e := by
  rw [Hull,Hull,←map_mem_acl φ.toRatAlgHom,adjoin_map,Set.range_comp]
  rfl

omit [Fintype I] in
lemma basis {z : K} {p : J → K} (f : K →+* E) (one : f z=1)
    (h : AlgebraicIndependent ℚ (f ∘ e))
    (hp : ∀ j,f (p j)∈Hull (f ∘ e))
    (all : adjoin ℚ (insert z (Set.range (Sum.elim e p)))=⊤) :
    IsTranscendenceBasis ℚ e := by
  refine IntermediateField.tb_iff.mpr ⟨AlgebraicIndependent.of_comp f.toRatAlgHom h,top_unique ?_⟩
  rw [←all]
  apply adjoin_le_iff.mpr
  rintro w (rfl|⟨j,rfl⟩)
  · rw [show w=1 from f.injective (one.trans (map_one f).symm)]
    exact one_mem _
  rcases j with j|j
  · exact axis e j
  exact (reflects f).mp (hp j)

omit [Fintype I] in
theorem Coordinates.transport (h : Coordinates (φ ∘ e) d) (t : IsTranscendenceBasis ℚ e)
    (i : I) (y : K) :
    φ ((kaehlerBasis t).coord i (D ℚ K y))=d i (φ y) := by
  let δ := ((kaehlerBasis t).coord i).compDer (D ℚ K)
  obtain ⟨D',b⟩ := SigmaSharedFrame.extend φ δ
  change φ (δ y)=_
  rw [←b]
  have m : y∈Hull e := by
    rw [Hull,(IntermediateField.tb_iff.mp t).2]
    exact mem_top
  apply deriv_eq_of_isAlgebraic_adjoin (s:=Set.range (φ ∘ e))
    (mem_acl.mp ((reflects φ).mpr m))
  rintro _ ⟨j,rfl⟩
  rw [h.dual,Function.comp_apply,b]
  change φ ((kaehlerBasis t).coord i (D ℚ K (e j)))=_
  rw [←kaehlerBasis_apply t]
  simp only [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases r : i=j <;> simp [r,eq_comm]

#print axioms reflects
#print axioms basis
#print axioms Coordinates.transport
end
end SigmaVolumeModel

/-! Compute the images of logarithmic determinants and check the model height hypothesis. -/

namespace SigmaVolumeModel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators

variable {I J K E : Type} [Fintype I] [Field K] [CharZero K] [Field E] [CharZero E]
variable {x : I → E} {d : I → Derivation ℚ E E} {f : I → E}

variable {e : I → K} {φ : K →+* E}

lemma Coordinates.logarithmic (h : Coordinates (φ ∘ e) d) (t : IsTranscendenceBasis ℚ e)
    (y : I → K) :
    φ ((kaehlerBasis t).det (fun j => dlog ℚ (y j)))=logdet d (φ ∘ y) := by
  let a := Matrix.of (fun i j => d i (φ (y j)))
  let s := fun j => (φ (y j))⁻¹
  let b := kaehlerBasis t
  have m : φ.mapMatrix (b.toMatrix (fun j => dlog ℚ (y j)))=
      Matrix.of (fun i j => s j * a i j) := by
    ext i j
    change φ (b.toMatrix (fun j => dlog ℚ (y j)) i j)=s j*d i (φ (y j))
    rw [Basis.toMatrix_apply,←Basis.coord_apply,dlog,map_smul,smul_eq_mul,map_mul,map_inv₀]
    exact congrArg (s j * ·) (h.transport t i (y j))
  rw [Basis.det_apply,RingHom.map_det,m,Matrix.det_mul_row,logdet,div_eq_mul_inv,mul_comm]
  simp only [s,prod_inv_distrib,Function.comp_apply]
  rfl

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

omit [Fintype I] in
lemma bounded (l : Tendsto H u atTop) {a : I → U u} {z : U u}
    (b : ∀ i,a i∈small l) (p : z∈Hull a) : z∈small l := by
  have m : (adjoin ℚ (Set.range a)).toSubfield ≤ small l := by
    apply adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      exact SubfieldClass.ratCast_mem _ r
    rintro _ ⟨i,rfl⟩
    exact b i
  obtain ⟨P,hP,r⟩ := mem_acl.mp p
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at r
  exact SigmaVojta.closed l (algebraMap (adjoin ℚ (Set.range a)) (U u)) (fun x => m x.property) P hP r

#print axioms Coordinates.logarithmic
#print axioms bounded
end
end SigmaVolumeModel

/-! Pick a finitely generated model containing all the charts and apply the relative Jacobian bound. -/

namespace SigmaVolumeModel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators

variable {I J : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x : I → U u} {d : I → Derivation ℚ (U u) (U u)} {F : J → I → U u}
variable {g : U u} {C : ℝ} {f : I → U u}

theorem Coordinates.budget [Finite J] [Nonempty J] {H : ℕ → ℝ}
    (h : Coordinates x d) (m : Tendsto H u atTop)
    (b : ∀ i,x i∈small m) (p : ∀ j i,F j i∈Hull x)
    (n : ∀ j,ordinary d (F j)≠0) :
    Budget u H F (fun j => logdet d (F j)) := by
  let := Fintype.ofFinite J
  let a := Sum.elim x (fun j : J × I => F j.1 j.2)
  have sm : ∀ j,a j∈small m := by
    rintro (i|⟨j,i⟩)
    · exact b i
    exact bounded m b (p j i)
  obtain ⟨K,_,_,_,φ,z,w,hz,hw,q,s⟩ := makeModel m 1 a (one_mem _) sm
  let e := fun i => w (.inl i)
  let y := fun j i => w (.inr (j,i))
  have he : φ ∘ e=x := funext fun i => hw (.inl i)
  have hy (j) : φ ∘ y j=F j := funext fun i => hw (.inr (j,i))
  have c : Coordinates (φ ∘ e) d := he.symm ▸ h
  have r : IsTranscendenceBasis ℚ e := by
    apply basis (p:=fun j : J × I => w (.inr j)) φ hz c.ai
    · rintro ⟨j,i⟩
      rw [he,hw]
      exact p j i
    rw [show Sum.elim e (fun j => w (.inr j))=w by funext i;cases i <;> rfl]
    exact s
  apply SigmaVolumeTest.budget q (kaehlerBasis r) y
    (fun j i => congrFun (hy j) i) _ (fun j => nonzero (n j)) (fun j => logged.mpr (n j))
  intro j
  rw [c.logarithmic r,hy]

def Covered (l : Tendsto N u atTop) (x : I → U u) (d : I → Derivation ℚ (U u) (U u))
    (g : U u) :=
  Coordinates x d ∧ (∀ i,x i∈small (rate_top l)) ∧ g≠0 ∧
    ∃ (J : Type) (_ : Finite J) (F : J → I → U u) (C : ℕ → ℝ),Loss u (rate N) C ∧
      (∀ j i,F j i∈Hull x) ∧ (∀ j,ordinary d (F j)≠0) ∧ Paid C g F (fun j => logdet d (F j))

#print axioms Coordinates.budget
end
end SigmaVolumeModel

/-! Add an arbitrary algebraic test to the family of local charts. -/

namespace SigmaVolumeModel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators

variable {I J : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x : I → U u} {d : I → Derivation ℚ (U u) (U u)} {F : J → I → U u}
variable {g : U u} {C : ℝ} {f : I → U u}

lemma Covered.fine (h : Covered l x d g) (p : ∀ i,f i∈Hull x)
    (n : ordinary d f≠0) : Fine u (rate N) f (g*ordinary d f) := by
  obtain ⟨c,s,ng,J,t,F,C,cp,e,r,v⟩ := h
  let W : Option J → I → U u := fun j => j.elim f F
  have pw : ∀ j i,W j i∈Hull x := by
    rintro (_|j) i
    · exact p i
    exact e j i
  have nw : ∀ j,ordinary d (W j)≠0 := by
    rintro (_|j)
    · exact n
    exact r j
  have a : Paid C g W (fun j => logdet d (W j)) := by
    filter_upwards [v] with k hk
    intro v
    obtain ⟨j,hj⟩ := hk v
    exact ⟨some j,hj⟩
  have b := c.budget (rate_top l) s pw nw
  apply Budget.fine (rate_top l) b a cp ng (fun j => nonzero (nw j))
    (fun j => logged.mpr (nw j)) none
  change g*ordinary d f=g*logdet d f*∏ i,f i
  rw [mul_assoc,unlog]

lemma zero_grade (l : Tendsto N u atTop) (m : ℕ) : Grade l 0 m := by
  refine ⟨zero_mem _,?_⟩
  have h : (0:U u)∈Base l := zero_mem _
  apply (mem_little.mp h).mono
  filter_upwards [(rate_top l).eventually (eventually_ge_atTop 0)] with i hi
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hi)

theorem Covered.whole (h : Covered l x d g) (p : ∀ i,f i∈Hull x)
    (s : ∀ i,f i∈regular l) : g*ordinary d f∈regular l := by
  by_cases n : ordinary d f=0
  · rw [n,mul_zero]
    exact zero_mem _
  exact (h.fine p n).whole s

theorem Covered.grade {w : I → ℕ} (h : Covered l x d g) (p : ∀ i,f i∈Hull x)
    (s : ∀ i,Grade l (f i) (w i)) : Grade l (g*ordinary d f) (∑ i,w i) := by
  by_cases n : ordinary d f=0
  · rw [n,mul_zero]
    exact zero_grade l _
  exact (h.fine p n).grade s

#print axioms Covered.fine
#print axioms zero_grade
#print axioms Covered.whole
#print axioms Covered.grade
end
end SigmaVolumeModel
