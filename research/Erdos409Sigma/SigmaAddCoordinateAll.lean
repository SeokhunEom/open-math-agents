import SigmaFourRelationAll

/-! Compose a family of local charts with the charts of one independent coordinate. -/

namespace SigmaAddCoordinate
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
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaRelativeBudget

variable {I J T : Type} [Fintype I] [Finite J] [Finite T] {u : Ultrafilter ℕ}
variable {N : ℕ → ℕ} {l : Tendsto N u atTop} {C L : ℝ}
variable {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {w : I ⊕ Unit → Derivation ℚ (U u) (U u)}
variable {F : J → I → U u} {D : J → U u} {z s : T → U u} {g r y : U u}
variable {δ : Derivation ℚ (U u) (U u)}

omit [Fintype I] [Finite J] [Finite T] in
lemma combine {a : J → I → ℚ} {b : J → ℚ} {f h : T → ℚ} {g r : ℚ}
    (p : Covers C g a b) (q : Covers L r (fun j (_ : Unit) => f j) h)
    (ng : g≠0) (nr : r≠0) (nb : ∀ j,b j≠0) (nh : ∀ t,h t≠0) :
    Covers (C+L) (g*r) (fun j : J × T => extend (a j.1) (f j.2))
      (fun j => b j.1*h j.2) := by
  intro v
  obtain ⟨j,k⟩ := p v
  obtain ⟨t,w⟩ := q v
  refine ⟨(j,t),?_⟩
  have e : arch v (C+L)=arch v C+arch v L := by
    cases v with
    | inf i => simp only [arch_eq (v:=Place.inf i) rfl]
    | fin i =>
      simp only [arch_eq_zero (v:=Place.fin i) (by intro e;cases e),add_zero]
  rw [e,show g*r*(b j*h t)=g*b j*(r*h t) by ring,map_mul,
    Real.log_mul (v.abv.pos (mul_ne_zero ng (nb j))).ne' (v.abv.pos (mul_ne_zero nr (nh t))).ne']
  change -arch v L≤ log (v.abv (r*h t))-fee (f t) v at w
  linarith only [k,w,SigmaRelativeBudget.split (a j) (f t) v]

omit [Fintype I] in
theorem product {C L : ℕ → ℝ} (p : Paid C g F D) (q : Paid L r (fun t (_ : Unit) => z t) s)
    (ng : g≠0) (nr : r≠0) (nb : ∀ j,D j≠0) (nh : ∀ t,s t≠0) :
    Paid (C+L) (g*r) (fun j : J × T => extend (F j.1) (z j.2))
      (fun j => D j.1*s j.2) := by
  have e := eventually_all.mpr fun j => eventually_all.mpr fun t => rep_mul (D j) (s t)
  filter_upwards [p,q,e,away ng,away nr,rep_mul g r,eventually_all.mpr (fun j => away (nb j)),
    eventually_all.mpr (fun j => away (nh j))] with i a b m c d t u v
  have y (j : J × T) :
      (fun k => (extend (F j.1) (z j.2) k).rep i)=
      extend (fun k => (F j.1 k).rep i) ((z j.2).rep i) := by
    funext k
    cases k <;> rfl
  simp only [t,m]
  rw [funext y]
  exact combine a b c d u v

#print axioms combine
#print axioms product
end
end SigmaAddCoordinate

/-! Extend a saturated set of coordinates by one more independent variable. -/

namespace SigmaAddCoordinate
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
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaRelativeBudget

variable {I J T : Type} [Fintype I] [Finite J] [Finite T] {u : Ultrafilter ℕ}
variable {N : ℕ → ℕ} {l : Tendsto N u atTop} {C L : ℝ}
variable {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {w : I ⊕ Unit → Derivation ℚ (U u) (U u)}
variable {F : J → I → U u} {D : J → U u} {z s : T → U u} {g r y : U u}
variable {δ : Derivation ℚ (U u) (U u)}

theorem stack {L : ℕ → ℝ} (h : Covered l x d g) (cp : Loss u (rate N) L) (p : y∈small (rate_top l))
    (k : Coordinates (extend x y) w) (a : Fiber x y δ) (nr : r≠0)
    (hz : ∀ t,z t∈Hull (extend x y)) (nz : ∀ t,δ (z t)≠0)
    (m : Paid L r (fun t (_ : Unit) => z t) (fun t => δ (z t)/z t)) :
    Covered l (extend x y) w (g*r) := by
  obtain ⟨c,b,ng,J,t,F,C,qc,q,v,e⟩ := h
  have sm : ∀ i,extend x y i∈small (rate_top l) := by
    rintro (i|i)
    · exact b i
    exact p
  have u (i) : z i≠0 := fun i' => nz i (by rw [i',map_zero])
  let f := fun j : J × T => extend (F j.1) (z j.2)
  have hf : ∀ j i,f j i∈Hull (extend x y) := by
    rintro j (i|i)
    · exact inc (q _ i)
    exact hz _
  have nf (j) : ordinary w (f j)≠0 := by
    rw [show f j=extend (F j.1) (z j.2) by rfl,block c k a (q _) (hz _)]
    exact mul_ne_zero (v _) (nz _)
  refine ⟨k,sm,mul_ne_zero ng nr,J × T,inferInstance,f,C+L,qc.add cp,hf,nf,?_⟩
  have r' (j) : logdet w (f j)=logdet d (F j.1)*(δ (z j.2)/z j.2) :=
    factor c k a (q _) (hz _)
  have pv := product (F:=F) (D:=fun j => logdet d (F j)) (z:=z) (s:=fun t => δ (z t)/z t)
    e m ng nr (fun j => logged.mpr (v j)) (fun i => div_ne_zero (nz i) (u i))
  exact (congrArg (Paid (C+L) (g*r) f) (funext r')).mpr pv

#print axioms stack
end
end SigmaAddCoordinate

/-! A single new input can use either its own logarithm or the logarithm of the next state. -/

namespace SigmaAddCoordinate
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
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaRelativeBudget

variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a r b s : ℕ → ℕ} {C : ℕ} {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {δ : Derivation ℚ (U u) (U u)} {g : U u}
open SigmaTripleCharts
open SigmaGenericPair (variableAt)

def choices {E : Type} (a p : E) (t : Bool) := if t then p else a

structure Row (C a r b s : ℕ) : Prop where
  ap : 0< a
  rp : 0< r
  bp : 0< b
  sp : 0< s
  cop : r.Coprime s
  upper : a≤ C*r

def multiplier (a r b s : ℕ) (t : Bool) : ℚ :=
  if t then (r:ℚ)*(s/((b:ℚ)*r^2)) else (r:ℚ)/a

theorem price {a r b s : ℕ} (p : 0< C) (h : Row C a r b s) :
    Pays (log C) (fun t (_ : Unit) => choices (a:ℚ) ((b:ℚ)*r^2) t) (multiplier a r b s) := by
  intro v
  cases v with
  | fin v =>
    simp only [arch_eq_zero (v:=Place.fin v) (by intro e;cases e),neg_zero]
    by_cases e : v.abv (r:ℚ)=1
    · exact ⟨false,SigmaExcess.initial v h.ap e⟩
    exact ⟨true,SigmaExcess.square v h.rp h.bp h.sp h.cop e⟩
  | inf v =>
    refine ⟨false,infinite (x:=(r:ℚ)/a) (by exact_mod_cast p) ?_ v _⟩
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,←mul_div_assoc,
      le_div_iff₀ (by exact_mod_cast h.ap : 0<(a:ℝ)),one_mul]
    exact_mod_cast h.upper

#print axioms price
end
end SigmaAddCoordinate

/-! The multiplier is the next square base when the derivative of the state is a positive coprime integer. -/

namespace SigmaAddCoordinate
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
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaRelativeBudget

variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a r b s : ℕ → ℕ} {C : ℕ} {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {δ : Derivation ℚ (U u) (U u)} {g : U u}
open SigmaTripleCharts
open SigmaGenericPair (variableAt)

abbrev terms (u : Ultrafilter ℕ) (a r b : ℕ → ℕ) :=
  choices (variableAt u a) (variableAt u b*variableAt u r^2)

theorem chart {C : ℕ → ℕ} (p : ∀ i, 0< C i) (h : ∀ᶠ i in u,Row (C i) (a i) (r i) (b i) (s i))
    (ea : δ (variableAt u a)=1) (ep : δ (variableAt u b*variableAt u r^2)=variableAt u s) :
    (∀ j,δ (terms u a r b j)≠0) ∧ Paid (fun i => log (C i)) (variableAt u r)
      (fun j (_ : Unit) => terms u a r b j) (fun j => δ (terms u a r b j)/terms u a r b j) := by
  have nz : variableAt u s≠0 := by
    apply mk_ne_zero.mpr
    filter_upwards [h] with i hi
    exact_mod_cast hi.sp.ne'
  constructor
  · rintro (_|_)
    · exact ne_of_eq_of_ne ea one_ne_zero
    exact ne_of_eq_of_ne ep nz
  apply paid (f:=fun i j (_ : Unit) => choices (a i:ℚ) ((b i:ℚ)*(r i:ℚ)^2) j)
    (y:=fun i => multiplier (a i) (r i) (b i) (s i)) _ _ (h.mono fun i v => price (p i) v)
  · rintro (_|_) _
    · rfl
    change liftQ u (castSeq b*castSeq r^2)=variableAt u b*variableAt u r^2
    rw [map_mul,map_pow]
    rfl
  have div (f g : ℕ → ℚ) : liftQ u (f/g)=liftQ u f/liftQ u g := mk_div f g
  rintro (_|_)
  · change liftQ u (castSeq r/castSeq a)=variableAt u r*(δ (variableAt u a)/variableAt u a)
    rw [div,ea,mul_one_div]
    rfl
  change liftQ u (castSeq r*(castSeq s/(castSeq b*castSeq r^2)))=
    variableAt u r*(δ (variableAt u b*variableAt u r^2)/(variableAt u b*variableAt u r^2))
  rw [map_mul,div,map_mul,map_pow,ep]
  rfl

#print axioms chart
end
end SigmaAddCoordinate

/-! Adjoin the independent input to a covered tuple. Recover its square divisor in the extended algebraic closure. -/

namespace SigmaAddCoordinate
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
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaRelativeBudget

variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a r b s : ℕ → ℕ} {C : ℕ} {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {δ : Derivation ℚ (U u) (U u)} {g : U u}
open SigmaTripleCharts
open SigmaGenericPair (variableAt)

theorem arm {v f C : ℕ → ℕ}
    (h : Covered l x d g) (p : SigmaEnvelope.Slow C)
    (t : ∀ᶠ i in u,Row (C (N i)) (a i) (r i) (b i) (s i))
    (step : ∀ᶠ i in u,SigmaThreeMin.Step (N i) (r i) (b i) (v i) (f i) ∧ r i≠b i ∧ r i≤ C (N i)*N i)
    (ha : Grade l (variableAt u a) 1) (n : variableAt u a∉Hull x)
    (bse : variableAt u b*variableAt u r^2∈Hull (extend x (variableAt u a)))
    (k : Fiber x (variableAt u a) δ)
    (ep : δ (variableAt u b*variableAt u r^2)=variableAt u s) :
    (variableAt u r∈Hull (extend x (variableAt u a)) ∧
      variableAt u b∈Hull (extend x (variableAt u a))) ∧
    Control l (Hull (extend x (variableAt u a))) δ (variableAt u r) := by
  obtain ⟨w,hw⟩ := coordinates (grows h.1.ai n)
  have m := grade_small ha
  have nr : variableAt u r≠0 := (large (x:=r) l (step.mono fun _ i => i.1.src.lq.le)).1
  have q : Loss u (rate N) (fun i => log (C (N i))) :=
    ⟨fun i => Real.log_nonneg (p.unit _),p.cheap l⟩
  have a' : ∀ j,terms u a r b j∈Hull (extend x (variableAt u a)) := by
    rintro (_|_)
    · exact axis (extend x (variableAt u a)) (.inr ())
    exact bse
  obtain ⟨nz,pay⟩ := chart (C:=C ∘ N) (fun _ => p.pos _) t k.own ep
  have e := stack h q m hw k nr a' nz pay
  exact ⟨SigmaFourthAxis.propagate e p step bse,
    Relative.control (relative h m n k) nr q a' nz pay⟩

#print axioms arm
end
end SigmaAddCoordinate
