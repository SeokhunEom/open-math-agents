import SigmaQuarticHeightAll

/-! A uniform absolute bound on quartic paths via the relative Jacobian inequality. -/

/- A transcendental touch cannot have its differential in the span of the leading coefficient, even in the two-generator subfield. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]

lemma independent {F : Type} [Field F] [CharZero F] {E : IntermediateField ℚ F} (w b : E)
    (h : Transcendental ℚ⟮(b:F)⟯ (w:F)) :
    D ℚ E w ∉ dSpan ℚ (range (fun _ : Unit => b)) := by
  intro g
  apply h
  apply IntermediateField.mem_acl.mp
  apply mem_dSpan.mp
  rw [dSpan,Set.range_const,Set.image_singleton,Submodule.mem_span_singleton] at g
  obtain ⟨c,r⟩ := g
  have z := congrArg (KaehlerDifferential.map ℚ ℚ E F) r
  rw [map_smul,map_D,map_D,←algebraMap_smul F,IntermediateField.algebraMap_apply,
    IntermediateField.algebraMap_apply,IntermediateField.algebraMap_apply] at z
  rw [dSpan,Set.image_singleton,Submodule.mem_span_singleton]
  exact ⟨c,z⟩

#print axioms independent

end
end SigmaQuarticDifferential

/- Produce a finitely generated field of controlled height in the original germ field. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]

theorem generate (p : Tendsto H u atTop) (w b : Q u) (z : Transcendental ℚ⟮b⟯ w)
    (a : (germEquiv u ℚ).symm w ∈ bddHeight p)
    (g : (germEquiv u ℚ).symm b ∈ bddHeight p) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra.EssFiniteType ℚ K)
      (φ : K →ₐ[ℚ] Q u) (y c : K),
      φ y=w ∧ φ c=b ∧ D ℚ K y ∉ dSpan ℚ (range (fun _ : Unit => c)) ∧
      adjoin ℚ (insert y (range (fun _ : Unit => c)))=⊤ ∧
      ∀ t, ∃ C, ∀ᶠ n in u, height (((germEquiv u ℚ).symm (φ t)).rep n)≤ C*H n := by
  let S := insert w (range (fun _ : Unit => b))
  let E := adjoin ℚ S
  have fg : Algebra.EssFiniteType ℚ E :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite ((Set.finite_range _).insert w))
  have h : E.toSubfield ≤ (bddHeight p).comap (germEquiv u ℚ).symm.toRingHom := by
    apply adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      exact SubfieldClass.ratCast_mem _ r
    rintro _ (rfl|⟨i,rfl⟩)
    · exact a
    exact g
  let y : E := ⟨w,subset_adjoin ℚ S (mem_insert ..)⟩
  let c : E := ⟨b,subset_adjoin ℚ S (mem_insert_of_mem _ ⟨(),rfl⟩)⟩
  refine ⟨E,inferInstance,inferInstance,fg,E.val,y,c,rfl,rfl,independent y c z,?_,
    fun t => (mem_bddHeight (h:=p)).mp (h t.property)⟩
  apply lift_injective E
  rw [IntermediateField.lift_top,lift_adjoin,Set.image_insert_eq,←Set.range_comp]
  rfl

#print axioms generate

end
end SigmaQuarticDifferential

/- All five types of charts use only the two generators, so they commute with the embedding into the germ field. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]

def point (w b : K) : Row K := ⟨b,0,0,0,w,0⟩

variable {F : Type} [Field F] [CharZero F] {A : Row K} {B : Row F}

structure Over (φ : K →ₐ[ℚ] F) (A : Row K) (B : Row F) : Prop where
  w : φ A.w=B.w
  b : φ A.b=B.b

variable {φ : K →ₐ[ℚ] F} (h : Over φ A B)
include h

lemma Over.norm : φ A.D=B.D := by simp [Row.D,h.w]
lemma Over.axis : φ A.Z=B.Z := by simp [Row.Z,h.w,map_ofNat]
lemma Over.inv : φ A.X=B.X := by simp [Row.X,Row.U,h.norm,h.b]

lemma Over.value (c : Chart) : φ (c.value A)=c.value B := by
  cases c with
  | poly P _ =>
    rw [Chart.value,Chart.value,←Polynomial.aeval_algHom_apply,h.inv]
  | _ => simp [Chart.value,h.w,h.norm,h.axis]

lemma Over.inverse (c : Chart) : φ (c.inverse A)=c.inverse B := by
  cases c with
  | poly P _ =>
    simp only [Chart.inverse,map_div₀,map_mul,map_neg,map_ofNat,
      ←Polynomial.aeval_algHom_apply,h.axis,h.inv]
  | _ => simp [Chart.inverse,h.w,h.norm,h.axis,map_ofNat]

#print axioms Over.norm
#print axioms Over.axis
#print axioms Over.inv
#print axioms Over.value
#print axioms Over.inverse

end
end SigmaQuarticDifferential

/- Compute the projected differentials of the norm, the axis, and the reciprocal weight. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]
variable [Fintype I] [DecidableEq I] {A : Row K} {m : I → Unit} {B : Basis (Option I) K Ω[K⁄ℚ]}
variable (p : Frame A.w (fun _ : Unit => A.b) m B)
include p

lemma d_norm : column B (D ℚ K A.D)=A.Z := by
  simp [Row.D,Row.Z,map_add,Derivation.leibniz_pow,p.dy,smul_eq_mul]

lemma d_axis : column B (D ℚ K A.Z)=2 := by
  rw [Row.Z,two_mul]
  simp [map_add,p.dy]
  ring

lemma d_weight : column B (D ℚ K A.U)=2*A.b*A.D*A.Z := by
  have h : column B (D ℚ K A.b)=0 := p.dc ()
  simp [Row.U,Derivation.leibniz,Derivation.leibniz_pow,d_norm p,h,smul_eq_mul]
  ring

lemma d_inv (a : A.b≠0) (b : A.D≠0) :
    column B (D ℚ K A.X) = -2*A.Z*A.X/A.D := by
  rw [Row.X,Derivation.leibniz_inv,map_smul,smul_eq_mul,d_weight p,Row.U]
  field_simp

#print axioms d_norm
#print axioms d_axis
#print axioms d_weight
#print axioms d_inv

end
end SigmaQuarticDifferential

/- The determinant is the reciprocal of the local price divided by one common norm. Its logarithm will be corrected by the product formula. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]
variable [Fintype I] [DecidableEq I] {A : Row K} {m : I → Unit} {B : Basis (Option I) K Ω[K⁄ℚ]}
variable (p : Frame A.w (fun _ : Unit => A.b) m B)
include p

def coords (m : I → Unit) (A : Row K) (c : Chart) := chart (fun _ => A.b) m (c.value A)
def jac (A : Row K) (c : Chart) := (c.inverse A)⁻¹/A.D

theorem logdet (a : A.b≠0) (b : A.D≠0) (c : Chart) :
    jac A c = B.det (fun k => dlog ℚ (coords m A c k)) := by
  rw [coords,p.jac,jac]
  cases c with
  | left =>
    rw [Chart.value,Chart.inverse,p.dy,inv_div]
    field_simp
  | right =>
    rw [Chart.value,Chart.inverse,map_sub,map_sub,p.dy,Derivation.map_one_eq_zero,map_zero,sub_zero,inv_div]
    field_simp
  | axis =>
    rw [Chart.value,Chart.inverse,d_axis p,inv_div]
    field_simp
  | norm =>
    rw [Chart.value,Chart.inverse,d_norm p,inv_inv]
  | poly P _ =>
    rw [Chart.value,Chart.inverse,Derivation.map_aeval,map_smul,smul_eq_mul,d_inv p a b,inv_div]
    simp only [div_eq_mul_inv]
    ring

#print axioms logdet

end
end SigmaQuarticDifferential

/- Pass nonvanishing to finitely many rational coordinates and determinants at once. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]

structure Regular (A : Row K) (c : J → Chart) : Prop where
  b : A.b≠0
  d : A.D≠0
  value : ∀ j, (c j).value A≠0
  inv : ∀ j, (c j).inverse A≠0

variable {F : Type} [Field F] [CharZero F] {A : Row K} {B : Row F}
variable {φ : K →ₐ[ℚ] F} {c : J → Chart}

lemma Regular.coords_ne (r : Regular A c) (m : I → Unit) (j : J) (k : Option I) :
    coords m A (c j) k ≠ 0 := by
  cases k with
  | none => exact r.value j
  | some i => exact r.b

lemma Regular.jac_ne (r : Regular A c) (j : J) : jac A (c j)≠0 :=
  div_ne_zero (inv_ne_zero (r.inv j)) r.d

lemma Over.regular (e : Over φ A B) (h : Regular B c) : Regular A c := by
  refine ⟨fun l => h.b (by rw [←e.b,l,map_zero]),fun l => h.d (by rw [←e.norm,l,map_zero]),
    fun j l => h.value j (by rw [←e.value,l,map_zero]),?_⟩
  exact fun j l => h.inv j (by rw [←e.inverse,l,map_zero])

variable {Y : ℕ → Row ℚ}

lemma regular (a : Basic (row u Y)) (e : Free (row u Y)) (c : J → Chart) :
    Regular (row u Y) c :=
  ⟨a.b,a.d,fun j => (chart_ne a e (c j)).1,fun j => (chart_ne a e (c j)).2⟩

lemma Regular.eventual [Finite J] (h : Regular (row u Y) c) :
    ∀ᶠ n in u, Regular (Y n) c := by
  have v : ∀ᶠ n in u, ∀ j, (c j).value (Y n)≠0 := by
    apply eventually_all.mpr
    intro j
    apply q_ne.mp
    rw [qvalue]
    exact h.value j
  have w : ∀ᶠ n in u, ∀ j, (c j).inverse (Y n)≠0 := by
    apply eventually_all.mpr
    intro j
    apply q_ne.mp
    rw [qinverse]
    exact h.inv j
  have b : ∀ᶠ n in u, (Y n).b≠0 := q_ne.mp h.b
  have d : ∀ᶠ n in u, (Y n).D≠0 := q_ne.mp h.d
  filter_upwards [v,w,b,d] with n i j l m
  exact ⟨l,m,i,j⟩

#print axioms Regular.coords_ne
#print axioms Regular.jac_ne
#print axioms Over.regular
#print axioms regular
#print axioms Regular.eventual

end
end SigmaQuarticDifferential

/- Represent the logarithmic coordinates and the Jacobian by their ordinary rational values at almost every index. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]
variable {Y : ℕ → Row ℚ} {A : Row K} {φ : K →ₐ[ℚ] Q u}

def image (φ : K →ₐ[ℚ] Q u) := (germEquiv u ℚ).symm.toRingHom.comp φ.toRingHom

lemma transport {z : K} {x : ℕ → ℚ} (h : φ z=q u x) :
    ∀ᶠ n in u, x n=((image φ) z).rep n := by
  apply mk_eq_iff.mp
  apply (germEquiv u ℚ).injective
  change (germEquiv u ℚ) (mk x) = (germEquiv u ℚ) ((germEquiv u ℚ).symm (φ z))
  rw [germEquiv_mk,RingEquiv.apply_symm_apply,h]
  rfl

variable (h : Over φ A (row u Y))
include h

lemma Over.jac (c : Chart) :
    ∀ᶠ n in u, jac (Y n) c=((image φ) (jac A c)).rep n := by
  apply transport
  rw [SigmaQuarticDifferential.jac,map_div₀,map_inv₀,h.norm,h.inverse,←qinverse]
  rfl

lemma Over.coords (m : I → Unit) (c : Chart) (k : Option I) :
    ∀ᶠ n in u, coords m (Y n) c k=((image φ) (coords m A c k)).rep n := by
  apply transport
  cases k with
  | none =>
    change φ (c.value A)=q u (fun n => c.value (Y n))
    rw [qvalue,h.value]
  | some i => exact h.b

#print axioms transport
#print axioms Over.jac
#print axioms Over.coords

end
end SigmaQuarticDifferential

/- Apply the relative Jacobian theorem with a selector that is allowed to vary over every place. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]
variable {Y : ℕ → Row ℚ} {A : Row K} {φ : K →ₐ[ℚ] Q u}
variable [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]

def localScore (m : I → Unit) (A : Row ℚ) (v : Place ℚ) (c : Chart) :=
    log (v.abv (jac A c))-penalty v (coords m A c)

def score (m : I → Unit) (A : Row ℚ) (c : J → Chart) (f : Place ℚ → J) :=
    ∑ᶠ v : Place ℚ, v.weight * localScore m A v (c (f v))

theorem estimate [Algebra.EssFiniteType ℚ K] {m : I → Unit} {B : Basis (Option I) K Ω[K⁄ℚ]}
    (p : Frame A.w (fun _ : Unit => A.b) m B)
    (h : Over φ A (row u Y)) (lim : Tendsto H u atTop)
    (ht : ∀ t, ∃ C, ∀ᶠ n in u, height ((image φ t).rep n)≤ C*H n)
    (c : J → Chart) (r : Regular A c) {ε : ℝ} (e : 0<ε) :
    ∀ᶠ n in u, ∀ f, score m (Y n) c f ≤ charge ℚ ℚ + ε*H n := by
  have hd : ∃ r : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ r := ⟨_,fun _ => le_rfl⟩
  have w := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (SigmaVojta.eval_quot (image φ)) hd lim (SigmaVojta.cheap_Q lim) ht B
    (fun j => coords m A (c j)) (r.coords_ne m) (fun j => jac A (c j))
    (fun j => logdet p r.b r.d (c j)) r.jac_ne e
  have aj : ∀ᶠ n in u, ∀ j, jac (Y n) (c j)=((image φ) (jac A (c j))).rep n :=
    eventually_all.mpr fun j => h.jac (c j)
  have ax : ∀ᶠ n in u, ∀ j k, coords m (Y n) (c j) k=((image φ) (coords m A (c j) k)).rep n :=
    eventually_all.mpr fun j => eventually_all.mpr (h.coords m (c j))
  filter_upwards [aj,ax,w] with n a b v f
  simpa only [score,localScore,←a,←b] using v f

#print axioms estimate

end
end SigmaQuarticDifferential

/- The additional norm is independent of the chosen coordinate. At a finite place the cost is bounded by the binary toll times log p. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]

lemma correction (m : I → Unit) (A : Row ℚ) (c : Chart) (v : Place ℚ)
    (a : c.inverse A≠0) (b : A.D≠0) :
    localScore m A v c + log (v.abv A.D) =
      -log (v.abv (c.inverse A))-penalty v (coords m A c) := by
  rw [localScore,jac,map_div₀,map_inv₀,Real.log_div (inv_ne_zero (v.abv.pos a).ne')
    (v.abv.pos b).ne',Real.log_inv]
  ring

lemma fee (m : I → Unit) (A : Row ℚ) (c : Chart) (v : FinPlace ℚ)
    (a : A.b≠0) (d : c.value A≠0) :
    penalty (.fin v) (coords m A c) ≤
      (toll (padicValRat v.resPrime A.b) (padicValRat v.resPrime (c.value A)):ℝ)*logp v.resPrime := by
  unfold toll
  split
  next h =>
    have unit : ∀ k, (Place.fin v).abv (coords m A c k)=1 := by
      intro k
      cases k with
      | none => exact finite_unit v d h.2
      | some i => exact finite_unit v a h.1
    rw [penalty_of_unit unit,Int.cast_zero,zero_mul]
  rw [Int.cast_one,one_mul]
  exact (penalty_le ..).trans (step_le v)

lemma finite (m : I → Unit) (A : Row ℚ) (c : Chart) (v : FinPlace ℚ)
    (a : A.b≠0) (b : A.D≠0) (d : c.value A≠0) (l : c.inverse A≠0) :
    (earned v.resPrime A c:ℝ)*logp v.resPrime ≤
      localScore m A (.fin v) c + log ((Place.fin v).abv A.D) := by
  rw [correction m A c (.fin v) l b,Place.abv_fin,finite_log,earned,Int.cast_sub,sub_mul,neg_mul,neg_neg]
  exact sub_le_sub_left (fee m A c v a d) _

#print axioms correction
#print axioms fee
#print axioms finite

end
end SigmaQuarticDifferential

/- At the real place choose the left chart. The norm dominates the absolute value of its numerator. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]

lemma infinite (m : I → Unit) (A : Row ℚ) (v : NumberField.InfinitePlace ℚ)
    (a : Chart.left.inverse A≠0) (b : A.D≠0) :
    0 ≤ localScore m A (.inf v) .left + log ((Place.inf v).abv A.D) := by
  have hp (f : Option I → ℚ) : penalty (.inf v) f=0 :=
    le_antisymm (penalty_le _ _) (penalty_nonneg _ _)
  rw [correction m A .left (.inf v) a b,hp,sub_zero,neg_nonneg,infinite_log,
    realLog,←Real.log_abs,Chart.inverse]
  apply Real.log_nonpos (abs_nonneg _)
  rw [Rat.cast_div,abs_div]
  exact div_le_one_of_le₀ ((SigmaQuarticHeight.norm_lower A).trans (le_abs_self _)) (abs_nonneg _)

def extend (c : J → Chart) (j : Option J) := j.elim Chart.left c
def select (f : Nat.Primes → J) : Place ℚ → Option J
  | .inf _ => none
  | .fin v => some (f v.resPrime)

lemma lower {A : Row ℚ} (m : I → Unit) (c : J → Chart) (h : Regular A (extend c))
    (f : Nat.Primes → J) (v : Place ℚ) :
    weighted (fun r => earned r A (c (f r))) v ≤
      localScore m A v (extend c (select f v)) + log (v.abv A.D) := by
  cases v with
  | inf v => exact infinite m A v (h.inv none) h.d
  | fin v => exact finite m A _ v h.b h.d (h.value (some (f v.resPrime))) (h.inv (some (f v.resPrime)))

#print axioms infinite
#print axioms lower

end
end SigmaQuarticDifferential

/- The product formula removes the common norm from the score for every selector. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]

lemma mean [Finite I] [Finite J] {A : Row ℚ} (m : I → Unit) (c : J → Chart)
    (h : Regular A c) (f : Place ℚ → J) :
    HasMean (fun v => localScore m A v (c (f v))) (score m A c f) := by
  exact ⟨(finiteSupport_log (fun j => jac A (c j)) f).sub
    (finiteSupport_penalty (h.coords_ne m) f),rfl⟩

lemma price [Finite I] [Finite J] {A : Row ℚ} (m : I → Unit) (c : J → Chart)
    (h : Regular A (extend c)) {x : ℝ} (p : ∀ f, score m A (extend c) f ≤ x)
    (f : Nat.Primes → J) :
    Upper (fun r => earned r A (c (f r))) x := by
  have t := (mean m _ h (select f)).add (hasMean_log A.D)
  rw [add_zero] at t
  exact ⟨_,_,t,lower m c h f,p (select f)⟩

#print axioms mean
#print axioms price

end
end SigmaQuarticDifferential

/- An algebraically free contact with bounded generators has negligible total savings over every fixed finite list of charts. -/

namespace SigmaQuarticDifferential
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum SigmaQuarticPlace
open Set Module KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
open Ultrafield IntermediateField
open SigmaVojta (Frame column chart)
variable {H : ℕ → ℝ} {I J K : Type} [Field K] [CharZero K]
variable {Y : ℕ → Row ℚ} {A : Row K} {φ : K →ₐ[ℚ] Q u}

theorem cheap (lim : Tendsto H u atTop) (h : Basic (row u Y)) (e : Free (row u Y))
    (a : (germEquiv u ℚ).symm (row u Y).w ∈ bddHeight lim)
    (g : (germEquiv u ℚ).symm (row u Y).b ∈ bddHeight lim) :
    Cheap u H Y := by
  classical
  obtain ⟨K,k,t,q,φ,w,b,d,l,x,v,ht⟩ := generate lim _ _ e a g
  obtain ⟨I,i,m,B,p⟩ := SigmaVojta.frame w (fun _ : Unit => b) x v
  have r : Over φ (point w b) (row u Y) := ⟨d,l⟩
  intro J j n c ε hz
  have reg := regular h e (extend c)
  have z : 0<ε/2 := by positivity
  have y := estimate (A:=point w b) p r lim ht _ (r.regular reg) z
  filter_upwards [y,reg.eventual,Low.const lim (charge ℚ ℚ) _ z] with n u' b' k'
  refine price m c b' ?_
  intro f
  linarith only [u' f,k']

theorem efficient {s : ℕ → Sample} (h : Data u s) : Efficient u s := by
  intro i e
  obtain ⟨a,g⟩ := SigmaQuarticHeight.small h (i+1)
  exact cheap h.grow ((family h.long).basic (i+1)) e a g

#print axioms cheap
#print axioms efficient

end
end SigmaQuarticDifferential

/- An absolute upper bound for the lengths of quartic contact paths, independent of all arithmetic and geometric parameters. -/

namespace SigmaQuartic
noncomputable section
open SigmaPetrel (Point Path)
open SigmaQuarticGrowth SigmaQuarticDifferential

theorem no_arbitrary : ¬Arbitrary := by
  intro a
  obtain ⟨u,s,d⟩ := produce a
  exact d.impossible SigmaLinnet.within (efficient d)

theorem bound : ∃ N : ℕ, ∀ {L : ℤ} {t k : ℕ} {X : ℕ → Point L t}, Path X k → k< N := by
  by_contra! h
  apply no_arbitrary
  intro N
  obtain ⟨L,t,k,X,p,z⟩ := h N
  exact ⟨L,t,k,X,p,z⟩

#print axioms no_arbitrary
#print axioms bound

end
end SigmaQuartic
