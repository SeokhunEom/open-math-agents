import SigmaSharpTaylor

/-! Specialize exact affine motions back to the rational prime samples. -/

namespace SigmaSharp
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
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaDouble
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}

lemma specialize {A X B Y h s k t : ℕ → ℚ}
    (e : linearRows (liftQ u A) (liftQ u X) (liftQ u B) (liftQ u Y)
      (liftQ u h) (liftQ u s) (liftQ u k) (liftQ u t)) :
    ∀ᶠ i in u,linearRows (A i) (X i) (B i) (Y i) (h i) (s i) (k i) (t i) := by
  unfold linearRows at e
  simp only [←map_one (liftQ u),←map_ofNat (liftQ u),←map_pow,←map_mul,←map_add] at e
  obtain ⟨a,b,c⟩ := e
  filter_upwards [mk_eq_mk.mp a,mk_eq_mk.mp b,mk_eq_mk.mp c] with i x y z
  simpa only [linearRows,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply,Pi.ofNat_apply]
    using And.intro x (And.intro y z)

lemma along {a q b r h s k t : ℚ} (e : b*r^2+1=(a+1)*(q^2+q+1))
    (f : linearRows a q b r h s k t) (v : ℚ) :
    SigmaFlat.RowAt q r a b s t h k v := by
  obtain ⟨x,y,z⟩ := f
  unfold SigmaFlat.RowAt SigmaFlat.norm
  linear_combination e+v*x+v^2*y+v^3*z

abbrev velocity (D : Partial l) (q : ℕ → ℕ) := D (variableAt u q)

lemma lines (D : Partial l) (e : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (w : D (velocity D a)=0) (x : D (velocity D q)=0)
    (y : D (velocity D b)=0) (z : D (velocity D r)=0) :
    ∀ᶠ i in u,∀ t,SigmaFlat.RowAt ((q i:ℤ):ℚ) ((r i:ℤ):ℚ) ((a i:ℤ):ℚ) ((b i:ℤ):ℚ)
      ((velocity D q).rep i) ((velocity D r).rep i) ((velocity D a).rep i) ((velocity D b).rep i) t := by
  have s := coefficients (D:=D) (SigmaBracketBound.step e) w x y z
  have h := specialize (u:=u) (A:=fun i => (a i:ℚ)) (X:=fun i => (q i:ℚ))
    (B:=fun i => (b i:ℚ)) (Y:=fun i => (r i:ℚ))
    (h:=(velocity D a).rep) (s:=(velocity D q).rep)
    (k:=(velocity D b).rep) (t:=(velocity D r).rep) (by simp only [mk_rep]; exact s)
  filter_upwards [h,e] with i p t
  push_cast
  exact along (by exact_mod_cast
    (show b i*r i^2+1=(a i+1)*(q i^2+q i+1) from t.eq)) p

#print axioms specialize
#print axioms lines
end
end SigmaSharp
