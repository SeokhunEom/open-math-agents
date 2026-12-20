import SigmaVolume3Rows

/-! Form a common affine change of the first coordinate in every copy. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

open SigmaDouble (labels parameters nat_small along_map copiesAt)
variable {T : Set (U u)} {X : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample}

variable {e : Samples u v N a T k K t} {g : I → Choice t}


def shifted (a : ℕ → Fin 3 → ℕ) (b : Choice t) (n : ℕ) :=
  (offset (t n)+(a (index t b n) 0+
    (slope (t n)*a (index t b n) 1+turn (t n)*a (index t b n) 2)))/modulus (t n)

lemma Samples.band (e : Samples u v N a T k K t) (n) (f : Choice t) :
    Band (N (index t f n)) k K (modulus (t n)) := (e.uniform n).band (f n)

lemma Samples.equation (e : Samples u v N a T k K t) (b : Choice t) (n) :
    modulus (t n)*shifted a b n = offset (t n)+(a (index t b n) 0+
      (slope (t n)*a (index t b n) 1+turn (t n)*a (index t b n) 2)) :=
  Nat.mul_div_cancel' ((e.uniform n).line (b n))

lemma Samples.pos (e : Samples u v N a T k K t) (b : Choice t) (n)
    (p : 0<a (index t b n) 0) : 0<shifted a b n := by
  by_contra! y
  have z := e.equation b n
  rw [Nat.eq_zero_of_le_zero y,mul_zero] at z
  omega

abbrev atSample (v : Ultrafilter ℕ) (t : ℕ → Sample) (f : Sample → ℕ) := variableAt v (f ∘ t)

lemma Samples.mn (e : Samples u v N a T k K t) :
    atSample v t modulus≠0 := by
  apply mk_ne_zero.mpr
  exact .of_forall fun n => Nat.cast_ne_zero.mpr
    (Nat.zero_lt_of_lt ((e.uniform n).band 0).pos).ne'

lemma Samples.affine (e : Samples u v N a T k K t) (g : I → Choice t) (i : I) :
    atSample v t modulus*variableAt v (shifted a (g i)) =
      atSample v t offset+(copy g a v i 0+
        (atSample v t slope*copy g a v i 1+atSample v t turn*copy g a v i 2)) := by
  simp only [atSample,copy,coords,variableAt,←map_mul,←map_add]
  apply mk_eq_mk.mpr
  filter_upwards with n
  simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply]
  exact_mod_cast e.equation (g i) n

#print axioms Samples.band
#print axioms Samples.equation
#print axioms Samples.pos
#print axioms Samples.mn
#print axioms Samples.affine
end
end SigmaVolume3
