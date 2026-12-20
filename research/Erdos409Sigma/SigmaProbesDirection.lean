import SigmaProbesRestrict

/-! A projective test distinguishes a nonconstant coordinate from the unit direction. -/

namespace SigmaProbes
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}

variable [Fintype I]

def Fresh {R : Type} [CommRing R] (e f : I → R) :=
  ¬∀ i j,f i*e j=f j*e i

lemma fresh_read (e f : ℕ → I → ℚ) :
    Fresh (lift u e) (lift u f) ↔ ∀ᶠ i in u,Fresh (e i) (f i) := by
  unfold Fresh
  rw [Ultrafilter.eventually_not]
  simp only [lift,←map_mul,mk_eq_mk,Pi.mul_apply,eventually_all]

lemma fresh_out (l : Tendsto N u atTop) (e f : I → U u)
    (a : ∀ i,e i∈constants l) (b : ∀ i,f i∈constants l)
    (w : form e Z=1) (v : form f Z∉constants l) : Fresh e f := by
  have n : ∃ i,e i≠0 := by
    by_contra! h
    simp [form,h] at w
  obtain ⟨i,h⟩ := n
  intro m
  have z : form f Z * e i=f i * form e Z := by
    simp only [form,sum_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_right_comm, m j i, mul_assoc]
  rw [w,mul_one] at z
  exact v ((eq_div_iff h).mpr z ▸ (div_mem (b i) (a i) : f i/e i∈constants l))

lemma outside (m : LinearIndependent (Tables l) Z) (e f : I → U u)
    (a : ∀ i,e i∈Tables l) (b : ∀ i,f i∈Tables l)
    (w : form e Z=1) (d : Fresh e f) : form f Z∉constants l := by
  intro h
  have k := SigmaTables.plain_le l plain h
  have r : f=fun i => form f Z * e i := by
    apply determined m b (fun i => mul_mem k (a i))
    conv_lhs => rw [←mul_one (form f Z),←w]
    simp only [form,mul_sum,mul_assoc]
  exact d fun i j => by rw [congrFun r i,congrFun r j];ring

#print axioms fresh_read
#print axioms fresh_out
#print axioms outside
end
end SigmaProbes
