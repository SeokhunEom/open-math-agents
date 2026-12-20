import SigmaGaleAlong

/-! Lower bounds for the rational scores persist after projection from every selected sample. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}

def Benefit (V : ℕ → ℕ) (F G : J → U u) (ε : ℝ) :=
  ∀ᶠ i in u,∃ t,ε*rate V i≤ t ∧ Admits F G i t

lemma project [Finite J] (e : Samples u v V (single a) T t) {F G : J → U u}
    (h : Benefit V F G ε) (f : Choice t) :
    Benefit (level V t) (pull (e.projects f) ∘ F) (pull (e.projects f) ∘ G) ε := by
  have r (Y : J → U u) : ∀ᶠ n in v,∀ j,((pull (e.projects f) ∘ Y) j).rep n=
      (Y j).rep (index t f n) := by
    refine eventually_all.mpr fun j => ?_
    have b : pull (e.projects f) (Y j)=liftQ v ((Y j).rep ∘ index t f) := by
      rw [←SigmaCopies.pull_mk,mk_rep]
    simp only [Function.comp_apply,b]
    exact eventually_rep_mk _ _
  filter_upwards [(e.projects f).eventually h,r F,r G] with n p y z
  obtain ⟨a,k,c,d,m⟩ := p
  refine ⟨a,?_,c,d,?_⟩
  · unfold rate
    rw [←e.scale f]
    exact k
  intro w
  simp only [y,z]
  exact m w

#print axioms Benefit
#print axioms project
end
end SigmaGale
