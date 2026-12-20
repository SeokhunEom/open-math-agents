import SigmaPinScaling
import SigmaForecastTest

/-! Test whether the root direction is independent of the unit or the row has a large known value. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}
open SigmaPackBox (Low Fit width)
open SigmaTri (field)
open SigmaQuint (Window origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next Captures zero)
variable {I : Type} {Z : I → U u}
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}
open SigmaLookup (Small)
open SigmaProbes (sample lift form tables determined)
variable [Fintype I] {o y₁ y₂ : ℕ → I → ℚ} {r : ℕ → ℚ}
open SigmaProbes (Fresh)
open SigmaForecast (Vec Duo Machine Setup state)

def Screen (M : ℕ) (o v : Vec I) := Fresh o v ∨ ∃ b : ℕ,M< b ∧ v=(b:ℚ) • o

lemma passed (m : LinearIndependent (Tables l) Z)
    (a : Small u N plain y₁) (b : Small u N plain o)
    (h : form (lift u o) Z=1) (v : form (lift u y₁) Z=variableAt u q)
    (out : variableAt u q∉constants l → ∀ᶠ i in u,Fresh (o i) (y₁ i))
    (large : ∀ᶠ i in u,L i < q i) : ∀ᶠ i in u,Screen (L i) (o i) (y₁ i) := by
  by_cases c : variableAt u q∈constants l
  · have g : variableAt u q∈Tables l := c.2
    have e : form (lift u y₁) Z=variableAt u q*form (lift u o) Z := by rw [h,mul_one,v]
    filter_upwards [scaling m a b g e,large] with i s t
    exact .inr ⟨q i,t,s⟩
  exact (out c).mono fun _ r => .inl r

lemma large (h : form (lift u o) Z=1)
    (w : ∀ᶠ i in u,∃ b : ℕ,L i< b ∧ y₁ i=(b:ℚ) • o i) :
    ∀ᶠ i in u,(L i:ℚ) < (form (lift u y₁) Z).rep i := by
  have a : form (lift u y₁) Z=liftQ u (fun i => form (y₁ i) (sample Z i)) := by
    rw [←SigmaProbes.form_lift,SigmaProbes.lift_sample]
  rw [a]
  filter_upwards [one h,w,eventually_rep_mk u (fun i => form (y₁ i) (sample Z i))]
    with i t v g
  obtain ⟨b,r,e⟩ := v
  have c : form (y₁ i) (sample Z i)=(b:ℚ)*form (o i) (sample Z i) := by
    rw [e]
    simp only [SigmaProbes.form,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  rw [g,c,t,mul_one]
  exact_mod_cast r

#print axioms passed
#print axioms large
end
end SigmaPin
