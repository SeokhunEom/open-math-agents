import SigmaFourthAmplify
import SigmaFourthOffers

/-! The normalized fourth-power bracket preserves the two height cutoffs. -/

namespace SigmaFourth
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

variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}

theorem cutoff
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (d : Broad u N (input a q)) (g : AlgebraicIndependent (lookup l plain) (pair u a q))
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mq : boundedHeight l (rate N) (variableAt u q))
    (ax : SigmaTables.axes P Q (pair u a q)) (p : ∀ᶠ i in u,0≤ B i)
    (tx : IsAlgebraic (Surface l (pair u a q)) X)
    (ty : IsAlgebraic (Surface l (pair u a q)) Y)
    (hx : boundedHeight l (rate N) X) (hy : boundedHeight l B Y) :
    boundedHeight l B (SigmaTables.jac P Q (variableAt u r) X Y) := by
  by_contra w
  obtain ⟨ε,j,k,K,c,o⟩ := offers h ma mq p hx hy w
  have b' : ∀ᶠ i in u,∀ j,input a q i j< N i^6 := by
    filter_upwards [h,l.eventually (eventually_gt_atTop 1)] with i t pos
    intro k'
    cases k'
    · exact t.base.trans_lt (Nat.pow_lt_pow_right pos (by decide))
    exact t.other.trans_lt (Nat.pow_lt_pow_right pos (by decide))
  obtain ⟨S,f,i,x,y⟩ := finite_parameters tx ty
  rw [←coords_pair] at g
  obtain ⟨v,t,z,a₁,a₂⟩ := selectRows g d (small_labels l f i) b' c
  have e : Samples u v N a q S k K t := ⟨z,a₁,a₂⟩
  exact SigmaFourth.exclude e h ax f i x y rfl (fun r => w (r.symm ▸ zero_cutoff l p)) j o

#print axioms cutoff
end
end SigmaFourth
