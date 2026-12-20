import SigmaVolume3Specialize

/-! Transport a uniform gain over the selected modulus band. -/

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

open SigmaDouble (closureOf rationalDer)
variable {D : Fin 3 → Partial l}
variable {d' : Columns A I → Derivation ℚ (U v) (U v)}

variable {B F : Type} [Field F]
variable {ψ : ℕ → B → Fin 3 → ℚ} {ν : ℕ → B → ℚ}

variable {H : ℕ → ℕ → ℝ} {ε : ℝ}


def Good (M w : ℕ) (a : Fin 3 → ℕ) (x : B → Fin 3 → ℚ) (y : B → ℚ) (p : ℝ) :=
  Profit (view a w x) (logs (view a w x) (coeff M y)) p

def Works (u : Ultrafilter ℕ) (N : ℕ → ℕ) (a : ℕ → Fin 3 → ℕ) (ψ : ℕ → B → Fin 3 → ℚ)
    (ν : ℕ → B → ℚ) (H : ℕ → ℕ → ℝ) (k K : ℕ) :=
  ∀ᶠ i in u,∀ M,Band (N i) k K M → ∀ w,0<w → Good M w (a i) (ψ i) (ν i) (H i M)

def income (g : I → Choice t) (H : ℕ → ℕ → ℝ) (n : ℕ) (i : I) :=
  H (index t (g i) n) (modulus (t n))

lemma Samples.good [Finite I] (e : Samples u v N a T k K t)
    (b : ∀ᶠ i in u,0<a i 0) (w : Works u N a ψ ν H k K) (g : I → Choice t) :
    ∀ᶠ n in v,∀ i,Profit (tray a g ψ n i) (taxes a g ψ ν n i) (income g H n i) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(e.projects (g i)).eventually (b.and w)] with n h
  exact h.2 _ (e.band n (g i)) _ (e.pos (g i) n h.1)

lemma Samples.high [Finite I] (e : Samples u v N a T k K t)
    (h : ∀ᶠ i in u,∀ M,Band (N i) k K M → ε*rate N i<H i M) (g : I → Choice t) :
    ∀ᶠ n in v,∀ i,ε*rate (level N t) n ≤ income g H n i := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(e.projects (g i)).eventually h] with n b
  unfold rate
  rw [←e.scale (g i)]
  exact (b _ (e.band n (g i))).le

#print axioms Samples.good
#print axioms Samples.high
end
end SigmaVolume3
