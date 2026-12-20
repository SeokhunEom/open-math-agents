import SigmaVolume3Rows

/-! Algebraic functions follow the dual partial derivatives on a single copy. -/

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

def Dual (D : Fin 3 → Partial l) (a : ℕ → Fin 3 → ℕ) :=
  ∀ i j,D i (coords u a j)=if i=j then 1 else 0

def field (l : Tendsto N u atTop) (a : ℕ → Fin 3 → ℕ) :=
  (adjoin (constants l) (Set.range (coords u a))).acl

def named (T : Set (U u)) (a : ℕ → Fin 3 → ℕ) := T ∪ Set.range (coords u a)

variable (p : Accounts e l s) (i : I)
include p

lemma Account.mem (hx : X∈closureOf (named T a)) :
    pull (e.projects (g i)) X∈Hull (vars (Z v s) (copy g a v)) := by
  apply SigmaDouble.contains _ hx
  rintro _ (h|⟨j,rfl⟩)
  · exact inside _ _ (p.named _ _ h)
  rw [show pull (e.projects (g i)) (coords u a j)=copy g a v i j from pull_at _ _]
  exact initial _ _ _ _

variable (c₀ : Coordinates (vars (Z v s) (copy g a v)) d')
include c₀

lemma Account.off (j : I) (k) (h : j≠i) (hx : X∈closureOf (named T a)) :
    along d' j k (pull (e.projects (g i)) X)=0 := by
  apply SigmaDouble.fixed _ _ hx
  rintro _ (r|⟨m,rfl⟩)
  · exact along_fixed c₀ _ _ (p.named _ _ r)
  rw [show pull (e.projects (g i)) (coords u a m)=copy g a v i m from pull_at _ _]
  simp [along_x c₀,h]

lemma Account.dual (t₀ : T ⊆ constants l) (ax : Dual D a) (k)
    (hx : X∈closureOf (named T a)) :
    along d' i k (pull (e.projects (g i)) X)=pull (e.projects (g i)) (D k X) := by
  apply SigmaDouble.commute _ _ (rationalDer (D k)) hx
  rintro y (r|⟨m,rfl⟩)
  · change _=pull _ (D k y)
    rw [along_fixed c₀ _ _ (p.named _ _ r),show D k y=0 from
      (D k).map_algebraMap ⟨_,t₀ r⟩,map_zero]
  change _=pull _ (D k (coords u a m))
  rw [show pull (e.projects (g i)) (coords u a m)=copy g a v i m from pull_at _ _,ax k m]
  simp [along_x c₀,apply_ite]

#print axioms Account.mem
#print axioms Account.off
#print axioms Account.dual
end
end SigmaVolume3
