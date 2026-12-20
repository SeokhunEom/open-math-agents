import SigmaShortRankPair
import SigmaShortRankReduce

/-! At minimum dimension the basis survives further labels of fixed power cost. -/

namespace SigmaShortRank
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
open SigmaLinear hiding rational
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}

def Uses (l : Tendsto N u atTop) (S : Set (U u)) (d k : ℕ) :=
  ∃ (J : Type) (c : ℕ → J),Short k u N c ∧
    ∃ (T : Type) (_ : Fintype T) (z : T → U u),Fintype.card T≤d ∧ Spans (pool l c) S z

lemma down (h : Short m u N c) (e : k ≤ m) : Short k u N c := by
  obtain ⟨C,v,w⟩ := h
  refine ⟨C,?_,w⟩
  filter_upwards [v,eventually_ge_atTop 1] with n p t
  by_cases k₀ : k=0
  · simpa [k₀] using t
  by_cases y : (C n).card=0
  · simp [y,zero_pow k₀]
  exact (Nat.pow_le_pow_right (by omega) e).trans p

def Robust (l : Tendsto N u atTop) (S : Set (U u)) (k : ℕ) :=
  ∀ r,∃ (J : Type) (c : ℕ → J),Short r u N c ∧
    ∃ (T : Type) (z : T → U u),Spans (pool l c) S z ∧
      ∀ {B : Type} (b : ℕ → B),Short k u N b → AlgebraicIndependent (pool l (both c b)) z

lemma least (a : ∃ d,∀ k,Uses l S d k) : ∃ k,Robust l S k := by
  let d := Nat.find a
  have g : ∀ k,Uses l S d k := Nat.find_spec a
  obtain ⟨k,h⟩ : ∃ k,0<d → ¬Uses l S (d-1) k := by
    by_cases e : 0<d
    · have f := Nat.find_min a (show d-1 < d by omega)
      push Not at f
      obtain ⟨k,f⟩ := f
      exact ⟨k,fun _ => f⟩
    exact ⟨0,fun q => (e q).elim⟩
  refine ⟨2*k,?_⟩
  intro r
  obtain ⟨J,c,hc,T,t,z,q,s⟩ := g (2*k+r)
  refine ⟨J,c,down hc (by omega),T,z,s,?_⟩
  intro B b hb
  by_contra j
  have e : pool l c ≤ pool l (both c b) := pool_le l Prod.fst (fun _ => rfl)
  obtain ⟨V,w,f,j₀,m⟩ := reduce (s.extend e) j
  exact h (by omega) ⟨_,_,short_pair (down hc (by omega)) hb,V,w,f,by omega,m⟩

#print axioms down
#print axioms least
end
end SigmaShortRank
