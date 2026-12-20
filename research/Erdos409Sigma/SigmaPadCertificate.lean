import SigmaPadRealize
import SigmaPadEnvelope

/-! One fixed-order family controls arbitrary path lengths at a fixed prime. -/

namespace SigmaPad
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables equation tensor)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}
variable {C : ℕ → I → I → ℚ} {W : ℕ → (Cube I → ℚ) → Prop}
variable {B : I → I → U u} {R : Type} [CommRing R]

structure Certificate (p : ℕ) (W : (Cube I → ℚ) → Prop) (Y : I → ℚ)
    (k : ℕ) (B : ℚ) : Prop where
  proof : ∃ m : ℕ,∃ J : ℕ → I → ℚ,J 0=Y ∧ Precision p m J B ∧
    (∀ e,Box p e ((p:ℚ)^k) → padicNorm p (form e Y)≤1 → Test p m J e) ∧
    (∀ e,W e → Accurate p m J B e)

omit [Fact p.Prime] in
lemma expense (m : ℕ) (t : Light p u N j) :
    Light p u N (fun i => cost m (j i)) := t.add ((t.add t).mul m)

theorem issue (w : LinearIndependent (K p l) (line Y))
    (v : Rules u N (tensor (row Y) (row Y) (row Y)) W)
    (d : Light p u N j) :
    ∃ k,Light p u N k ∧ ∀ᶠ i in u,Certificate p (W i) (sample (row Y) i) (j i) ((p:ℚ)^k i) := by
  obtain ⟨F,J,t,m,P,h⟩ := left w
  obtain ⟨a,s,g⟩ := envelope l p (fun i (r : I × Fin (m+1)) => readP P i r.1 r.2)
    (fun r => by
      change liftQ u (P r.1 r.2).val.rep∈A p l
      rw [mk_rep]
      exact (P _ _).property)
  obtain ⟨b,e,r⟩ := envelope l p (fun i (z : Fin (3*m+1) × I) => raw J i z.1 z.2)
    (fun z => by
      change liftQ u (J z.1 z.2).val.rep∈A p l
      rw [mk_rep]
      exact (J _ _).property)
  let f := a+b+j
  have q : Light p u N f := (s.add e).add d
  refine ⟨_,expense m q,?_⟩
  filter_upwards [h,g,r,v.accurate t (expense m q) m] with i y h₁ h₂ c
  have v₁ : ∀ x,Box p (readP P i x) ((p:ℚ)^f i) :=
    fun x => larger (fun n => h₁ (x,n)) (by simp [f]; omega)
  have v₂ : ∀ n ≤ 3*m,Box p (raw J i n) ((p:ℚ)^f i) :=
    fun n z => larger (fun x => h₂ (⟨n,Nat.lt_succ_of_le z⟩,x)) (by simp [f]; omega)
  have g₀ : raw J i 0=sample (row Y) i := by rw [raw,t.1]
  refine ⟨m,_,(weight_zero _ _).trans g₀,y.precision v₁ v₂,?_,?_⟩
  · intro E a b
    exact start (larger a (show j i≤ f i by simp [f])) (by rwa [g₀]) v₂
  exact fun _ H => accurate_weight (c _ H) (by
    rw [power]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (SigmaCoarse.one_le p)))

#print axioms expense
#print axioms issue
end
end SigmaPad
