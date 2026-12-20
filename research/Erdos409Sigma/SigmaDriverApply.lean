import SigmaDriverProgram

/-! One listed transition up to safe scaling gives a common realization at all short horizons. -/

namespace SigmaDriver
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
open SigmaProbes (form)

open SigmaMinor (Bounded Rich cap)
open SigmaIndex (Mark Ratio Feasible Safe View)
open SigmaPad (Guard Anchor)
open SigmaForecast (Duo readAt Program)
open SigmaTree
open SigmaProbes (lift sample form Cube Relations tensor equation)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] {Z : I → U u}
variable {M : ℕ → Model I} {D : ℕ → ℕ → Duo I} {n : ℕ → ℕ}
variable {A Q : ℕ → ℕ → ℕ} {d k : ℕ}
variable {W : ℕ → (Cube I → ℚ) → Prop} {o : ℕ → I → ℚ}
variable {e f : ℕ → Duo I} {m : ℕ → ℕ}
variable {L : ℕ → ℕ} {R : ℕ → Duo I → Duo I}

def Correct (u : Ultrafilter ℕ) (N L : ℕ → ℕ) (Z : I → U u) (R : ℕ → Duo I → Duo I)
    (W : ℕ → (Cube I → ℚ) → Prop) (o : ℕ → I → ℚ) (A Q : ℕ → ℕ → ℕ) :=
  ∀ j,Dash u N j → ∀ e : ℕ → Duo I,Small u N plain e →
    (∀ᶠ i in u,readAt (e i) (sample Z i) (A i (j i)) (Q i (j i))) →
    ∃ f : ℕ → Duo I,Small u N plain f ∧ ∀ᶠ i in u,
      readAt (f i) (sample Z i) (A i (j i+1)) (Q i (j i+1)) ∧
      Edge (W i) (o i) (e i) (f i) ∧ ∃ r,Ratio (L i) (f i) (R i (e i)) r

theorem run (l : Tendsto N u atTop) (v : LinearIndependent (Tables l) Z)
    (b : ∀ᶠ i in u,Bounded (N i^5) (sample Z i)) (s : Relations u N (tensor Z Z Z) W)
    (a : Small u N plain o) (a₁ : ∀ᶠ i in u,form (o i) (sample Z i)=1)
    (d : Small u N plain e) (d₁ : ∀ᶠ i in u,readAt (e i) (sample Z i) (A i 0) (Q i 0))
    (t : Tendsto L u atTop) (m : Small u N plain L)
    (z : ∀ j,Dash u N j → ∀ᶠ i in u,Large (L i) (A i (j i)) (Q i (j i)))
    (r : Small u N plain R) (q : Correct u N L Z R W o A Q) :
    ∃ E,∀ b,Dash u N b → Program l b Z A Q E := by
  have g (p : ℕ) (w : p.Prime) : ∃ x : ℕ → I → ℚ,Small u N plain x ∧
      ∀ᶠ i in u,Guard p (W i) (sample Z i) (o i) (e i).1 (e i).2 (x i) := by
    have : Fact p.Prime := ⟨w⟩
    apply SigmaPad.universal l p v b s
    · exact ⟨a,a₁.mono fun i y => by rw [y,padicNorm.one]⟩
    · exact ⟨d.map Prod.fst,d₁.mono fun i y => by rw [y.1];exact padicNorm.of_nat _⟩
    exact ⟨d.map Prod.snd,d₁.mono fun i y => by rw [y.2];exact padicNorm.of_nat _⟩
  obtain ⟨Y,w,h⟩ := g 3 (by decide)
  let M i : Model I := ⟨N i^5,L i,Y i,e i,R i⟩
  apply Data.program (M:=M) (W:=W) (o:=o)
  refine ⟨v,.of_forall fun _ => rfl,t,?_,b,d₁,z,g,h,q⟩
  exact (((SigmaRange.base u N).pair m).pair (w.pair (d.pair r))).map
    fun y => (⟨y.1.1^5,y.1.2,y.2.1,y.2.2.1,y.2.2.2⟩ : Model I)

#print axioms run
end
end SigmaDriver
