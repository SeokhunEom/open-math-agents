import SigmaTriExist
import SigmaDoubleLabels

/-! Encode precisely the pulled labels into an independent tuple of positive integer parameters. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → Slot → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}

lemma Samples.accounting (e : Samples u v V f T t) (l : Tendsto V u atTop)
    (fin : T.Finite) (i : T ⊆ constants l) :
    ∃ (A : Type) (_ : Fintype A) (s : ℕ → A → ℕ),Accounts e l s := by
  have sm : ∀ c∈pull e.head '' T,c∈small (rate_top (e.top l)) := by
    rintro _ ⟨c,hc,rfl⟩
    exact SigmaDouble.along_map (l:=l) e.head (SigmaTables.mem_constants.mp (i hc)).1
  obtain ⟨A,f,s,w,p,r,q⟩ := SigmaDouble.parameters (l:=e.top l) (fin.image _) sm
  refine ⟨A,f,s,w,p,r,?_⟩
  intro j c hc
  rw [e.same j hc]
  exact q _ ⟨c,hc,rfl⟩

#print axioms Samples.accounting
end
end SigmaTri
