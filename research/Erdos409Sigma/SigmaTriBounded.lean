import SigmaTriExist
import SigmaDoubleLabels

/-! Uniform height bounds on all initial values and prime axes in independent copies. -/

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

lemma bounded_items {e : Samples u v V (items r x) T t} (z : Accounts e l s)
    (h : Pattern u V L r x a y b) (g : Fin m → Choice t) :
    ∀ j,Sum.elim (Z v (start (fun i => index t (g i)) s r))
      (Z v (array (fun i => index t (g i)) x)) j∈small (rate_top (e.top l)) := by
  have k (i : Fin m) (j : Slot) :
      SigmaUltralog.N v (fun n => items r x (index t (g i) n) j)∈small (rate_top (e.top l)) := by
    apply SigmaDouble.nat_small (k:=5) (e.top l)
    filter_upwards [(e.projects (g i)).eventually h.bound] with n hn
    rw [←e.scale (g i)]
    exact hn j
  rintro ((j|i)|w)
  · exact z.bounded j
  · exact k i none
  exact k (ofLex w).1 (some (ofLex w).2)

#print axioms bounded_items
end
end SigmaTri
