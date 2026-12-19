import SigmaTriFinite
import SigmaTablesBroad
import SigmaTablesRelation

/-! A broad family of initial states is transcendental over the field of bounded table entries. -/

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

lemma initial (l : Tendsto V u atTop) (b : Broad u V r) :
    Transcendental (constants l) (SigmaUltralog.N u r) := by
  intro t
  have z : Small u V plain (fun n => (r n:ℚ)) :=
    read_mk.mp (SigmaTables.mem_constants.mp (SigmaTables.algebraic t)).2
  have s : Small u V plain r := by
    simpa only [Rat.num_natCast,Int.natAbs_natCast] using z.map (fun q => q.num.natAbs)
  obtain ⟨w,p,e⟩ := s 2
  have v := b 1 (fun n => w n ()) (p.mono fun n g => by simpa using g ())
  obtain ⟨n,h,m⟩ := (v.and e).exists
  exact h m

#print axioms initial
end
end SigmaTri
