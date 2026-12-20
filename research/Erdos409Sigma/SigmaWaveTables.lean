import SigmaWaveTransfer

/-! The entire lookup field is unchanged when we fold the label into its level. -/

namespace SigmaWave
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain constants)
open SigmaLookup (lookup Short Small mem_lookup)
open SigmaGenericPair (variableAt)
open SigmaWidePath (Tables)
variable {u : Ultrafilter ℕ} {M L R : ℕ → ℕ} {l : Tendsto M u atTop}
variable {X : Type} {f : ℕ → X} {k : ℕ} {C : ℕ → Finset ℕ} {j n : ℕ}
variable {r : Tendsto R u atTop}

lemma Level.small (a : Level u M L R) (l : Tendsto M u atTop) :
    Small u M L f ↔ Small u R plain f := by
  obtain ⟨d,g⟩ := a.down
  obtain ⟨e,h⟩ := a.up
  constructor
  · apply transfer (d:=fun i _ => d i) l g 1 (by decide)
    filter_upwards [a.lower] with i t
    rw [pow_one]
    exact (Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans t
  apply transfer (d:=fun n j => (e n j,())) (a.top l) _ 6 (by decide) a.bound
  filter_upwards [h] with i v
  rw [v]

lemma Level.tables (a : Level u M L R) (l : Tendsto M u atTop) :
    (lookup l L).toSubfield=Tables (a.top l) := by
  ext x
  change x∈lookup l L ↔ x∈lookup (a.top l) plain
  rw [mem_lookup,mem_lookup]
  exact a.small l

#print axioms Level.small
#print axioms Level.tables
end
end SigmaWave
