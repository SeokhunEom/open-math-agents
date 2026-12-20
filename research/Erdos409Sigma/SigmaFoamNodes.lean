import SigmaFoamWindow

/-! The nearest rounded real part of a root of a listed polynomial can itself be read from a subpower list. -/

namespace SigmaFoam
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}
open SigmaSail (Row Possible)
open SigmaTide (input output part geom Safe Actual step)
variable {A B D : ℕ → ℤ[X]} {c : ℕ → ℕ}
variable {I J₀ U₀ Q R : ℤ[X]} {L t n₀ c₀ b₀ q₀ r₀ y₀ z₀ : ℕ}
variable {w : ℤ} {ρ : ℝ}
open SigmaRange (Dash)
variable {Y : ℕ → ℕ → ℕ} {C₀ : ℕ → ℤ} {R₀ : ℕ → ℝ}
variable {E : ℕ → ℤ} {v : ℤ}

def nodes (I : ℤ[X]) : Finset ℤ :=
  insert 0 (((I.map (Int.castRingHom ℂ)).roots.toFinset).image (fun z => ⌊z.re⌋))

lemma nodes_card (I : ℤ[X]) : (nodes I).card≤ I.natDegree+1 := by
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  exact card_image_le.trans (Multiset.toFinset_card_le _ |>.trans
    ((card_roots' _).trans natDegree_map_le))

def gap (t : ℕ) (v : ℤ) := ((t:ℤ)-v).natAbs

lemma closest (I : ℤ[X]) (t : ℕ) : ∃ v∈nodes I,∀ w∈nodes I,gap t v≤ gap t w :=
  exists_min_image _ _ ⟨0,mem_insert_self ..⟩

lemma node_small (v : Small u V plain J) (h : ∀ᶠ i in u,(J i).natDegree≤ k)
    (e : ∀ i,E i∈nodes (J i)) : Small u V plain E := by
  let r := fun (_ : ℕ) (P : ℤ[X]) => if P.natDegree≤ k then nodes P else ∅
  apply SigmaTables.branch v r
  · intro n _
    filter_upwards [eventually_ge_atTop ((k+1)^n)] with t b
    intro P
    apply le_trans _ b
    apply Nat.pow_le_pow_left
    unfold r
    split
    next m => exact (nodes_card _).trans (by omega)
    simp
  filter_upwards [h] with i b
  rw [show r (V i) (J i)=nodes (J i) from ite_eq_left b]
  exact e i

#print axioms nodes
#print axioms nodes_card
#print axioms gap
#print axioms closest
#print axioms node_small
end
end SigmaFoam
