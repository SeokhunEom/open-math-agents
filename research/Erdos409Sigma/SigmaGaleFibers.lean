import SigmaGaleSamples

/-! A broad integer has arbitrarily many values even after fixing a short label and a residue. -/

namespace SigmaGale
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
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}

def Cheap (m : ℕ → ℕ) :=
  ∀ d : ℕ,∃ k,∀ᶠ n : ℕ in atTop,(d*(m n+1))^(k+1)≤ n^k

lemma fibers (s : Seed l a) (h : Small u V plain c) (e : Cheap m)
    {r : ℕ → ℕ} (p : ∀ i,r i≤ m (V i)) {X : Set ℕ} (w : X∈u) (d : ℕ) :
    ∃ (n : ℕ) (j : J) (t : ℕ) (S : Finset ℕ),d< S.card ∧
      ∀ x∈S,∃ i∈X,V i=n ∧ c i=j ∧ r i=t ∧ a i=x := by
  let Z (n : ℕ) (j : J) (t : ℕ) := (range (n^6)).filter fun x =>
    ∃ i∈X,V i=n ∧ c i=j ∧ r i=t ∧ a i=x
  by_contra! f
  have b (n j t) : (Z n j t).card≤ d := by
    by_contra! g
    obtain ⟨x,k,w⟩ := f n j t (Z n j t) g
    obtain ⟨i,i₀,v,r,t₀,a₀⟩ := (mem_filter.mp k).2
    exact w i i₀ v r t₀ a₀
  let W (n : ℕ) (j : J) := (range (m n+1)).biUnion (Z n j)
  obtain ⟨k,g⟩ := e d
  have q : ∀ᶠ n : ℕ in atTop,∀ j,(W n j).card^(k+1)≤ n^k := by
    filter_upwards [g] with n v j
    refine (Nat.pow_le_pow_left ?_ _).trans v
    have y := card_biUnion_le_card_mul (range (m n+1)) (Z n j) d (fun i _ => b n j i)
    rwa [card_range,mul_comm] at y
  have z := SigmaDouble.broad_fiber s.broad h W q
  obtain ⟨i,o,t,v⟩ := (z.and (s.range.and (Ultrafilter.mem_coe.mpr w))).exists
  exact o (mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (p i)),
    mem_filter.mpr ⟨mem_range.mpr t,_,v,rfl,rfl,rfl,rfl⟩⟩)

#print axioms Cheap
#print axioms fibers
end
end SigmaGale
