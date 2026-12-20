import SigmaSailLevels

/-! Take a sequence of levels with strictly increasing scales and unbounded exponents and radii. -/

namespace SigmaSail
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad)
variable {u : Ultrafilter ℕ} {M H K J x p : ℕ → ℕ}

lemma choose (s : Chain x) (r : Returns x) :
    ∃ M H K J : ℕ → ℕ,StrictMono M ∧ (∀ i,i< H i) ∧ (∀ i,i< K i) ∧
      ∀ i,Level x (M i) (H i) (K i) (J i) := by
  choose M H K J m h k g using level s r
  let t : ℕ → ℕ := Nat.rec 0 (fun _ y => M y)
  have d : StrictMono t := strictMono_nat_of_lt_succ fun i => m (t i)
  exact ⟨M ∘ t,H ∘ t,K ∘ t,J ∘ t,strictMono_nat_of_lt_succ fun i => m (t (i+1)),
    fun i => lt_of_le_of_lt (d.id_le i) (h _),fun i => lt_of_le_of_lt (d.id_le i) (k _),fun _ => g _⟩

def selections (x M H K J : ℕ → ℕ) : Set ℕ :=
  {i | pos i∈starts (M (first i)) (H (first i)^(K (first i)+16)) (H (first i)) x (J (first i))}

lemma dense (d : StrictMono M) (g : ∀ i,Level x (M i) (H i) (K i) (J i)) :
    ¬Thin (M ∘ first) (selections x M H K J) := by
  intro e
  obtain ⟨n,h⟩ := (d.tendsto_atTop.eventually (e 2)).exists
  let A := starts (M n) (H n^(K n+16)) (H n) x (J n)
  have v : Function.Injective (Nat.pair n) := by
    intro i j t
    simpa only [pos,Nat.unpair_pair] using congrArg pos t
  have w := h (A.image (Nat.pair n)) (by
    intro j b
    obtain ⟨i,k,rfl⟩ := mem_image.mp b
    simpa only [selections,first,pos,Set.mem_ofPred_eq,Nat.unpair_pair,Function.comp_apply,and_true]
      using k)
  rw [card_image_of_injective _ v] at w
  exact (g n).2.not_ge w.le

#print axioms choose
#print axioms selections
#print axioms dense
end
end SigmaSail
