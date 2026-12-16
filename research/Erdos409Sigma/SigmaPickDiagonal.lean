import SigmaSavingBound

/-! Choose one sequence passing every test from a countable list, given eventual simultaneous choices for each finite list. -/

namespace SigmaPick
noncomputable section
open Finset Filter MvPolynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type}

lemma diagonal [Countable H] [∀ n,Nonempty (T n)] (l : Tendsto (fun n : ℕ => n) u atTop)
    (P : ∀ n, T n → H → Prop)
    (h : ∀ s : Finset H, ∀ᶠ n in u, ∃ x : T n,∀ i ∈ s, P n x i) :
    ∃ f : ∀ n,T n,∀ i,∀ᶠ n in u,P n (f n) i := by
  let := Encodable.ofCountable H
  let W (k : ℕ) := (range k).preimage (@Encodable.encode H _) Encodable.encode_injective.injOn
  let R (n k : ℕ) := ∃ x : T n, ∀ i ∈ W k,P n x i
  let d (n : ℕ) := Nat.findGreatest (R n) n
  have e (n) : R n (d n) := by
    apply Nat.findGreatest_spec (Nat.zero_le n)
    exact ⟨Classical.arbitrary _,by simp [W]⟩
  choose f hf using e
  refine ⟨f,fun i => ?_⟩
  let k := Encodable.encode i + 1
  filter_upwards [h (W k),l.eventually (eventually_ge_atTop k)] with n b t
  have g : k ≤ d n := Nat.le_findGreatest (show k ≤ n from t) (show R n k from b)
  exact hf n i (mem_preimage.mpr (mem_range.mpr g))

#print axioms diagonal
end
end SigmaPick
