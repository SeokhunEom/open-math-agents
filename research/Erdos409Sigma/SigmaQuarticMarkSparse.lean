import SigmaQuarticMarkExclude
import SigmaCofactorHeight

/-! Uniform power saving for quartic starts admitting another quartic or a marked mixed transition. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Filter
open scoped Classical
open SigmaTables (Broad input constants)
open SigmaGenericPair (pair variableAt)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate)
variable {u : Ultrafilter ℕ} {N X T : ℕ → ℕ}
open SigmaDenominators
open SigmaUltralog (log_nat)
open SigmaBridge (Fit Path)
variable {A Q : ℕ → ℕ} {n x t q a y b : ℕ} {l : Tendsto N u atTop}

def Start (n k : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1^k≤ n^(k+1) ∧ p.2^k≤ n^(k+1) ∧ ∃ a q,Step n p.1 p.2 a q

theorem sparse : SigmaCofactor.SmallLists Start := by
  by_contra w
  obtain ⟨u,N,d,f,l,g,b,h⟩ := SigmaCofactor.compact Start w
  let X := Prod.fst ∘ f
  let T := Prod.snd ∘ f
  have v : Broad u N (input X T) := b.map (fun y => (y true,y false)) (.of_forall fun _ => rfl)
  choose! A Q s using fun i (p : Start (N i) (d i) (f i)) => p.2.2
  have y : ∀ᶠ i in u,Step (N i) (X i) (T i) (A i) (Q i) := h.mono fun i a => s i a
  exact exclude y v
    (SigmaCofactor.small_height l g (y.mono fun _ k => k.top) (h.mono fun _ k => k.1))
    (SigmaCofactor.small_height l g (y.mono fun _ k => k.base) (h.mono fun _ k => k.2.1))

theorem finite : ∃ d L : ℕ,0< d ∧ ∀ n≥ L,∀ S : Finset (ℕ × ℕ),
    (∀ p∈S,Start n d p) → S.card^(d+1)≤ n^d := by
  obtain ⟨d,p,h⟩ := sparse
  obtain ⟨L,m⟩ := eventually_atTop.mp h
  refine ⟨d,L,p,?_⟩
  intro n k S s
  obtain ⟨V,b,f⟩ := m n k
  exact (Nat.pow_le_pow_left (card_le_card (show S⊆V from fun x hx => f _ (s x hx))) _).trans b

#print axioms sparse
#print axioms finite
end
end SigmaQuarticMark
