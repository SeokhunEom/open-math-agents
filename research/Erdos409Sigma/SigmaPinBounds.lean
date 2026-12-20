import SigmaPinChoose
import SigmaPackBoxWidth

/-! Uniform width and height comparisons at the near-quintic scale. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}
open SigmaPackBox (Low Fit width)
open SigmaTri (field)
open SigmaQuint (Window origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}

abbrev limit (N : ℕ → ℕ) (d : ℕ) := SigmaQuint.floor d ∘ N
abbrev box (N : ℕ → ℕ) (i : ℕ) := N i^5

lemma rootBound (l : Tendsto N u atTop) (a : 0< d) (v : 4≤ k) :
    ∀ᶠ i in u,width k N i^2 ≤ limit N d i := by
  filter_upwards [l.eventually (eventually_ge_atTop (2^((5*d+1)*2))),
    (SigmaPackBox.wide l (show k≠0 by omega)).eventually (eventually_ge_atTop 1)]
    with i b q
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right q v).trans
    ((Nat.pow_nthRoot_le (.inl (show k≠0 by omega))).trans (SigmaQuint.lower a b))

lemma low (e : SigmaBox.Natural u N x) : Low u (box N) x := by
  obtain ⟨f,h,rfl⟩ := e
  filter_upwards [h,eventually_rep_mk u (fun i => (f i:ℚ))] with i m r
  exact ⟨f i,m,r⟩

lemma den (e : Fit u (box N) K x) :
    ∀ᶠ i in u,(x.rep i).den≤ K i := e.mono fun _ p => p.1

#print axioms rootBound
#print axioms low
#print axioms den
end
end SigmaPin
