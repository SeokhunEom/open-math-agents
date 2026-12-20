import SigmaGapsDivide

/-! Original and reduced levels can be reconstructed from each other on short lists. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

lemma close (L : Tendsto N u atTop) (x : Dash u N a) :
    Close u N (cut N a) := by
  have w : ∀ᶠ i in u,N i ≤ cut N a i^2 := by
    simpa only [pow_one] using cuts L x 1
  have y : Tendsto (cut N a) u atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [w,L.eventually (eventually_ge_atTop (m^2))] with i p q
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (q.trans p)
  refine ⟨y,.of_forall fun _ => Nat.div_le_self _ _,w,
    ((base u N).pair (x.small L)).map (fun t => t.1/(t.2+1)),?_,cuts L x⟩
  have d := (x.change w).succ y
  let r := fun i => N i % (a i+1)
  have g : Dash u (cut N a) r :=
    d.mono (.of_forall fun i => (Nat.mod_lt (N i) (Nat.succ_pos (a i))).le)
  have b := (g.small y).pair ((d.small y).pair (base u (cut N a)))
  exact (b.map (fun t => t.1+t.2.1*t.2.2)).congr
    (.of_forall fun i => Nat.mod_add_div (N i) (a i+1))

#print axioms close
end
end SigmaGaps
