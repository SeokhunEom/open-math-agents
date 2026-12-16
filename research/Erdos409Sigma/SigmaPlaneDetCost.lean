import SigmaPlaneDetRoom

/-! A lower bound on total height of independent integral entries on the prime surface. -/

namespace SigmaPlaneDet
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open Matrix
open SigmaCertificates (Constraint survive)
open SigmaCertificates (Good Chart key Survives args floorP base integral height_bound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ → ι → ℕ} {v : ℕ → K}
variable {t : ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma charts (g : Room l a q) (h : ∀ j,columns u W j∈belongs l a q)
    {e : ι → ℕ} (b : ∀ᶠ i in u,∀ j,W i j ≤ base (N i)^e j) :
    Nonempty (Charts u N a q W) := by
  have a₁ := SigmaRecover.small_base l g.1
  have q₁ := SigmaRecover.small_base l g.2.1
  exact ⟨fun j => Classical.choice (SigmaCertificates.chart a₁ q₁
    (modest l (x:=fun i => W i j) (e:=e j) (b.mono fun _ k => k j)) (h j))⟩

theorem cost [Nonempty ι] (g : Room l a q) (h : ∀ j,columns u W j∈belongs l a q)
    (s : LinearIndependent (constants l) (columns u W))
    {e : ι → ℕ} (b : ∀ᶠ i in u,∀ j,W i j ≤ base (N i)^e j) (t₀ : Weight ι t) :
    252*t ≤ ∑ j,e j := by
  by_contra! y
  obtain ⟨F⟩ := charts g h b
  obtain ⟨p,v,r⟩ := g.2.2 _ (all_ready l F)
  have m := l.eventually (SigmaCertificates.grows.eventually
    (eventually_gt_atTop (max 1 (Fintype.card ι).factorial)))
  obtain ⟨f,z,o,n⟩ := packed F v h s (r.mono fun _ v => ⟨v.1,v.2.2⟩)
    (r.and (b.and m))
  let i := Classical.arbitrary ι
  have d := divisor F f i o (z i).1.1 (fun j => (z j).1.2.2) t₀
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp (z i).2.2
  apply n
  apply vanish _ e _ l₁ l₂ (z i).1.2.1.le y d
  intro j k
  have a : N (f j)=N (f i) := congrArg (fun x => x.1.1) (o j i)
  have w := (z j).2.1 k
  rw [a] at w
  simpa [ints] using (Int.ofNat_le.mpr w)

#print axioms charts
#print axioms cost
end
end SigmaPlaneDet
