import SigmaFoamActive
import SigmaFoamOutput
import SigmaTideDegree

/-! Every listed integral polynomial term has an integral factorization compatible with the actual row at a broad seed. -/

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

theorem split (s : Seed l a) (w : Family u V a x (fun i => up (J i)))
    (h : ∀ᶠ i in u,Rough (V i) (x i))
    (g : ∀ᶠ i in u,Row (V i) (x i) (c i) (b i) (q i) (r i) (y i) (z i)) :
    ∀ᶠ i in u,∃ B Q R,Match (J i) (a i) (b i) (q i) (r i) B Q R := by
  obtain ⟨k,d⟩ := w.degree
  have v : ∀ᶠ i in u,x i≤ V i^8 :=
    g.mono fun i t => SigmaSail.Possible.size ⟨_,_,_,_,_,t⟩
  obtain ⟨m,n,o,_⟩ := SigmaGale.process s g (listed s w.small d w.point v)
  obtain ⟨F,p,dp⟩ := family s m
  obtain ⟨G,t,dt⟩ := family s n
  obtain ⟨H,e,de⟩ := family s o
  have eq := w.agree s (p.mul ((t.mul e).mul (t.mul e))) (g.mono fun i y => by
    simpa only [sq] using y.input)
  filter_upwards [eq,h,g,p.point,t.point,e.point,dp,dt,de,e.iff_one s,t.iff_eq s e]
    with i u₀ f v x₁ x₂ x₃ k₁ k₂ k₃ e₁ e₂
  rw [v.input] at f
  exact specialize (by simpa only [sq] using u₀) f x₁ x₂ x₃ k₁ k₂ k₃ e₁ e₂

#print axioms split
end
end SigmaFoam
