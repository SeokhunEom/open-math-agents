import SigmaFoamProgression
import SigmaFoamQuotient
import SigmaFoamTruncate

/-! Reparametrize one algebraically known integer by an integral polynomial of the same degree over a broad integer quotient. -/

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
open SigmaIntegralPaths (within within_deg within_eval within_whole)
open SigmaDenominators (product product_pos product_small scaled)
variable {M p : ℕ → ℕ}

structure Start (l : Tendsto V u atTop) (x : ℕ → ℕ) (k : ℕ)
    (a : ℕ → ℕ) (J : ℕ → ℤ[X]) : Prop where
  seed : Seed l a
  small : Small u V plain J
  deg : ∀ᶠ i in u,(J i).natDegree≤ k
  value : ∀ᶠ i in u,eval (a i:ℤ) (J i)=x i

theorem normalize (s : Seed l a) (h : N u x∈base l a) (m₀ : AtMost l k (N u x)) :
    ∃ M : ℕ → ℕ,Dash u V M ∧ (∀ i,0< M i) ∧
    ∃ J,Start l x k (fun i => a i/M i) J := by
  obtain ⟨f,k₀,e⟩ := SigmaGale.polynomial s h m₀
  obtain ⟨F,r⟩ := realize f
  obtain ⟨D,g,p,b⟩ := common s r (by rw [e];exact m₀.1)
  let G i := within (F i) (a i%D i) (D i)
  let J i := Function.invFun up (G i)
  have y : Small u V plain (fun i => a i%D i) :=
    (g.mono (.of_forall fun i => (Nat.mod_lt _ (p i)).le)).small l
  have z : Small u V plain G := ((r.small.pair y).pair (g.small l)).map
    (fun j => within j.1.1 j.1.2 j.2)
  have v : ∀ᶠ i in u,(F i).eval (a i:ℚ)=(x i:ℚ) := mk_eq_mk.mp ((r.evaluate a).trans e)
  have t : ∀ᶠ i in u,up (J i)=G i := by
    filter_upwards [b,v] with i q d
    exact Function.invFun_eq (f:=up) (show ∃ P,up P=G i from progression (p i) q d)
  refine ⟨D,g,p,J,divides s g p,z.map (Function.invFun up),?_,?_⟩
  · filter_upwards [t,r.degree k₀] with i h b
    rw [←natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective]
    change (up (J i)).natDegree≤ k
    rw [h,show G i=within (F i) (a i%D i) (D i) from rfl,within_deg _ _ (p i)]
    exact b
  filter_upwards [t,v] with i h b
  apply up_eval.mp
  rw [h,show G i=within (F i) (a i%D i) (D i) from rfl,within_eval,Nat.mod_add_div]
  exact b

#print axioms Start
#print axioms normalize
end
end SigmaFoam
