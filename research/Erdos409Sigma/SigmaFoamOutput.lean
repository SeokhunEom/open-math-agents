import SigmaFoamSpecialize

/-! The polynomial computed by an integral factorization evaluates to the actual successor in each of the three cases. -/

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

lemma Match.evaluate (h : Match I t b₀ q₀ r₀ U₀ Q R)
    (v : Row L n₀ c₀ b₀ q₀ r₀ y₀ z₀) :
    eval (t:ℤ) (output U₀ Q R)=(c₀:ℤ) := by
  have g : (c₀:ℤ)+1=(b₀+1:ℤ)*eval (t:ℤ) (SigmaTide.part Q R) := by
    rw [v.output,SigmaTide.part]
    rcases v.path with ⟨_,⟨e,k⟩|⟨_,k⟩⟩|k
    · rw [ite_eq_left (h.one.mpr e)]
      have d := k.eq
      rw [one_mul] at d
      have j : (↑(z₀*y₀^2):ℤ)+1=(b₀+1:ℤ)*(q₀^2+(q₀:ℤ)+1) := by exact_mod_cast d
      rw [j]
      simp only [geom,eval_add,eval_mul,eval_one,h.mid]
      ring
    · rw [ite_eq_right (mt h.one.mp k.pq.ne_one),ite_eq_right (mt h.double.mp k.qx.symm)]
      have j : (↑(z₀*y₀^2):ℤ)+1=(b₀+1:ℤ)*SigmaCargo.G (q₀:ℤ)*SigmaCargo.G (r₀:ℤ) := by
        unfold SigmaCargo.G
        exact_mod_cast k.eq
      rw [j]
      simp only [SigmaCargo.G,geom,eval_add,eval_mul,eval_one,h.mid,h.last]
      ring
    rw [ite_eq_right (mt h.one.mp (by rw [k.double];exact k.pq.ne_one)),
      ite_eq_left (h.double.mpr k.double.symm)]
    have j : (↑(z₀*y₀^2):ℤ)+1=(b₀+1:ℤ)*((q₀:ℤ)^4+q₀^3+q₀^2+q₀+1) := by exact_mod_cast k.step
    rw [j]
    simp only [geom,eval_add,eval_mul,eval_one,h.mid]
    ring
  rw [SigmaTide.output,eval_sub,eval_mul,eval_add,h.first,eval_one,←g,add_sub_cancel_right]

#print axioms Match.evaluate
end
end SigmaFoam
