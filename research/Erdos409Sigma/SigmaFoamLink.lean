import SigmaFoamSplit

/-! A listed state at a broad point admits a polynomial model of the whole arithmetic transition. -/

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

def Link (I : ℤ[X]) (t x c : ℕ) :=
  eval (t:ℤ) I=(x:ℤ) ∧ ∃ A Q R,Actual t A Q R ∧ input A Q R=I ∧
    eval (t:ℤ) (output A Q R)=(c:ℤ)

theorem link (s : Seed l a) (w : Family u V a x (fun i => up (J i)))
    (h : ∀ᶠ i in u,Rough (V i) (x i)) (g : ∀ᶠ i in u,Possible (V i) (x i) (c i)) :
    ∀ᶠ i in u,Link (J i) (a i) (x i) (c i) := by
  unfold Possible at g
  choose! b q r y z e using fun i (v : ∃ b q r y z,Row (V i) (x i) (c i) b q r y z) => v
  have k : ∀ᶠ i in u,Row (V i) (x i) (c i) (b i) (q i) (r i) (y i) (z i) :=
    g.mono fun i v => e i v
  filter_upwards [w.point,split s w h k,k,l.eventually (eventually_ge_atTop 2)] with i a v f m
  obtain ⟨B,Q,R,j⟩ := v
  exact ⟨up_eval.mp a,B,Q,R,j.actual f m,j.poly,j.evaluate f⟩

lemma Link.ne (h : Link I t n₀ c₀) : I≠0 := by
  obtain ⟨_,A,Q,R,b,rfl,_⟩ := h
  have a := b.a
  have q := b.q
  have r : 0< eval (t:ℤ) R := by
    rcases b.rr with v|v
    · simp [v]
    omega
  intro k
  have e := congrArg (eval (t:ℤ)) k
  rw [SigmaTide.input,eval_zero,eval_mul,eval_pow,eval_mul] at e
  exact (show 0< eval (t:ℤ) A*(eval (t:ℤ) Q*eval (t:ℤ) R)^2 by positivity).ne' e

#print axioms Link
#print axioms link
#print axioms Link.ne
end
end SigmaFoam
