import SigmaDuneOffer

/-! Evaluate volumes at rational representatives. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}
open SigmaSum
open SigmaDouble (Columns prod_price shared_price expense area by_pairs vars along)
open SigmaVolumeModel SigmaRelativeBudget
variable [Fintype A] [Fintype I]
open SigmaVolumeTest
variable {s : ℕ → A → ℕ} {H : ℕ → ℝ} {δ : ℝ}
open SigmaDouble (lift liftprod)

lemma liftvol (s : ℕ → A → ℚ) (g : ℕ → I → J → ℚ) (t : I → J) :
    volume (lift u s) (fun i t => liftQ u (fun n => g n i t)) t =
      liftQ u (fun n => volume (s n) (g n) t) := by
  unfold volume
  rw [liftprod,liftprod u (fun n i => g n i (t i))]
  rw [liftQ,←mk_inv,←map_mul]
  rfl

lemma volrep (s : ℕ → A → ℕ) (g : I → J → U u) (c : I → J) :
    ∀ᶠ n in u,volume (fun j => (s n j:ℚ)) (fun i t => (g i t).rep n) c=
      (volume (SigmaUltralog.Z u s) g c).rep n := by
  apply mk_eq_iff.mp
  have t := liftvol (u:=u) (fun n j => (s n j:ℚ)) (fun n i j => (g i j).rep n) c
  simp only [liftQ,mk_rep] at t
  exact t.symm

def Scores (f : J → Fin 2 → U u) (g : J → U u) (n : ℕ) (B : ℝ) :=
  ∃ p : Place ℚ → ℝ,∃ C : ℝ,B≤ C ∧ HasMean p C ∧
    ∀ v,∃ t,p v≤ log (v.abv ((g t).rep n))-penalty v (fun k => (f t k).rep n)

#print axioms liftvol
#print axioms volrep
#print axioms Scores
end
end SigmaDune
