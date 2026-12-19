import SigmaTriSelect

/-! The local saving grows with the number of prime variables while the parameters are paid for once. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
variable {I H : Type} [Fintype I] [Fintype H] {X d N₀ : ℕ}
variable {x a y b : I → ℕ} {s : H → ℕ}

lemma floor_log (m : 0 < N₀) (p : 0 < d) (w : ∀ i,N₀ ≤ y i) :
    Fintype.card I * log (N₀:ℝ) - log (d:ℝ) ≤ profit d y := by
  have z : N₀^Fintype.card I ≤ ∏ i, y i := by
    have h := Finset.prod_le_prod (s:=univ) (f:=fun _ => N₀) (g:=y) fun i _ => w i
    simpa only [prod_const,card_univ] using h
  have t : rad d ≤ d :=
    Nat.le_of_dvd p (show rad d ∣ d from UniqueFactorizationMonoid.radical_dvd_self)
  have a := log_le_nat (pow_pos m _) z
  rw [Nat.cast_pow,Real.log_pow] at a
  exact sub_le_sub a (log_le_nat (show 0 < rad d from Nat.radical_pos _) t)

lemma expense {r : I → ℕ} (f : ∀ i,0 < r i) (h : ∀ i,r i ≤ N₀^5) :
    log ((∏ i,r i:ℕ):ℝ) ≤ Fintype.card I * (5*log (N₀:ℝ)) := by
  have b := log_le_nat (prod_pos (s:=univ) fun i _ => f i)
    (prod_le_prod (s:=univ) (g:=fun _ => N₀^5) fun i _ => h i)
  rw [prod_const,card_univ,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at b
  push_cast at b
  simpa only [Nat.cast_prod] using b

#print axioms floor_log
#print axioms expense
end
end SigmaTri
