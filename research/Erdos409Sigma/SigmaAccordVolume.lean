import SigmaAccordPrice

/-! Evaluation of the combined Jacobian in the ultrafield. -/

namespace SigmaAccord
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
variable {w : ℕ}

section
variable {I T : Type} [Field T]

def volume [Fintype I] (x a d : I → T) (c : I → Chart w) : T :=
  ∏ i, factor (x i) (a i) (d i) (c i)

def weights [Fintype I] (x a d : I → ℕ) :=
  volume (w:=w) (fun i => (x i:ℚ)) (fun i => (a i:ℚ)) (fun i => (d i:ℚ))
end


section
variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a d : K} {s t f : ℕ → ℚ}

lemma transport_point (ex : φ x=liftQ u s) (ea : φ a=liftQ u t)
    (ed : φ d=liftQ u f) (j : Chart w) :
    φ (point x a d j)=liftQ u (fun i => point (s i) (t i) (f i) j) := by
  cases j with
  | base => exact ex
  | left j =>
    have r : φ (a/x)=liftQ u (t/s) := by simp only [map_div₀,ea,ex,liftQ,mk_div]
    exact SigmaCargo.transport_point ex r ed j
  | right j => exact SigmaDuet.transport_point ex ea ed j

lemma transport_factor (ex : φ x=liftQ u s) (ea : φ a=liftQ u t)
    (ed : φ d=liftQ u f) (j : Chart w) :
    φ (factor x a d j)=liftQ u (fun i => factor (s i) (t i) (f i) j) := by
  cases j with
  | base => change φ 1=liftQ u 1;simp
  | left j =>
    have r : φ (a/x)=liftQ u (t/s) := by simp only [map_div₀,ea,ex,liftQ,mk_div]
    exact SigmaCargo.transport_factor ex r ed j
  | right j => exact SigmaDuet.transport_factor ex ea ed j
end

section
variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a d : I → K} {s t f : ℕ → I → ℕ}

lemma transport_volume [Fintype I] (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (ed : ∀ j, φ (d j)=Z u f j) (c : I → Chart w) :
    φ (volume x a d c)=liftQ u (fun i => weights (s i) (t i) (f i) c) := by
  have e : (fun i => weights (s i) (t i) (f i) c)=
      ∏ j, (fun i => factor (s i j:ℚ) (t i j:ℚ) (f i j:ℚ) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [volume,map_prod,e,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact transport_factor (ex j) (ea j) (ed j) (c j)
end

#print axioms transport_point
#print axioms transport_factor
#print axioms transport_volume
end
end SigmaAccord
