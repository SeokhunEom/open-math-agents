import SigmaShiftTriple
import SigmaPowerOrbit
import SigmaFibresAll

/-! A finite rational relation between monomials gives an integral plane equation. Two univariate specializations certify that the relation is proper. -/

namespace SigmaLong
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
open SigmaShift (Free)
open SigmaGenericPair (atPoint pair column)
open SigmaMoving (series col series_coeff series_deg series_at series_map monoValue)
open SigmaAtlas (Bidegree ZeroAt)
open SigmaFibres (rowQ rowA Proper)
open Polynomial
variable {n m h d k j i : ℕ}
variable {u : Ultrafilter ℕ} {q a N : ℕ → ℕ} {l : Tendsto N u atTop}

abbrev MatrixAt (n : ℕ) := Fin n × Fin n → ℚ

def num (w : MatrixAt n) : Fin n × Fin n → ℤ :=
  (SigmaGenericPair.clear w).choose_spec.choose

lemma num_spec (w : MatrixAt n) :
    ∃ d : ℕ,d≠0 ∧ ∀ t,(num w t:ℚ)=(d:ℚ)*w t :=
  ⟨_,(SigmaGenericPair.clear w).choose_spec.choose_spec⟩

def eqn (w : MatrixAt n) := series (col (num w))

def rowSum (v : Fin n → ℚ) (x : ℕ) := ∑ i,v i*(x:ℚ)^i.val

lemma eqn_bi {w : MatrixAt n} (h : w≠0) : Bidegree (n+1) (eqn w) := by
  refine ⟨?_,Nat.lt_succ_of_le (series_deg _),?_⟩
  · intro a
    obtain ⟨d,dn,t⟩ := num_spec w
    apply h
    funext ⟨i,j⟩
    have e := congrArg (fun P : Polynomial (ℤ[X]) => (P.coeff j.val).coeff i.val) a
    simp only [eqn,col,series_coeff,coeff_zero] at e
    apply (mul_eq_zero.mp (show (d:ℚ)*w (i,j)=0 by rw [←t,e];simp)).resolve_left
    exact_mod_cast dn
  intro j
  by_cases v : j<n
  · rw [show (eqn w).coeff j=col (num w) ⟨j,v⟩ from series_coeff _ ⟨j,v⟩]
    exact Nat.lt_succ_of_le (series_deg _)
  have g (i : Fin n) : j≠i.val := by omega
  simp [eqn,series,finsetSum_coeff,g]

lemma zero {w : MatrixAt n} {x y : ℕ} (e : atPoint w (x,y)=0) : ZeroAt (eqn w) x y := by
  obtain ⟨d,_,t⟩ := num_spec w
  have r : ∑ i,monoValue (x,y) i*num w i=0 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_sum,Int.cast_zero]
    refine Eq.trans ?_ ((congrArg (fun v => (d:ℚ)*v) e).trans (mul_zero _))
    unfold atPoint
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul,t];ring
  rw [←SigmaMoving.value_eq,SigmaLinear.value,SigmaMoving.specialization,series_at] at r
  unfold ZeroAt eqn
  rw [evalEval,series_at,eval_finsetSum]
  simpa only [eval_mul,eval_pow,eval_C,SigmaMoving.params] using r

lemma proper {w : MatrixAt n} {x y : ℕ} (e : atPoint w (x,y)=0) (i j : Fin n)
    (p : rowSum (fun t => w (t,j)) x≠0) (s : rowSum (fun t => w (i,t)) y≠0) :
    Proper (eqn w) x y := by
  obtain ⟨d,nd,t⟩ := num_spec w
  have a : (d:ℚ)≠0 := by exact_mod_cast nd
  refine ⟨zero e,fun _ b => p ?_,fun _ b => s ?_⟩
  · have r := congrArg (fun P : ℤ[X] => P.coeff j.val) b
    simp only [rowQ,eqn,series_map,series_coeff,coeff_zero,coe_evalRingHom,col,series_at] at r
    have v := congrArg (Int.cast (R:=ℚ)) r
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,t,Int.cast_zero] at v
    apply (mul_eq_zero.mp (show (d:ℚ)*rowSum (fun t => w (t,j)) x=0 by
      simpa only [rowSum,Finset.mul_sum,mul_assoc] using v)).resolve_left a
  have r := congrArg (fun P : ℤ[X] => P.coeff i.val) b
  simp only [rowA,eqn,series_at,←map_pow,finsetSum_coeff,coeff_mul_C,col,series_coeff,coeff_zero] at r
  have v := congrArg (Int.cast (R:=ℚ)) r
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,t,Int.cast_zero] at v
  exact (mul_eq_zero.mp (show (d:ℚ)*rowSum (fun t => w (i,t)) y=0 by
    simpa only [rowSum,Finset.mul_sum,mul_assoc] using v)).resolve_left a

#print axioms num_spec
#print axioms eqn_bi
#print axioms zero
#print axioms proper
end
end SigmaLong
