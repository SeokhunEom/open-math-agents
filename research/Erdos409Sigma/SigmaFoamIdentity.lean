import SigmaFoamListed
import SigmaFoamBound

/-! Two bounded-degree polynomials from subpower lists that agree at the parameter are identical along the ultrafilter. -/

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

lemma zero (s : Seed l a) (w : Small u V plain F) (d : ∀ᶠ i in u,(F i).natDegree< k)
    (g : ∀ᶠ i in u,(F i).eval (a i:ℚ)=0) : ∀ᶠ i in u,F i=0 := by
  by_contra e
  let c (p : ℚ[X]) := if p.natDegree< k then p else 0
  have h : ∀ᶠ i in u,c (F i)=F i := d.mono fun _ t => ite_eq_left t
  have t : Small u V plain (fun i => (a i:ℚ)) := by
    apply SigmaTables.roots (P:=fun i => c (F i)) (m:=k+1)
    · intro i
      unfold c
      split
      · omega
      rw [natDegree_zero];omega
    · exact fun j => w.map (fun f => (c f).coeff j)
    · filter_upwards [h,Ultrafilter.eventually_not.mpr e] with i v m
      rwa [v]
    filter_upwards [h,g] with i v m
    rw [v,IsRoot,m]
  apply s.not_small
  simpa using t.map (fun r => r.num.natAbs)

lemma identity (s : Seed l a) (h : Small u V plain F) (w : Small u V plain G)
    (d : ∀ᶠ i in u,(F i).natDegree< k) (e : ∀ᶠ i in u,(G i).natDegree< n)
    (g : ∀ᶠ i in u,(F i).eval (a i:ℚ)=(G i).eval (a i:ℚ)) : F =ᶠ[u] G := by
  have v : ∀ᶠ i in u,(F i-G i).natDegree< max k n := by
    filter_upwards [d,e] with i p q
    exact (natDegree_sub_le ..).trans_lt (by omega)
  have q := zero s ((h.pair w).map (fun x => x.1-x.2)) v
    (g.mono fun i t => by rw [eval_sub,t,sub_self])
  exact q.mono fun _ t => sub_eq_zero.mp t

#print axioms zero
#print axioms identity
end
end SigmaFoam
