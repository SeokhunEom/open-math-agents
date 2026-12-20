import SigmaDunePowers

/-! A mixed transition of a known input either stays in the field or introduces two independent primes. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)

open SigmaVolumeModel SigmaRelativeBudget SigmaVolumeTest
open SigmaDouble (lift Samples Sample index Choice column level shifted modulus offset slope
  Accounts source rationalDer carrier closureOf matches_pair Match)
open SigmaTables (Partial Surface constants input coords plain Broad)
open SigmaLookup (lookup)
open SigmaGenericPair (variableAt pair)
open SigmaCopies (pull pull_at)
open SigmaUltralog (Z)

open IntermediateField hiding normal
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTables (constantField)
open SigmaRank (ld)
open SigmaReef (Triples Single Double Fits Credit)
open SigmaQuota (Cells enters lower Earns)
open SigmaPlace (prime_nz)
open SigmaCargo (Pair normal normal_swap one)
variable {u : Ultrafilter ℕ} {M t x a c q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {E : IntermediateField ℚ (U u)} {D : Derivation ℚ (U u) (U u)}
variable {w : ℕ} {ε : ℝ}

def Outside (E : IntermediateField ℚ (U u)) (a q r : ℕ → ℕ) :=
  N u a∉E ∧ N u q∉E ∧ N u r∉SigmaQuota.line E (N u q)

theorem Seed.mixed (s : Seed l t)
    (g : ∀ᶠ i in u,SigmaHarbor.Mixed 8 (M i) (x i) (a i) (q i) (r i) (y i) (b i))
    (p : N u x∈base l t) :
    (N u a∈base l t ∧ N u q∈base l t ∧ N u r∈base l t ∧ N u b*N u y^2∈base l t) ∨
    (Cells u M a q r y b ∧ Triples u 8 M q a r y b ∧ Outside (base l t) a q r) := by
  have e : normal u q a r∈base l t := by
    rw [N_eq (g.mono fun _ h => h.1)] at p
    simpa only [normal,sq,N_mul] using p
  by_cases z : ∀ᶠ i in u,r i=1 ∧ SigmaCargo.Cell 8 (M i) (q i) (a i) 1 (y i) (b i)
  · have m : N u r=1 := (N_eq (S:=fun _ => 1) (z.mono fun _ k => k.1)).trans (one _)
    rw [normal,m,mul_one] at e
    have d : N u (fun _ => 1)∈base l t := by rw [one];exact one_mem _
    have f : Single u 8 M q a (fun _ => 1) y b := z.mono fun _ k => k.2
    obtain ⟨v,h⟩ := s.single f e d
    refine .inl ⟨h,v,by rw [m];exact one_mem _,?_⟩
    rw [SigmaCargo.advance (L:=id) (V:=M) f,SigmaCargo.out]
    exact sub_mem (mul_mem (mul_mem d (add_mem h (one_mem _)))
      (add_mem (add_mem (pow_mem v _) v) (one_mem _))) (one_mem _)
  have j := (g.and (Ultrafilter.eventually_not.mpr z)).mono fun _ b => b.1.2.resolve_left b.2
  have k : Triples u 8 M q a r y b := j.mono fun _ h => h.2
  have d : Cells u M a q r y b := j.mono fun _ h => h.1
  by_cases dep : N u r∈SigmaQuota.line (base l t) (N u q)
  · exact .inl (s.triple d k e dep)
  have v : N u a∉base l t := fun h => dep (lower _ _ (s.paired k e h).2)
  exact .inr ⟨d,k,v,fun h => v (s.left k.swap ((normal_swap u q a r) ▸ e) h).2,dep⟩

#print axioms Outside
#print axioms Seed.mixed
end
end SigmaDune
