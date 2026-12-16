import SigmaCellLines

/-! Small residue boxes preserve both independent prime coordinates. -/

namespace SigmaCell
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}
open SigmaSharp (Walk belongs source_mem)
open SigmaTables (Partial)
variable {P Q : Partial l} {b z d₀ : ℕ → ℕ} {A R : ℕ → ℕ → ℕ}

lemma source_test (w : Walk a q r b z d₀ P Q)
    (e : Scale u N B c p) (t : Rich u N B c x) (v : Framed u N B c p x)
    (D : Tangent l c) (m : D (variableAt u x)=1)
    (g : ∀ E : Tangent l c,E (variableAt u x)=0 →
      E (variableAt u a)=0 ∧ E (variableAt u q)=0)
    (i : Framed u N B c p a) (j : Framed u N B c p q)
    (k : Framed u N B c p b) (n : Framed u N B c p r)
    (s : Framed u N B c p d₀) (h : Framed u N B c p z) :
    D (variableAt u a)=0 ∧ D (variableAt u q)=0 := by
  apply straight w D _ i j k n s h
  intro y f u₁
  apply twice e v u₁ t D m
  intro E a₁
  obtain ⟨a₂,q₂⟩ := g E a₁
  have c := SigmaSharp.coordinates w.basis f (E.restrictScalars (constants l))
  change E (variableAt _ y)=E (variableAt _ a)*_+E (variableAt _ q)*_ at c
  rwa [a₂,q₂,zero_mul,zero_mul,zero_add] at c

theorem independent (w : Walk a q r b z d₀ P Q)
    (e : Scale u N B c p) (f : Budget u N B c) (t : Broad u N (plus q a))
    (i : Framed u N B c p a) (j : Framed u N B c p q)
    (k : Framed u N B c p b) (n : Framed u N B c p r)
    (s : Framed u N B c p d₀) (h : Framed u N B c p z) :
    AlgebraicIndependent (localField l c) (pair u a q) := by
  by_contra g
  have v : Rich u N B c (plus q a) := f.rich t
  by_cases m : Small u N c a
  · obtain ⟨D,d⟩ := movable (x:=q) (c:=c) l (fun t => v.not_small e.large l (t.pair m))
    have x := source_test w e (free (reversed g) d v) j D d
      (fun E a => ⟨frozen (reversed g) d E a,a⟩) i j k n s h
    exact one_ne_zero (d.symm.trans x.2)
  obtain ⟨D,d⟩ := movable l m
  have x := source_test w e (free g d v.swap) i D d
    (fun E a => ⟨a,frozen g d E a⟩) i j k n s h
  exact one_ne_zero (d.symm.trans x.1)

#print axioms source_test
#print axioms independent
end
end SigmaCell
