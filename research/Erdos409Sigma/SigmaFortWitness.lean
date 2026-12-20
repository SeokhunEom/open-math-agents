import SigmaSequenceResult

/-! An ordered family of axes with positive contributions to the logarithmic Jacobian. -/

namespace SigmaFort
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
open SigmaUltralog hiding source
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaContact (source output G)
open SigmaQuota (earlier fieldAt line Replaces Cells Family primes enters lower)
open SigmaParcel (Affordable Budget Fits price available)
variable {I A : Type} [LinearOrder I]
variable {S T W : Set (U u)} {x c : I → U u} {z : A → U u}
variable {Q R B Y P : I → ℕ → ℕ} {E F : IntermediateField ℚ (U u)}
variable {a b : U u} {q r : ℕ → ℕ} {v : ℝ}

open SigmaQuota (Wins Earns Slot normalized act base value)
open SigmaVolumeModel (Coordinates Hull)
open SigmaSequence (stage desk Fuel)
open SigmaRank (ld)
open ArithmeticJacobian
variable {f : I → Slot → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)} {p : I → ℝ}

structure Track (l : Tendsto M u atTop) (S : Set (U u)) (x : I → U u)
    (d : I → Derivation ℚ (U u) (U u)) (p : I → ℝ) (f : I → Slot → U u) : Prop where
  limited : ∀ i,x i∈small (rate_top l)
  nz : ∀ i,x i≠0
  constant : ∀ i,∀ t∈desk S x i,d i t=0
  norm : ∀ i,d i (x i)=x i
  nonneg : ∀ i,0≤ p i
  mem : ∀ i j,f i j∈stage S x i
  nonzero : ∀ i j,f i j≠0
  active : ∀ i j,ld (d i) (f i j)≠0
  score : ∀ i,∀ᶠ n in u,∃ t,p i*rate M n≤ t ∧
    SigmaIncline.Admits (f i) (fun j => ld (d i) (f i j)) n t

lemma Track.fresh (h : Track l S x d p f) (i : I) : x i∉(desk S x i).acl :=
  SigmaQuota.moves (h.constant i) ((h.norm i).trans_ne (h.nz i))

lemma Track.agree (h : Track l S x d p f) (e : Set.range z⊆S)
    (a : Coordinates (Sum.elim z x) D) (i : I) (j : Slot) (m : f i j∈fieldAt z x i) :
    ld (act x D i) (f i j)=ld (d i) (f i j) := by
  have w : ∀ t∈earlier z x i,d i t=0 :=
    fun t ht => h.constant i t (SigmaSequence.mono e x i ht)
  have b := normalized w (base a i) (h.norm i) (h.nz i) m
  rwa [show ld (act x D i) (x i)=1 by rw [ld,value a,div_self (h.nz i)],mul_one] at b

#print axioms Track
#print axioms Track.fresh
#print axioms Track.agree
end
end SigmaFort
