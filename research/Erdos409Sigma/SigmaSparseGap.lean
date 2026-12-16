import SigmaSparsePrime

/-! Dividing a gap in a strip by the common prime gives an integer of arbitrarily small relative height. -/

namespace SigmaLabels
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
open SigmaLinear (Batch slope)
variable {u : Ultrafilter ℕ} {N x y r b p C : ℕ → ℕ}
variable {c : ℕ → Tag} {n d m k e t : ℕ}
variable {o : Bool} {i j l : ℕ}

lemma step {a z P D : ℕ} (s : Sizes e (5*(m+1)) n D) (h : 0<e) (w : 0<n)
    (q : base e (5*(m+1)) n < P) (v : a<z)
    (u : a/Nat.nthRoot e n=z/Nat.nthRoot e n) (g : a%P=z%P) :
    ∃ f : ℕ,0<f ∧ a+P*f=z ∧ f^m≤n := by
  have ma : a ≡ z [MOD P] := g
  obtain ⟨f,y⟩ := (Nat.modEq_iff_dvd' v.le).mp ma
  have p : 0<P := Nat.zero_lt_of_lt q
  have b := (bounds (n:=a) (width h w)).1
  rw [u] at b
  have c := (bounds (n:=z) (width h w)).2
  have r : P*f ≤ Nat.nthRoot e n := by omega
  refine ⟨f,?_,by omega,?_⟩
  · by_contra! t
    rw [show f=0 by omega,mul_zero] at y
    omega
  · have h' : f ≤ (scale e (5*(m+1)) n)^5 :=
      Nat.le_of_mul_le_mul_left ((r.trans s.upper).trans (Nat.mul_le_mul_right _ q.le)) p
    apply (Nat.pow_le_pow_left h' m).trans
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt s.large) (by omega : 5*m≤5*(m+1))).trans s.fit

structure Packet (o : Bool) (k n D m i : ℕ) (x y r b : ℕ → ℕ) (P : ℕ)
    (g : ℕ → ℕ) : Prop where
  start : g 0=i
  pos : 0<P
  big : n≤P^k
  row : ∀ j, SigmaNewton.Row o D n (x (g j)) (y (g j)) (r (g j)) (b (g j))
  gap : ∀ j l,j<l → l≤ m → ∃ f : ℕ,0<f ∧ x (g j)+P*f=x (g l) ∧ f^m≤n
  ty : SigmaArc.Trace P (fun j => (x (g j):ℤ)) (fun j => (y (g j):ℤ))
  tr : SigmaArc.Trace P (fun j => (x (g j):ℤ)) (fun j => (r (g j):ℤ))
  tb : SigmaArc.Trace P (fun j => (x (g j):ℤ)) (fun j => (b (g j):ℤ))

lemma unpack (h : mark c p x y r b j=mark c p x y r b i) :
    c j=c i ∧ p j=p i ∧ x j%p i=x i%p i ∧ y j%p i=y i%p i ∧
      r j%p i=r i%p i ∧ b j%p i=b i%p i := by
  simp only [mark,part,Prod.mk.injEq] at h
  obtain ⟨⟨⟨⟨a,d,q⟩,w⟩,t⟩,z⟩ := h
  rw [d] at q w t z
  exact ⟨a,d,q,w,t,z⟩

#print axioms step
#print axioms unpack
end
end SigmaLabels
