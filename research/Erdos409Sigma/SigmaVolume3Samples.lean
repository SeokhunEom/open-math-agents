import SigmaThirdRatio

/-! Affine selection on three coordinates with common labels. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

def Rule (k K : ℕ) :=
  0 < K ∧ ∀ d c : ℕ,0<c → ∃ D L,∀ᶠ n : ℕ in atTop,
    ∀ {I : Type} [Fintype I] (f : I → Fin 3 → ℕ),
    Function.Injective f → (∀ i j,f i j ≤ n^6) →
    n^K ≤ (Fintype.card I)^(K+1) → SigmaPaint.Sparse f D L →
    SigmaSieveHash.Hashed f 0 n k K d c

abbrev Sample := ℕ × ℕ × ℕ × ℕ × ℕ × (Σ m : ℕ,Fin (m+1) → ℕ)
abbrev deg (t : Sample) := t.1
abbrev modulus (t : Sample) := t.2.1
abbrev offset (t : Sample) := t.2.2.1
abbrev slope (t : Sample) := t.2.2.2.1
abbrev turn (t : Sample) := t.2.2.2.2.1
abbrev Entry (t : Sample) := Fin (t.2.2.2.2.2.1+1)
abbrev witness (t : Sample) : Entry t → ℕ := t.2.2.2.2.2.2

structure Uniform (N : ℕ → ℕ) (a : ℕ → Fin 3 → ℕ) (c : ℕ → J) (k K : ℕ) (t : Sample) : Prop where
  common : ∀ i j,N (witness t i)=N (witness t j)
  label : ∀ i j,c (witness t i)=c (witness t j)
  band : ∀ i,Band (N (witness t i)) k K (modulus t)
  off : offset t < modulus t
  small : slope t < modulus t
  short : turn t < modulus t
  line : ∀ i,modulus t ∣ offset t + (a (witness t i) 0 + (slope t * a (witness t i) 1 + turn t * a (witness t i) 2))
  sparse : Sparse (a ∘ witness t) (deg t) 2

set_option maxHeartbeats 780000 in
lemma samples (g : AlgebraicIndependent (lookup l plain) (coords u (a)))
    (a' : Broad u N (a)) (s : Small u N plain c)
    (b : ∀ᶠ i in u,∀ j,a i j<N i^6) (h : Rule k K)
    {X : Set ℕ} (w : X∈u) (d : ℕ) :
    ∃ t,Uniform N a c k K t ∧ d=deg t ∧ ∀ i,witness t i∈X := by
  obtain ⟨D,L,p⟩ := h.2 d 2 (by decide)
  obtain ⟨B,bh⟩ := eventually_atTop.1 (p.and (eventually_ge_atTop 1))
  obtain ⟨n,y,j,I,ii,f,z,v,r,t⟩ := fiber_packet g a' s b
    (show X ∩ {i | ∀ j,a i j<N i^6}∈u from inter_mem w (Ultrafilter.mem_coe.mp b))
    K D L B
  have bn (i : I) (j : Fin 3) : (a ∘ f) i j ≤ n^6 := by
    rw [← (z i).2]
    exact ((z i).1.1.2 j).le
  obtain ⟨M,R,rr,e,mp,_,ml,mu,mf,_,size,sp,o,C,ob,ct,cs,hc⟩ := (bh n y).1 (a ∘ f) v bn r t
  have pos : 0<Fintype.card R := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_pow (by omega : K+2≠0)] at size
    exact (not_lt.mpr size) (bh n y).2
  obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let E : Fin (m+1) ≃ R := (Fintype.equivFinOfCardEq em).symm
  let F := fun i => f (e (E i))
  have level (i) : N (F i)=n := (z (e (E i))).2
  have same (i) : c (F i)=j := (z (e (E i))).1.2
  refine ⟨(d,M,o,C 1,C 2,⟨m,F⟩),⟨fun i j => (level i).trans (level j).symm,
    fun i j => (same i).trans (same j).symm,?_,ob,cs 1,cs 2,?_,relabel E ((a ∘ f) ∘ e) sp⟩,
    rfl,fun i => (z (e (E i))).1.1.1⟩
  · intro i
    change Band (N (F i)) k K M
    rw [level]
    exact ⟨mp,ml,mu,mf⟩
  intro i
  have w' := hc (E i)
  rw [Fin.sum_univ_three,ct,one_mul,add_assoc] at w'
  change M ∣ o + (a (F i) 0 + (C 1*a (F i) 1+C 2*a (F i) 2))
  exact w'

#print axioms samples
end
end SigmaVolume3
