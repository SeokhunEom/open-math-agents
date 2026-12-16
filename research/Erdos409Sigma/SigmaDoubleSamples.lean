import SigmaDoubleFiberPacket

/-! Encode a sparse affine hash fiber by finitely many natural numbers. -/

namespace SigmaDouble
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
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}

abbrev Sample := ℕ × ℕ × ℕ × ℕ × (Σ m : ℕ,Fin (m+1) → ℕ)
abbrev deg (t : Sample) := t.1
abbrev modulus (t : Sample) := t.2.1
abbrev offset (t : Sample) := t.2.2.1
abbrev slope (t : Sample) := t.2.2.2.1
abbrev Entry (t : Sample) := Fin (t.2.2.2.2.1+1)
abbrev witness (t : Sample) : Entry t → ℕ := t.2.2.2.2.2

structure Uniform (N a q : ℕ → ℕ) (c : ℕ → J) (k K : ℕ) (t : Sample) : Prop where
  common : ∀ i j,N (witness t i)=N (witness t j)
  label : ∀ i j,c (witness t i)=c (witness t j)
  band : ∀ i,Band (N (witness t i)) k K (modulus t)
  off : offset t < modulus t
  small : slope t < modulus t
  line : ∀ i,modulus t ∣ offset t + (a (witness t i) + slope t * q (witness t i))
  sparse : Sparse (input a q ∘ witness t) (deg t) 2

set_option maxHeartbeats 780000 in
lemma samples (g : AlgebraicIndependent (lookup l plain) (coords u (input a q)))
    (a' : Broad u N (input a q)) (s : Small u N plain c)
    (b : ∀ᶠ i in u,∀ j,input a q i j<N i^6) (h : Rule k K)
    {X : Set ℕ} (w : X∈u) (d : ℕ) :
    ∃ t,Uniform N a q c k K t ∧ d=deg t ∧ ∀ i,witness t i∈X := by
  obtain ⟨D,L,p⟩ := h.2 d 2 (by decide)
  obtain ⟨B,bh⟩ := eventually_atTop.1 (p.and (eventually_ge_atTop 1))
  obtain ⟨n,y,j,I,ii,f,z,v,r,t⟩ := fiber_packet g a' s b
    (show X ∩ {i | ∀ j,input a q i j<N i^6}∈u from inter_mem w (Ultrafilter.mem_coe.mp b))
    K D L B
  have bn (i : I) (j : Bool) : (input a q ∘ f) i j ≤ n^6 := by
    rw [← (z i).2]
    exact ((z i).1.1.2 j).le
  obtain ⟨M,R,rr,e,mp,_,ml,mu,mf,_,size,sp,o,C,ob,ct,cs,hc⟩ := (bh n y).1 (input a q ∘ f) v bn r t
  have pos : 0<Fintype.card R := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_pow (by omega : K+2≠0)] at size
    exact (not_lt.mpr size) (bh n y).2
  obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let E : Fin (m+1) ≃ R := (Fintype.equivFinOfCardEq em).symm
  let F := fun i => f (e (E i))
  have level (i) : N (F i)=n := (z (e (E i))).2
  have same (i) : c (F i)=j := (z (e (E i))).1.2
  refine ⟨(d,M,o,C false,⟨m,F⟩),⟨fun i j => (level i).trans (level j).symm,
    fun i j => (same i).trans (same j).symm,?_,ob,cs false,?_,relabel E ((input a q ∘ f) ∘ e) sp⟩,
    rfl,fun i => (z (e (E i))).1.1.1⟩
  · intro i
    change Band (N (F i)) k K M
    rw [level]
    exact ⟨mp,ml,mu,mf⟩
  intro i
  have w' := hc (E i)
  rw [Fintype.sum_bool,ct,one_mul] at w'
  change M ∣ o + (a (F i) + C false * q (F i))
  exact w'

#print axioms samples
end
end SigmaDouble
