import SigmaHashPigeon

/-! Points with sufficiently many sample collisions satisfy one nonzero polynomial over the rationals. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

omit [Fintype I] in
lemma force (x : I → H → ℕ) (u : ∀ i j,x i j ≤ B^E)
    (hb : 1 < B) (hd : 0 < D) (hc : (D+1)^Fintype.card H ≤ B) (h : Large P B)
    (A : Finset I) (v : scale H E*A.card < (D+1)^Fintype.card H) :
    ∃ q : MvPolynomial H ℚ, q ∈ restrictDegree H ℚ D ∧ q ≠ 0 ∧
      ∀ i, scale H E*D ≤ marks (fun p => residue p x) P A i →
        aeval (point (x i)) q = 0 := by
  obtain ⟨f,g,t,l⟩ := pigeon x u hb hd hc A v
  obtain ⟨q,b,n,y⟩ := interpolate t
  refine ⟨q,b,n,fun i m => y _ ?_⟩
  let S := P.filter fun p => Seen (residue p x) A i
  have a : Large S B := fun p hp => h p (mem_filter.mp hp).1
  refine certify hb a m (score_lt _ f hd hb hc (u i)) (score_lt _ g hd hb hc (u i)) ?_
  intro p hp
  obtain ⟨j,k,_,w⟩ := (mem_filter.mp hp).2
  have e (z) : (x i z : ZMod p) = x j z := congrFun w z
  rw [score_mod f e,score_mod g e,l j k]

#print axioms force
end
end SigmaSieveHash
