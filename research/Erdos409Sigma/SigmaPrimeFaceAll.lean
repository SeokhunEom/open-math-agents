import SigmaResidueTestAll

/-! Contract the normalized volume with two functions to obtain a derivation. -/

namespace SigmaPrimeFace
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
open SigmaPrimeResidue SigmaResidueTest
open SigmaTripleCharts (vertical)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {q a r b z c x y w g : U u} {d : Fin 3 → Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] [CharZero F] {f : Reduction l z F}

def form (d : Fin 3 → Derivation ℚ (U u) (U u)) (g x y w : U u) :=
  g*ordinary d ![x,y,w]

def cross (d : Fin 3 → Derivation ℚ (U u) (U u)) (g y w : U u) :=
  (g*(d 1 y*d 2 w-d 2 y*d 1 w)) • d 0 +
  (g*(d 2 y*d 0 w-d 0 y*d 2 w)) • d 1 +
  (g*(d 0 y*d 1 w-d 1 y*d 0 w)) • d 2

lemma cross_apply : cross d g y w x=form d g x y w := by
  have e : ordinary d ![x,y,w]=(Matrix.of fun i j => d i (![x,y,w] j)).det := by
    unfold ordinary
    congr 1
  rw [form,e,Matrix.det_fin_three]
  simp only [cross,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,Matrix.of_apply]
  norm_num
  ring

lemma cyclic : form d g x y w=form d g w x y := by
  rw [←cross_apply,←cross_apply]
  simp only [cross,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
  ring

lemma cross_left : cross d g y w y=0 := by
  simp only [cross,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
  ring

lemma cross_right : cross d g y w w=0 := by
  simp only [cross,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
  ring

#print axioms cross_apply
#print axioms cyclic
#print axioms cross_left
#print axioms cross_right
end
end SigmaPrimeFace

/-! The two contractions used at a prime preserve regularity on the algebraic closure of the triple. -/

namespace SigmaPrimeFace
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
open SigmaPrimeResidue SigmaResidueTest
open SigmaTripleCharts (vertical)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {q a r b z c x y w g : U u} {d : Fin 3 → Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] [CharZero F] {f : Reduction l z F}

variable {v : Fin 3 → U u}

lemma whole (s : Covered l v d g) (p : x∈Hull v) (t : y∈Hull v) (m : w∈Hull v)
    (h : x∈regular l) (k : y∈regular l) (n : w∈regular l) : form d g x y w∈regular l := by
  apply s.whole
  · intro i
    fin_cases i
    · exact p
    · exact t
    exact m
  intro i
  fin_cases i
  · exact h
  · exact k
  exact n

lemma minor (s : Covered l ![q,a,r] d (r^2*z))
    (e : b*r^2+1=(a+1)*(q^2+q+1)) (t : c*z^2+1=(b+1)*(r^2+r+1)) :
    z*form d (r^2*z) q c r+(2*c)*form d (r^2*z) q z r=(q^2+q+1)*(r^2+r+1) := by
  have x : d 1 q=0 := by simpa using s.1.dual 1 0
  have y : d 1 a=1 := by simpa using s.1.dual 1 1
  have w : d 1 r=0 := by simpa using s.1.dual 1 2
  have h := congrArg (d 1) e
  have k := congrArg (d 1) t
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,x,y,w] at h k
  rw [form,form,vertical s.1,vertical s.1]
  linear_combination (r^2+r+1)*h + r^2*k

lemma phi_reg (p : x∈regular l) : x^2+x+1∈regular l :=
  add_mem (add_mem (pow_mem p _) p) (one_mem _)

#print axioms whole
#print axioms minor
#print axioms phi_reg
end
end SigmaPrimeFace

/-! Successive independent coordinates leave two algebraically independent residues at the third prime. -/

namespace SigmaPrimeFace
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
open SigmaPrimeResidue SigmaResidueTest
open SigmaTripleCharts (vertical)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {q a r b z c x y w g : U u} {d : Fin 3 → Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] [CharZero F] {f : Reduction l z F}

theorem face (s : Covered l ![q,a,r] d (r^2*z))
    (e : b*r^2+1=(a+1)*(q^2+q+1)) (t : c*z^2+1=(b+1)*(r^2+r+1))
    (p : LargePrime l z) (pq : q∈regular l) (pr : r∈regular l) (pc : c∈regular l)
    (k : z∈Hull ![q,a,r]) (m : c∈Hull ![q,a,r])
    (aq : Apart l z (q^2+q+1)) (ar : Apart l z (r^2+r+1)) (f : Reduction l z F) :
    AlgebraicIndependent ℚ (f.red ∘ ![q,r]) := by
  have hq : q∈Hull ![q,a,r] := axis ![q,a,r] 0
  have hr : r∈Hull ![q,a,r] := axis ![q,a,r] 2
  have j := whole s hq m hr pq pc pr
  have w := whole s hq k hr pq p.reg pr
  have o : f.red (form d (r^2*z) q z r)≠0 := by
    have u := congrArg f.red (minor s e t)
    have x : 2*c∈regular l := mul_mem (by norm_num : (2:U _)∈regular l) pc
    rw [f.add (mul_mem p.reg j) (mul_mem x w),f.mul p.reg j,f.mul x w,
        f.mul (phi_reg pq) (phi_reg pr),f.self p] at u
    intro h
    rw [h,mul_zero,zero_mul,zero_add] at u
    exact mul_ne_zero (f.nonzero p aq (phi_reg pq)) (f.nonzero p ar (phi_reg pr)) u.symm
  refine SigmaResidueTest.test ?_ ?_ p k ?_
  · intro i
    fin_cases i
    · exact pq
    exact pr
  · intro i
    fin_cases i
    · exact hq
    exact hr
  intro i
  fin_cases i
  · refine ⟨cross d (r^2*z) z r,⟨cross_left,fun _ n g => ?_⟩,?_,?_⟩
    · rw [cross_apply]
      exact whole s n k hr g p.reg pr
    · intro j h
      fin_cases j
      · exact (h rfl).elim
      exact cross_right
    change f.red (cross d (r^2*z) z r q)≠0
    rw [cross_apply]
    exact o
  refine ⟨cross d (r^2*z) q z,⟨cross_right,fun _ n g => ?_⟩,?_,?_⟩
  · rw [cross_apply]
    exact whole s n hq k g pq p.reg
  · intro j h
    fin_cases j
    · exact cross_left
    exact (h rfl).elim
  change f.red (cross d (r^2*z) q z r)≠0
  rw [cross_apply,←cyclic]
  exact o

#print axioms face
end
end SigmaPrimeFace

/-! At a bounded three-transition window the residue field sees the first two square primes as independent. -/

namespace SigmaPrimeFace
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
open SigmaPrimeResidue SigmaResidueTest
open SigmaTripleCharts (vertical)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {q a r b z c x y w g : U u} {d : Fin 3 → Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] [CharZero F] {f : Reduction l z F}

open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi disjoint)
open SigmaTwoPartials (phi_lift)
open SigmaTripleCharts (axes cover)
open SigmaFourRelation (Three)

variable {Q A R B Z C V J : ℕ → ℕ} {M : ℕ}

theorem window (l : Tendsto N u atTop) (cp : 0< M)
    (p : ∀ᶠ i in u,Three M (N i) (Q i) (A i) (R i) (B i) (Z i) (C i) (V i) (J i))
    (ai : AlgebraicIndependent ℚ (axes u Q A R))
    (f : Reduction l (variableAt u Z) F) :
    AlgebraicIndependent ℚ (f.red ∘ ![variableAt u Q,variableAt u R]) := by
  obtain ⟨d,h⟩ := coordinates ai
  have s := cover l (SigmaEnvelope.constant cp) (p.mono fun _ t => t.toTwo) h
  obtain ⟨k,m⟩ := SigmaFourRelation.next l cp p ai
  have e := SigmaBracketBound.step (p.mono fun _ t => t.e)
  have t := SigmaBracketBound.step (p.mono fun _ t => t.s)
  have j := prime l (p.mono fun _ a => a.s.dst.lq.le) (p.mono fun _ a => a.s.dst.qp)
  apply face s e t j (nat_mem l Q) (nat_mem l R) (nat_mem l C) k m _ _ f
  · rw [←phi_lift]
    exact coprime l (p.mono fun i a => disjoint a.s.dst.qp a.w (Q i))
  rw [←phi_lift]
  exact coprime l (p.mono fun i a => a.s.unit_b.2.symm)

#print axioms window
end
end SigmaPrimeFace
