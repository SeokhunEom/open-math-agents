import SigmaOrbitSubspace

/-! At every prime ideal each nonzero element has a first derivative outside the ideal. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {P : K → Prop}

omit [CharZero F] in
lemma eigen_mem (h : D x=p • x) : x∈pool D := by
  by_cases u : x=0
  · simp [u]
  exact include_part (show Depth D p x 0 x from
    ⟨by simp,by rw [apply_shift,h,sub_self],u⟩).mem

omit [CharZero F] in
lemma Place.unit (t : Place D P) (e : D x=p • x) (u : x≠0) : ¬P x := by
  intro v
  have k := t.mul (eigen_mem (inv_eigen e)) v
  rw [inv_mul_cancel₀ u] at k
  exact t.proper k

omit [CharZero F] in
lemma Place.scalar (t : Place D P) (k : D x=0) (b : x≠0) : ¬P x :=
  t.unit (p:=0) (by rw [k,zero_smul]) b

omit [CharZero F] in
lemma Place.smul (t : Place D P) (a : F) (h : P x) : P (a • x) := by
  rw [Algebra.smul_def]
  exact t.mul (fixed (D.map_algebraMap a)) h

def Vanishes (D : Derivation F K K) (P : K → Prop) (x : K) (n : ℕ) :=
  (∀ i < n,P (D^[i] x)) ∧ ¬P (D^[n] x)

omit [CharZero F] in
theorem Place.first [IsAlgClosed F] (t : Place D P) (h : x ∈ pool D) (u : x≠0) :
    ∃ n, Vanishes D P x n := by
  by_cases a : ∃ n : ℕ, ¬P (D^[n] x)
  · exact ⟨Nat.find a,fun i hi => not_not.mp (Nat.find_min a hi),Nat.find_spec a⟩
  obtain ⟨V,l,v,c⟩ := held h
  let W : Submodule F K := {
    carrier := {y | y∈V ∧ ∀ n : ℕ,P (D^[n] y)}
    zero_mem' := ⟨V.zero_mem,fun n => by rw [Function.iterate_fixed D.map_zero]; exact t.zero⟩
    add_mem' := by
      rintro y z ⟨m,e⟩ ⟨k,f⟩
      refine ⟨V.add_mem m k,fun n => ?_⟩
      rw [←show ⇑(D.toLinearMap^n) = D^[n] from Module.End.coe_pow _ _]
      rw [map_add,Module.End.coe_pow]
      exact t.add (e n) (f n)
    smul_mem' := by
      rintro a y ⟨m,e⟩
      refine ⟨V.smul_mem _ m,fun n => ?_⟩
      rw [←show ⇑(D.toLinearMap^n) = D^[n] from Module.End.coe_pow _ _]
      rw [map_smul,Module.End.coe_pow]
      exact t.smul a (e n) }
  have b : W ≤ V := fun _ w => w.1
  have j : FiniteDimensional F W := Submodule.finiteDimensional_of_le b
  have r : x∈W := ⟨v,fun n => not_not.mp fun g => a ⟨n,g⟩⟩
  have s : ∀ z∈W,D z∈W := fun z e =>
    ⟨c z e.1,fun n => by rw [←Function.iterate_succ_apply]; exact e.2 _⟩
  obtain ⟨p,z,d,w,i⟩ := find_eigen r u s
  exact (t.unit i w (d.2 0)).elim

#print axioms eigen_mem
#print axioms Place.unit
#print axioms Place.scalar
#print axioms Place.smul
#print axioms Place.first
end
end SigmaOrbit
