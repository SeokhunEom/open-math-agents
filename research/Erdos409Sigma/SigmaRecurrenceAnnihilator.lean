import SigmaRecurrencePowers

/-! Apply the polynomial divisibility result to the ideal of rational polynomial relations on one vector. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

def annihilator (T : Module.End ℚ V) (v : V) : Ideal ℚ[X] where
  carrier := {f | (aeval T f) v=0}
  zero_mem' := by change aeval T (0:ℚ[X]) v=0;simp
  add_mem' := by
    intro x y a b
    change aeval T (x+y) v=0
    rw [map_add,LinearMap.add_apply,show aeval T x v=0 from a,show aeval T y v=0 from b,add_zero]
  smul_mem' := by
    intro r x a
    change aeval T (r*x) v=0
    rw [map_mul,Module.End.mul_apply,show aeval T x v=0 from a,map_zero]

def Order (d : ℕ) (T : Module.End ℚ V) (v : V) :=
  ∃ f : ℚ[X],f ≠ 0 ∧ f.natDegree ≤ d ∧ aeval T f v=0

lemma generalized (o : Order d T v)
    (h : ∀ i : ℕ,0 < i → i ≤ tests d → ∃ P : ℤ[X],Short P ∧ aeval T (stride P i) v=0) :
    (T^d * (T^period d-1)^d) v = 0 := by
  let A := annihilator T v
  let f := Submodule.IsPrincipal.generator A
  have y (g : ℚ[X]) : aeval T g v=0 ↔ f ∣ g := by
    change g ∈ A ↔ _
    exact (congrArg (fun J : Ideal ℚ[X] => g ∈ J) (Ideal.span_singleton_generator A).symm).to_iff.trans
      Ideal.mem_span_singleton
  obtain ⟨g,w,t,a⟩ := o
  have b := (y g).mp a
  have r : f≠0 := by intro s;rw [s,zero_dvd_iff] at b;exact w b
  have m := (y _).mpr (multiple r ((natDegree_le_of_dvd b w).trans t)
    (fun i p j => (h i p j).imp fun _ e => ⟨e.1,(y _).mp e.2⟩))
  rwa [factor,mul_pow,map_mul,aeval_X_pow,map_pow,map_sub,aeval_X_pow,map_one] at m

#print axioms generalized
end
end SigmaRecurrence
