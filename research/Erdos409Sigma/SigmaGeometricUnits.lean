import SigmaGeometricArithmetic

/-! A locally finite geometric sum that is a unit cannot move. -/

namespace SigmaGeometric
noncomputable section
open Finset SigmaOrbit
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F]
variable {D : Derivation F K K} {x z a b r u v : K} {m n : ℕ}

lemma shifted (hx : x ∈ pool D) (ha : a ∈ pool D) (h : a*(∑ i ∈ range n,x^i)=1)
    (e : D u=0) (p : u^n=1) (q : u≠1) :
    ∃ w ∈ pool D,(x-u)*w=1 := by
  let A := ringOf D
  let X : A := ⟨x,hx⟩
  let U : A := ⟨u,fixed e⟩
  have m : X-U ∣ ∑ i ∈ range n,(X^i-U^i) :=
    dvd_sum fun i _ => sub_dvd_pow_sub_pow _ _ i
  obtain ⟨w,l⟩ := m
  have t := congrArg A.val l
  simp only [map_sum,map_sub,map_pow,map_mul,show A.val X=x from rfl,show A.val U=u from rfl,
    sum_sub_distrib] at t
  have z := geom_sum_mul u n
  rw [p,sub_self] at z
  rw [(mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr q),sub_zero] at t
  refine ⟨_,product_mem ha (mem_ring.mp w.property),?_⟩
  change (x-u)*(a*A.val w)=1
  rw [mul_left_comm,←t,h]

lemma anchored (hx : x ∈ pool D) (ha : a ∈ pool D) (h : a*(∑ i ∈ range n,x^i)=1)
    (f : D u=0) (p : u^n=1) (q : u≠1) (g : D v=0) (r : v^n=1)
    (s : v≠1) (j : u≠v) : D x=0 := by
  obtain ⟨y,hy,e⟩ := shifted hx ha h f p q
  obtain ⟨w,hw,b⟩ := shifted hx ha h g r s
  obtain ⟨c,l⟩ := eigen (Submodule.sub_mem _ hx (fixed f)) hy e
  by_contra z
  have d : c≠0 := fun h₀ => z (by simpa [f,h₀] using l)
  apply translated l (left_ne_zero_of_mul_eq_one e) d (show D (u-v)=0 by rw [map_sub,f,g,sub_zero])
    (sub_ne_zero.mpr j) hw
  rw [show x-u+(u-v)=x-v by ring,b]

theorem invariant [IsAlgClosed F] (hn : 2< n)
    (hx : x ∈ pool D) (ha : a ∈ pool D) (h : a*(∑ i ∈ range n,x^i)=1) : D x=0 := by
  let : NeZero (n:F) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨w,g⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F n
  let I := algebraMap F K
  have i : I w≠I (w^2) := by
    intro e
    have k : w^1=w^2 := (pow_one w).trans (I.injective e)
    have t := g.pow_inj (by omega) hn k
    omega
  refine anchored hx ha h (D.map_algebraMap w) ?_ ?_ (D.map_algebraMap (w^2)) ?_ ?_ i
  · rw [←map_pow,g.pow_eq_one,map_one]
  · exact (map_ne_one_iff _ I.injective).mpr (g.ne_one (by omega))
  · rw [←map_pow,pow_right_comm,g.pow_eq_one,one_pow,map_one]
  exact (map_ne_one_iff _ I.injective).mpr (g.pow_ne_one_of_pos_of_lt (by decide) hn)

#print axioms shifted
#print axioms anchored
#print axioms invariant
end
end SigmaGeometric
