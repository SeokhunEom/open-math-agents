import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H3_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1.H3.R1.H2.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1.H3.R1.H2
-- Credit: @SeokhunEom

/-!
Regard each path of prime bases as a vector. Different paths in a packing
are not proportional, by prime cancellation and the separation at position
zero. Take a maximal subfamily B meeting every plane through zero at most
twice. Every path belongs to a span of an ordered pair from B. Thus the
total size is at most the square of the sparse bound times the plane bound.

The planar part separates algebraic elimination from counting. After
truncating the paths, each position has its own common equation on the
prime pair. The equations have bounded degree, independently of the plane
and the paths. The plane counting step no longer needs a difference space
or a small relation. The sparse part retains the full rank hypotheses.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- Uniform elimination on each moving pair for fixed difference rank and at most two base directions. -/
def H1 : Prop :=
  ∀ R : ℕ, 0 < R → ∃ D : ℕ, 0 < D ∧
    ∀ l k : ℕ, l+D ≤ k →
    ∀ (V : Submodule ℚ (Fin k × Bool → ℚ)) (U : Submodule ℚ (Fin (k+1) → ℚ)),
      Module.finrank ℚ V < R → Module.finrank ℚ U ≤ 2 →
      ∃ P : ℕ → MvPolynomial Bool ℚ, (∀ j ≤ l, P j ≠ 0 ∧ (P j).totalDegree ≤ D) ∧
      ∀ N : ℕ, ∀ a q : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      (fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∈ V →
      (fun i : Fin (k+1) => (q i.val:ℚ)) ∈ U →
      ∀ j ≤ l, MvPolynomial.eval (fun u : Bool => if u then (a j:ℚ) else (q j:ℚ)) (P j) = 0

/-- Count separated paths on a plane, given one common nonzero bounded-degree equation per row. -/
def H2 : Prop :=
  ∀ D : ℕ, 0 < D → ∃ l T : ℕ, 6 ≤ l ∧ ∀ N ≥ T,
    ∀ U : Submodule ℚ (Fin (l+1) → ℚ), Module.finrank ℚ U ≤ 2 →
    ∀ P : ℕ → MvPolynomial Bool ℚ, (∀ j ≤ l, P j ≠ 0 ∧ (P j).totalDegree ≤ D) →
    ∀ A : Finset (ℕ → ℕ),
      (∀ q ∈ A, (fun i : Fin (l+1) => (q i.val:ℚ)) ∈ U ∧ ∃ a : ℕ → ℕ,
      (∀ i ≤ l, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) ∧
      (∀ i < l, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧
      ∀ j ≤ l, MvPolynomial.eval (fun u : Bool => if u then (a j:ℚ) else (q j:ℚ)) (P j) = 0) →
      (∀ q ∈ A, ∀ r ∈ A, q ≠ r →
        ∀ i j : ℕ, i+6 ≤ l → j+6 ≤ l →
          ∃ t ≤ 6, (q (i+t):ℤ)-q i ≠ (r (j+t):ℤ)-r j) →
        A.card^(3*(192*2)) ≤ N

/-- Count a separated family such that each plane through zero contains at most two base vectors. -/
def H3 : Prop :=
  ∀ R : ℕ, 0 < R → ∀ L : ℕ,
    ∃ k T : ℕ, L ≤ k ∧ ∀ N ≥ T, ∀ V : Submodule ℚ (Fin k × Bool → ℚ),
      Module.finrank ℚ V < R →
      (∃ p : ℕ, 1 < p ∧ p^(2*(191+1)) ≤ N ∧
        ∀ e : Fin R → Fin k × Bool, ∃ c b : Fin R → Fin p, c ≠ b ∧
          ∀ v ∈ V, ∑ i, (((c i:ℕ):ℚ)-((b i:ℕ):ℚ))*v (e i) = 0) →
      ∀ A : Finset (ℕ → ℕ),
      (∀ q ∈ A, ∃ a : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) ∧
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧
      (fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∈ V) →
      (∀ q ∈ A, ∀ r ∈ A, q ≠ r →
        ∀ i j : ℕ, i+6 ≤ k → j+6 ≤ k →
          ∃ t ≤ 6, (q (i+t):ℤ)-q i ≠ (r (j+t):ℤ)-r j) →
      (∀ U : Submodule ℚ (Fin (k+1) → ℚ), Module.finrank ℚ U ≤ 2 →
        (A.filter (fun q => (fun i : Fin (k+1) => (q i.val:ℚ)) ∈ U)).card ≤ 2) →
        A.card^(3*(192*2)) ≤ N

section
variable {α E : Type*} [AddCommGroup E] [Module ℚ E]
variable {U : Submodule ℚ E} {N : ℕ}

/-- Two independent vectors in a plane span it. The span of any two vectors has rank at most two. -/
lemma pair_dim (x y : E) :
    Module.finrank ℚ (Submodule.span ℚ ({x,y}:Set E)) ≤ 2 := by
  let t : Fin 2 → E := ![x,y]
  have e : Set.range t={x,y} := by
    rw [Set.pair_comm]
    simp [t,Matrix.range_cons,Matrix.range_empty]
  rw [← e]
  exact (finrank_range_le_card t).trans (by simp)

variable [FiniteDimensional ℚ E]

lemma pair_all {x y : E} (e : Module.finrank ℚ U ≤ 2)
    (hx : x ∈ U) (hy : y ∈ U) (u : y≠0) (a : ∀ t : ℚ, t • y ≠ x) :
    U ≤ Submodule.span ℚ ({x,y}:Set E) := by
  let b : Fin 2 → U := ![⟨x,hx⟩,⟨y,hy⟩]
  have r : LinearIndependent ℚ b := by
    rw [linearIndependent_fin2]
    exact ⟨fun d => u (congrArg Subtype.val d),fun t d => a t (congrArg Subtype.val d)⟩
  have w : Submodule.span ℚ ({⟨x,hx⟩,⟨y,hy⟩}:Set U)=⊤ := by
    have t := r.span_eq_top_of_card_eq_finrank (le_antisymm r.fintype_card_le_finrank
      (by simpa using e))
    rw [Set.pair_comm]
    simpa [b,Matrix.range_cons,Matrix.range_empty] using t
  intro z hz
  have m : (⟨z,hz⟩:U) ∈ Submodule.span ℚ ({⟨x,hx⟩,⟨y,hy⟩}:Set U) := by rw [w]; trivial
  obtain ⟨s,t,v⟩ := Submodule.mem_span_pair.mp m
  exact Submodule.mem_span_pair.mpr ⟨s,t,congrArg Subtype.val v⟩

/-- A maximal set with at most two vectors per plane covers the input by its pair spans. -/
lemma cover (S : Finset α) (f : α → E)
    (nz : ∀ x ∈ S, f x≠0) (ind : ∀ x ∈ S, ∀ y ∈ S, x≠y → ∀ t : ℚ, t • f y ≠ f x) :
    ∃ B ⊆ S, (∀ U : Submodule ℚ E, Module.finrank ℚ U ≤ 2 →
      (B.filter (fun x => f x ∈ U)).card ≤ 2) ∧
      ∀ x ∈ S, ∃ y ∈ B, ∃ z ∈ B, f x ∈ Submodule.span ℚ ({f y,f z}:Set E) := by
  let good (T : Finset α) := ∀ U : Submodule ℚ E, Module.finrank ℚ U ≤ 2 →
    (T.filter (fun x => f x ∈ U)).card ≤ 2
  let D := S.powerset.filter good
  have non : D.Nonempty := ⟨∅,by simp [D,good]⟩
  obtain ⟨B,g,u⟩ := D.exists_max_image Finset.card non
  obtain ⟨b,h⟩ := mem_filter.mp g
  have l := mem_powerset.mp b
  refine ⟨B,l,h,?_⟩
  intro x hx
  by_cases e : x ∈ B
  · exact ⟨x,e,x,e,Submodule.subset_span (by simp)⟩
  have t : ¬ good (insert x B) := by
    intro a
    have r := u (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx l),a⟩)
    rw [card_insert_of_notMem e] at r
    omega
  unfold good at t
  push Not at t
  obtain ⟨U,d,j⟩ := t
  rw [filter_insert] at j
  split at j
  next p =>
    have m : 1 < (B.filter fun a => f a ∈ U).card := by
      have w := card_insert_le x (B.filter fun a => f a ∈ U)
      omega
    obtain ⟨y,hy,z,hz,w⟩ := one_lt_card.mp m
    obtain ⟨by₀,uy⟩ := mem_filter.mp hy
    obtain ⟨bz,uz⟩ := mem_filter.mp hz
    exact ⟨y,by₀,z,bz,pair_all d uy uz (nz z (l bz)) (ind y (l by₀) z (l bz) w) p⟩
  next _ => exact False.elim ((h U d).not_gt j)

/-- Sharing the power budget across the two spanning choices and the plane fibre. -/
lemma plane_count (u : ℕ) (hu : 0 < u) (S : Finset α) (f : α → E)
    (nz : ∀ x ∈ S, f x≠0) (ind : ∀ x ∈ S, ∀ y ∈ S, x≠y → ∀ t : ℚ, t • f y ≠ f x)
    (inside : ∀ U : Submodule ℚ E, Module.finrank ℚ U ≤ 2 →
      (S.filter (fun x => f x ∈ U)).card^(3*u) ≤ N)
    (outside : ∀ B ⊆ S, (∀ U : Submodule ℚ E, Module.finrank ℚ U ≤ 2 →
      (B.filter (fun x => f x ∈ U)).card ≤ 2) → B.card^(3*u) ≤ N) :
    S.card^u ≤ N := by
  obtain ⟨B,b,g,d⟩ := cover S f nz ind
  rcases S.eq_empty_or_nonempty with z|⟨x,hx⟩
  · simp [z, zero_pow hu.ne']
  let T (a : α × α) := S.filter (fun x => f x ∈ Submodule.span ℚ ({f a.1,f a.2}:Set E))
  let J := B ×ˢ B
  have v : S ⊆ J.biUnion T := by
    intro a ha
    obtain ⟨y,c,z,h,m⟩ := d a ha
    exact mem_biUnion.mpr ⟨(y,z),mem_product.mpr ⟨c,h⟩,mem_filter.mpr ⟨ha,m⟩⟩
  obtain ⟨y,c,_⟩ := d x hx
  have a : J.Nonempty := ⟨(y,y),mem_product.mpr ⟨c,c⟩⟩
  obtain ⟨j,_,h⟩ := J.exists_max_image (fun t => (T t).card) a
  let M := max B.card (T j).card
  have k : M^(3*u)≤ N := by
    rcases max_choice B.card (T j).card with t|t
    · unfold M
      rw [t]
      exact outside B b g
    · unfold M
      rw [t]
      unfold T
      exact inside _ (pair_dim (f j.1) (f j.2))
  have e : S.card ≤ M^3 := calc
    _ ≤ (J.biUnion T).card := card_le_card v
    _ ≤ ∑ i ∈ J, (T i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ J, M := sum_le_sum (fun i r => (h i r).trans (le_max_right _ _))
    _ = B.card*B.card*M := by rw [sum_const,smul_eq_mul];rw [show J=B ×ˢ B from rfl,card_product]
    _ ≤ M*M*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
    _ = M^3 := by ring
  rw [pow_mul M 3 u] at k
  exact (Nat.pow_le_pow_left e u).trans k
end

/-- Distinct separated prime sequences define distinct projective directions. -/
lemma directions {k : ℕ} (h : 6 ≤ k) (A : Finset (ℕ → ℕ))
    (p : ∀ q ∈ A, ∀ i ≤ 6, (q i).Prime)
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i ≤ 6, (x i:ℤ)-x 0 ≠ (y i:ℤ)-y 0) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ r : ℚ, r • (fun i:Fin (k+1) => (y i.val:ℚ)) ≠
      (fun i : Fin (k+1) => (x i.val:ℚ)) := by
  intro x hx y hy d r e
  obtain ⟨i,hi,a⟩ := sep x hx y hy d
  have b (j : ℕ) (g : j ≤ 6) : r * y j = (x j:ℚ) :=
    congrFun e (⟨j,by omega⟩ : Fin (k+1))
  have c : x 0 * y i = x i * y 0 := by
    have m : (x 0:ℚ) * y i = x i * (y 0:ℚ) := by
      rw [← b 0 (by decide),← b i hi]
      ring
    exact_mod_cast m
  have u := p x hx 0 (by decide)
  have v := p y hy 0 (by decide)
  by_cases z : x 0 = y 0
  · rw [z,mul_comm (y 0)] at c
    rw [z,Nat.eq_of_mul_eq_mul_right v.pos c.symm] at a
    exact a rfl
  · have f : x 0 ∣ x i * y 0 := c ▸ dvd_mul_right _ _
    have l : x 0 = x i := (Nat.prime_dvd_prime_iff_eq u (p x hx i hi)).mp
      ((u.dvd_mul.mp f).resolve_right (fun t => z ((Nat.prime_dvd_prime_iff_eq u v).mp t)))
    rw [← l] at c
    have w := Nat.eq_of_mul_eq_mul_left u.pos c
    exact a (by rw [l,w];simp)

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H3_R1.H2 := by
  intro equations planar sparse
  intro R r
  obtain ⟨D,d,e⟩ := equations R r
  obtain ⟨l,T,t,b⟩ := planar D d
  obtain ⟨k,W,w,g⟩ := sparse R r (l+D)
  have h : 6 ≤ k := by omega
  refine ⟨k,max T W,h,?_⟩
  intro N n V v small A paths sep
  let f (q : ℕ → ℕ) : Fin (k+1) → ℚ := fun i => (q i.val:ℚ)
  have p : ∀ q ∈ A, ∀ i ≤ 6, (q i).Prime := by
    intro q hq i hi
    obtain ⟨a,s,_⟩ := paths q hq
    exact (s i (by omega)).2.1
  have nz (q) (hq : q ∈ A) : f q ≠ 0 := by
    intro c
    have u : (q 0:ℚ) = 0 := congrFun c 0
    exact (p q hq 0 (by decide)).ne_zero (Nat.cast_eq_zero.mp u)
  have ind := directions h A p (by
    intro x hx y hy z
    simpa only [zero_add] using sep x hx y hy z 0 0 h h)
  refine plane_count (192*2) (by decide) A f nz ind ?_ ?_
  · intro U u
    obtain ⟨P,s,m⟩ := e l k w V U v u
    let F : (Fin (k+1) → ℚ) →ₗ[ℚ] (Fin (l+1) → ℚ) :=
      LinearMap.pi fun i => LinearMap.proj (⟨i.val,by omega⟩ : Fin (k+1))
    have z : Module.finrank ℚ (U.map F) ≤ 2 := (Submodule.finrank_map_le F U).trans u
    apply b N (by omega) (U.map F) z P s
    · intro q hq
      obtain ⟨a,c,o,y⟩ := paths q (mem_filter.mp hq).1
      have qU := (mem_filter.mp hq).2
      exact ⟨⟨f q,qU,rfl⟩,a,fun i hi => c i (by omega),fun i hi => o i (by omega),
        m N a q c o y qU⟩
    · intro x hx y hy z i j hi hj
      exact sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z i j (by omega) (by omega)
  · intro B s y
    exact g N (by omega) V v small B (fun x hx => paths x (s hx))
      (fun x hx z hz => sep x (s hx) z (s hz)) y

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H3_R1_H2_R1
