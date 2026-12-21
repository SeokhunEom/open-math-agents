import Mathlib

/-! Comparison of two valuations by spectral separation and finite-dimensional differential descent. -/

/-! A valuation trivial on the scalars has only finitely many levels on a finite-dimensional subspace. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}

def Flat (v : Valuation K ℝ≥0) (C : Subfield K) : Prop :=
  ∀ x : K, x ∈ C → x ≠ 0 → v x = 1

omit [CharZero K] in
lemma Flat.scale (h : Flat v C) (a : C) (x : K) : v (a • x) ≤ v x := by
  change v ((a:K)*x) ≤ _
  by_cases f : (a:K) = 0
  · simp [f]
  rw [map_mul,h _ a.property f,one_mul]

def sectionAt (h : Flat v C) (t : ℝ≥0) : Submodule C K where
  carrier := {x | v x ≤ t}
  zero_mem' := by simp
  add_mem' := fun ha hb => v.map_add_le ha hb
  smul_mem' := fun a x hx => (h.scale a x).trans hx

omit [CharZero K] in
theorem Flat.levels (h : Flat v C) (W : Submodule C K) [FiniteDimensional C W] :
    (v '' (W : Set K)).Finite := by
  let L := fun t => W ⊓ sectionAt h t
  have le (t : ℝ≥0) : L t ≤ W := inf_le_left
  have step {s t : ℝ≥0} (ht : t ∈ v '' (W : Set K)) (p : s < t) :
      finrank C (L s) < finrank C (L t) := by
    let := Submodule.finiteDimensional_of_le (le t)
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (fun x hx => ⟨hx.1, le_trans (show v x ≤ s from hx.2) p.le⟩) ?_
    obtain ⟨x,hx,rfl⟩ := ht
    exact fun b => not_le.mpr p (b (show x ∈ L (v x) from ⟨hx,show v x ≤ v x from le_rfl⟩)).2
  apply Set.Finite.of_injOn (f := fun t => finrank C (L t)) ?_ ?_
    (Set.finite_Iic (finrank C W))
  · intro t _
    exact Submodule.finrank_mono (le t)
  · intro s hs t ht e
    exact le_antisymm (le_of_not_gt fun p => (step hs p).ne e.symm)
      (le_of_not_gt fun p => (step ht p).ne e)

#print axioms Flat.scale
#print axioms Flat.levels
end
end SigmaPlume

/-! A finite collection of multipliers acting on a linear space. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}

def step (A : Finset K) (W : Submodule C K) : Submodule C K :=
  Submodule.span C {x | ∃ a ∈ A, ∃ z ∈ W, a*z=x}

omit [CharZero K] in
lemma enter (ha : a ∈ A) (hx : x ∈ W) : a*x ∈ step A W :=
  Submodule.subset_span ⟨a,ha,x,hx,rfl⟩

omit [CharZero K] in
lemma step_le (h : ∀ a ∈ A, ∀ x ∈ W, a*x ∈ P) : step A W ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,y,c,rfl⟩
  exact h a b y c

omit [CharZero K] in
lemma step_fg (A : Finset K) (h : W.FG) : (step A W).FG := by
  obtain ⟨S,hs,rfl⟩ := Submodule.fg_def.mp h
  refine Submodule.fg_def.mpr ⟨Set.image2 (· * ·) (A : Set K) S,
    Set.Finite.image2 _ A.finite_toSet hs, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,x,hx,rfl⟩
    exact enter ha (Submodule.subset_span hx)
  · apply step_le
    intro a ha x hx
    let T := Submodule.span C (Set.image2 (· * ·) (A : Set K) S)
    change a*x ∈ T
    refine Submodule.span_induction (p := fun y _ => a*y ∈ T) ?_ (by simp) ?_ ?_ hx
    · exact fun y hy => Submodule.subset_span ⟨a,ha,y,hy,rfl⟩
    · intro y z _ _ h k
      rw [mul_add]
      exact T.add_mem h k
    · intro c y _ h
      rw [mul_smul_comm]
      exact T.smul_mem c h

omit [CharZero K] in
lemma propagate (h : Flat v C) (b : ∀ a ∈ A, v a ≤ r)
    (p : W ≤ P ⊔ sectionAt h t) : step A W ≤ step A P ⊔ sectionAt h (r*t) := by
  apply step_le
  intro a ha x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (p hx)
  rw [mul_add]
  refine Submodule.mem_sup.mpr ⟨_,enter ha hy,a*z,?_,rfl⟩
  change v (a*z) ≤ r*t
  rw [map_mul]
  exact mul_le_mul' (b a ha) (show v z ≤ t from hz)

#print axioms enter
#print axioms step_le
#print axioms step_fg
#print axioms propagate
end
end SigmaPlume

/-! Iteration of a strict contraction gives a finite set of values above each threshold. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}

omit [CharZero K] in
lemma approximate (h : Flat v C) (p : P.FG) (inc : W ≤ P ⊔ step A W)
    (b : ∀ a ∈ A, v a ≤ r) (u : W ≤ sectionAt h t) (n : ℕ) :
    ∃ Q : Submodule C K, Q.FG ∧ W ≤ Q ⊔ sectionAt h (r^n*t) := by
  induction n with
  | zero =>
    refine ⟨⊥,Submodule.fg_bot,?_⟩
    simpa using u
  | succ n ih =>
    obtain ⟨Q,g,j⟩ := ih
    refine ⟨P ⊔ step A Q,p.sup (step_fg A g),?_⟩
    rw [pow_succ',mul_assoc,sup_assoc]
    exact inc.trans (sup_le_sup_left (propagate h b j) _)

omit [CharZero K] in
theorem finite_upper (h : Flat v C) (p : P.FG) (inc : W ≤ P ⊔ step A W)
    (b : ∀ a ∈ A, v a < 1) (u : W ≤ sectionAt h t) {δ : ℝ≥0} (g : 0 < δ) :
    {d | ∃ x ∈ W, v x = d ∧ δ ≤ d}.Finite := by
  let r := A.sup fun a => v a
  have s : r < 1 := (Finset.sup_lt_iff (by simp : (⊥:ℝ≥0) < 1)).mpr b
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (div_pos g (show 0 < t+1 by positivity)) s
  have f : r^n*t < δ := (mul_le_mul' le_rfl (show t ≤ t+1 by simp) : r^n*t ≤ r^n*(t+1)).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < t+1)).mp k)
  obtain ⟨Q,c,q⟩ := approximate h p inc (r:=r) (fun _ a => Finset.le_sup (f:=v) a) u n
  let _ : FiniteDimensional C Q := Module.Finite.iff_fg.mpr c
  apply (h.levels Q).subset
  rintro d ⟨x,hx,rfl,m⟩
  obtain ⟨y,hy,z,hz,val⟩ := Submodule.mem_sup.mp (q hx)
  refine ⟨y,hy,v.map_eq_of_sub_lt ?_⟩
  rw [←val,show y - (y+z) = -z by ring,v.map_neg,val]
  exact lt_of_le_of_lt (show v z ≤ r^n*t from hz) (f.trans_le m)

#print axioms approximate
#print axioms finite_upper
end
end SigmaPlume

/-! Differential stability for a span of iterates and its finite translates. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}

def Fixed (D : Derivation ℚ K K) (C : Subfield K) : Prop :=
  ∀ c ∈ C, D c = 0

def Stable (D : Derivation ℚ K K) (W : Submodule C K) : Prop :=
  ∀ x ∈ W, D x ∈ W

def Eigen (D : Derivation ℚ K K) (C : Subfield K) (a : K) : Prop :=
  ∃ c ∈ C, D a = c*a

lemma Fixed.scale (h : Fixed D C) (c : C) (x : K) :
    D (c • x) = c • D x := by
  change D ((c:K)*x) = (c:K)*D x
  rw [D.leibniz, h _ c.property, smul_eq_mul,smul_zero,add_zero]

lemma Fixed.move (h : Fixed D C) {S : Set K}
    (f : ∀ a ∈ S, D a ∈ W) (g : x ∈ Submodule.span C S) : D x ∈ W := by
  refine Submodule.span_induction (p := fun y _ => D y ∈ W) f (by simp) ?_ ?_ g
  · intro a b _ _ p q
    rw [map_add]
    exact W.add_mem p q
  · intro a b _ k
    rw [h.scale]
    exact W.smul_mem _ k

lemma Stable.step (h : Stable D W) (f : Fixed D C)
    (e : ∀ a ∈ A, Eigen D C a) : Stable D (SigmaPlume.step A W) := by
  intro x hx
  apply f.move _ hx
  rintro _ ⟨a,ha,y,hy,rfl⟩
  obtain ⟨c,hc,t⟩ := e a ha
  rw [D.leibniz, smul_eq_mul,smul_eq_mul,t,show y*(c*a)=c*(a*y) by ring]
  exact Submodule.add_mem _ (enter ha (h _ hy))
    ((SigmaPlume.step A W).smul_mem (⟨c,hc⟩:C) (enter ha hy))

def orbit (D : Derivation ℚ K K) (C : Subfield K) (x : K) : Submodule C K :=
  Submodule.span C (Set.range (fun i : ℕ => D^[i] x))

lemma at_orbit (D : Derivation ℚ K K) (C : Subfield K) (x : K) (i : ℕ) :
    D^[i] x ∈ orbit D C x := Submodule.subset_span ⟨i,rfl⟩

lemma Fixed.orbit (h : Fixed D C) (x : K) : Stable D (SigmaPlume.orbit D C x) := by
  intro y hy
  apply h.move _ hy
  rintro _ ⟨i,rfl⟩
  simpa only [Function.iterate_succ_apply'] using at_orbit D C x (i+1)

lemma Stable.contains (h : Stable D W) (hx : x ∈ W) : orbit D C x ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change D^[i] x ∈ W
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply'];exact h _ ih

#print axioms Fixed.scale
#print axioms Fixed.move
#print axioms Stable.step
#print axioms at_orbit
#print axioms Fixed.orbit
#print axioms Stable.contains
end
end SigmaPlume

/-! A relation with strictly smaller eigenvector coefficients bounds the large values in the orbit. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}

def initial (D : Derivation ℚ K K) (C : Subfield K) (x : K) (m : ℕ) : Submodule C K :=
  Submodule.span C ((fun i : ℕ => D^[i] x) '' (Set.Iio m))

lemma initial_fg (D : Derivation ℚ K K) (C : Subfield K) (x : K) (m : ℕ) :
    (initial D C x m).FG := Submodule.fg_span ((Set.finite_Iio m).image _)

lemma early (D : Derivation ℚ K K) (C : Subfield K) (x : K) (h : n < m) :
    D^[n] x ∈ initial D C x m := Submodule.subset_span ⟨n,h,rfl⟩

lemma reduce_orbit (f : Fixed D C) (e : ∀ a ∈ A, Eigen D C a)
    (p : D^[m] x ∈ initial D C x m ⊔ step A (orbit D C x)) :
    orbit D C x ≤ initial D C x m ⊔ step A (orbit D C x) := by
  let U := initial D C x m
  let V := step A (orbit D C x)
  have base (i : ℕ) (h : i ≤ m) : D^[i] x ∈ U ⊔ V := by
    rcases h.eq_or_lt with rfl|g
    · exact p
    · exact Submodule.mem_sup_left (early D C x g)
  have r : Stable D (U ⊔ V) := by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (((f.orbit x).step f e) b hb))
    apply f.move _ ha
    rintro _ ⟨i,hi,rfl⟩
    simpa only [Function.iterate_succ_apply'] using base (i+1) hi
  exact r.contains (base 0 (Nat.zero_le _))

lemma bound_orbit (h : Flat v C) (p : ∀ y, v (D y) ≤ v y) (x : K) :
    orbit D C x ≤ sectionAt h (v x) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change v (D^[i] x) ≤ v x
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (p _).trans ih

theorem high_orbit (h : Flat v C) (f : Fixed D C) (l : ∀ y, v (D y) ≤ v y)
    (e : ∀ a ∈ A, Eigen D C a) (s : ∀ a ∈ A, v a < 1)
    (p : D^[m] x ∈ initial D C x m ⊔ step A (orbit D C x)) :
    {d | ∃ y ∈ orbit D C x, v y = d ∧ 1 ≤ d}.Finite :=
  finite_upper h (initial_fg ..) (reduce_orbit f e p) s (bound_orbit h l x) one_pos

#print axioms initial_fg
#print axioms early
#print axioms reduce_orbit
#print axioms bound_orbit
#print axioms high_orbit
end
end SigmaPlume

/-! Constructing finite stable spaces by lowering the value of an integral element. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}
variable {U V : Submodule F K} {R : Subring K}

def Local (D : Derivation ℚ K K) (F : Subfield K) (x : K) : Prop :=
  ∃ U : Submodule F K, U.FG ∧ Stable D U ∧ x ∈ U

lemma local_zero (D : Derivation ℚ K K) (F : Subfield K) : Local D F 0 := by
  refine ⟨⊥,Submodule.fg_bot,?_,Submodule.zero_mem _⟩
  rintro y hy
  rw [show y = 0 from hy,map_zero]
  exact Submodule.zero_mem _

lemma Local.add (g : Local D F x) (h : Local D F y) : Local D F (x+y) := by
  obtain ⟨U,hf,hs,hx⟩ := g
  obtain ⟨V,pf,ps,hy⟩ := h
  refine ⟨U ⊔ V,hf.sup pf,?_,Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩⟩
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hs _ ha,_,ps _ hb,rfl⟩

lemma Local.mul_eigen (h : Local D F x) (e : Eigen D F a) (f : Fixed D F) :
    Local D F (a*x) := by
  obtain ⟨U,g,s,j⟩ := h
  have z : ∀ b ∈ ({a} : Finset K), Eigen D F b := by simpa
  exact ⟨_,step_fg {a} g,s.step f z,enter (mem_singleton_self _) j⟩

lemma Local.lift (f : Fixed D F) (ha : a ∈ F) (k : Local D F (D x-a*x)) :
    Local D F x := by
  obtain ⟨U,g,s,j⟩ := k
  let V : Submodule F K := U ⊔ Submodule.span F {x}
  have hx : x ∈ V := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have dx : D x ∈ V := by
    have l : a*x ∈ V := V.smul_mem (⟨a,ha⟩:F) hx
    simpa only [sub_add_cancel] using V.add_mem (Submodule.mem_sup_left j) l
  refine ⟨V,g.sup (Submodule.fg_span_singleton _),?_,hx⟩
  intro y hy
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  refine V.add_mem (Submodule.mem_sup_left (s _ hp)) ?_
  exact f.move (by simpa using dx) hq

#print axioms local_zero
#print axioms Local.add
#print axioms Local.mul_eigen
#print axioms Local.lift
end
end SigmaPlume

/-! Successive removal of the leading value stops after finitely many integral elements. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}
variable {U V : Submodule F K} {R : Subring K}

def Separates (D : Derivation ℚ K K) (F : Subfield K) (v : Valuation K ℝ≥0) : Prop :=
  ∀ x : K, x ≠ 0 → ∃ a ∈ F, v (D x-a*x) < v x ∧
    ∀ y : K, v x < v y → v (D y-a*y) = v y

theorem finite_action (s : Stable D W) (inc : F ≤ C) (f : Fixed D F)
    (sep : Separates D F v) (h : ∀ a ∈ F, a ∈ R) (p : ∀ a ∈ R, D a ∈ R)
    (b : ∀ a ∈ R, a ≠ 0 → 1 ≤ v a) (L : Finset ℝ≥0)
    (g : x ∈ W) (j : x ∈ R)
    (range : ∀ z ∈ W, 1 ≤ v z → v z ≤ v x → v z ∈ L) : Local D F x := by
  induction L using Finset.strongInductionOn generalizing x with
  | _ L ih =>
    by_cases e : x = 0
    · rw [e];exact local_zero ..
    obtain ⟨a,ha,d,_⟩ := sep x e
    have xL := range x g (b _ j e) le_rfl
    have hax : a*x ∈ W := W.smul_mem (⟨a,inc ha⟩:C) g
    refine Local.lift f ha (ih _ (Finset.erase_ssubset xL) (W.sub_mem (s _ g) hax)
      (R.sub_mem (p _ j) (R.mul_mem (h a ha) j)) ?_)
    intro z hz z1 hle
    have m := hle.trans_lt d
    exact mem_erase.mpr ⟨m.ne,range z hz z1 m.le⟩

theorem of_relation (h : Flat v C) (f : Fixed D C) (l : ∀ y, v (D y) ≤ v y)
    (e : ∀ a ∈ A, Eigen D C a) (s : ∀ a ∈ A, v a < 1)
    (q : D^[m] x ∈ initial D C x m ⊔ step A (orbit D C x))
    (inc : F ≤ C) (sep : Separates D F v)
    (i : ∀ a ∈ F, a ∈ R) (p : ∀ a ∈ R, D a ∈ R)
    (b : ∀ a ∈ R, a ≠ 0 → 1 ≤ v a) (g : x ∈ R) : Local D F x := by
  have a := high_orbit h f l e s q
  refine finite_action (f.orbit x) inc (fun y j => f y (inc j)) sep i p b
    a.toFinset (at_orbit D C x 0) g ?_
  intro z hz d _
  exact a.mem_toFinset.mpr ⟨z,hz,rfl,d⟩

#print axioms finite_action
#print axioms of_relation
end
end SigmaPlume

/-! Removing finitely many lower levels does not increase a second valuation. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}
variable {U V : Submodule F K} {R : Subring K}

omit [CharZero K] in
lemma Flat.sub_le (k : Flat w F) (a : K) (ha : a ∈ F) (x z : K) (g : w z ≤ w x) :
    w (z-a*x) ≤ w x := by
  rw [sub_eq_add_neg]
  refine w.map_add_le g ?_
  rw [w.map_neg]
  exact k.scale (⟨a,ha⟩:F) x

theorem remove_tail (u : Stable D U) (p : Stable D V)
    (s : Separates D F v) (k : Flat w F) (b : ∀ a, w (D a) ≤ w a)
    (L : Finset ℝ≥0) (gx : x ∈ U) (gy : y ∈ V)
    (sm : v y < v x) (m : ∀ z ∈ V, z ≠ 0 → v z ≤ v y → v z ∈ L) :
    ∃ z ∈ U, v z = v x ∧ w z ≤ w (x+y) := by
  induction L using Finset.strongInductionOn generalizing x y with
  | _ L ih =>
    by_cases f : y = 0
    · refine ⟨x,gx,rfl,by simp [f]⟩
    obtain ⟨a,ha,t,g⟩ := s y f
    have d := g x sm
    have j : D x-a*x ∈ U := U.sub_mem (u _ gx) (U.smul_mem (⟨a,ha⟩:F) gx)
    have l : D y-a*y ∈ V := V.sub_mem (p _ gy) (V.smul_mem (⟨a,ha⟩:F) gy)
    have h : ∀ z ∈ V, z ≠ 0 → v z ≤ v (D y-a*y) → v z ∈ L.erase (v y) := by
      intro z e n r
      exact mem_erase.mpr ⟨(r.trans_lt t).ne,m z e n (r.trans t.le)⟩
    have he : v (D y-a*y) < v (D x-a*x) := by rw [d]; exact t.trans sm
    obtain ⟨z,hz,ez,bz⟩ := ih _ (erase_ssubset (m y gy f le_rfl)) j l he h
    refine ⟨z,hz,ez.trans d,bz.trans ?_⟩
    rw [show D x-a*x+(D y-a*y)=D (x+y)-a*(x+y) by rw [map_add];ring]
    exact k.sub_le a ha _ _ (b _)

#print axioms Flat.sub_le
#print axioms remove_tail
end
end SigmaPlume

/-! A fixed nonzero leading term survives arbitrary smaller locally finite perturbations at a second place. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}
variable {U V : Submodule F K} {R : Subring K}

omit [CharZero K] in
lemma Flat.bound (k : Flat w F) (g : U.FG) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ z ∈ U, z ≠ 0 → δ ≤ w z := by
  let _ : FiniteDimensional F U := Module.Finite.iff_fg.mpr g
  let S := insert 1 ((k.levels U).toFinset.erase 0)
  have h : S.Nonempty := ⟨1,mem_insert_self ..⟩
  refine ⟨S.min' h,?_,?_⟩
  · have e := S.min'_mem h
    rcases mem_insert.mp e with m|m
    · rw [m];exact one_pos
    · exact pos_iff_ne_zero.mpr (mem_erase.mp m).1
  · intro z hz n
    exact S.min'_le _ (mem_insert_of_mem (mem_erase.mpr
      ⟨(w.ne_zero_iff.mpr n),(k.levels U).mem_toFinset.mpr ⟨z,hz,rfl⟩⟩))

theorem separate (s : Separates D F v) (g : Flat v F)
    (k : Flat w F) (b : ∀ a, w (D a) ≤ w a) (p : Local D F x) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ y : K, Local D F y → v y < v x → δ ≤ w (x+y) := by
  obtain ⟨U,hu,u,xu⟩ := p
  obtain ⟨δ,d,l⟩ := k.bound hu
  refine ⟨δ,d,?_⟩
  rintro y ⟨V,hv,q,yv⟩ h
  let _ : FiniteDimensional F V := Module.Finite.iff_fg.mpr hv
  obtain ⟨z,hz,t,m⟩ := remove_tail u q s k b (g.levels V).toFinset xu yv h
    (fun a ha _ _ => (g.levels V).mem_toFinset.mpr ⟨a,ha,rfl⟩)
  have nz : z ≠ 0 := by
    intro e
    rw [e,map_zero] at t
    exact (not_lt_of_ge zero_le) (h.trans_eq t.symm)
  exact (l z hz nz).trans m

#print axioms Flat.bound
#print axioms separate
end
end SigmaPlume

/-! A series of locally finite elements with terms tending to zero at one valuation cannot vanish only at the other. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}
variable {U V : Submodule F K} {R : Subring K}
open Filter
variable {I : Type} {c : I → K} {a₀ : ℕ → I} {Z : ℕ → K} {f : ℕ → K}

def Vanish (v : Valuation K ℝ≥0) (f : ℕ → K) : Prop :=
  ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in atTop, v (f i) < δ

def sums (f : ℕ → K) (n : ℕ) := ∑ j ∈ range n, f j

omit [CharZero K] in
lemma sums_step (f : ℕ → K) (n : ℕ) : sums f (n+1) = sums f n + f n :=
  Finset.sum_range_succ ..

lemma sums_local (g : ∀ j, Local D F (f j)) (n : ℕ) : Local D F (sums f n) := by
  induction n with
  | zero => simpa only [sums,range_zero,sum_empty] using local_zero D F
  | succ n ih => rw [sums_step]; exact ih.add (g n)

lemma tail (g : ∀ j, Local D F (f j)) {δ : ℝ≥0} (p : 0 < δ)
    (h : ∀ j ≥ m, v (f j) < δ) (mn : m ≤ n) :
    Local D F (sums f n-sums f m) ∧ v (sums f n-sums f m) < δ := by
  induction n, mn using Nat.le_induction with
  | base => rw [sub_self,map_zero];exact ⟨local_zero ..,p⟩
  | succ n e ih =>
    rw [sums_step,add_sub_right_comm]
    exact ⟨ih.1.add (g n),(v.map_add _ _).trans_lt (max_lt ih.2 (h n e))⟩

theorem series (s : Separates D F v) (g : Flat v F)
    (k : Flat w F) (b : ∀ a, w (D a) ≤ w a)
    (r : ∀ j, Local D F (f j)) (small : Vanish v f)
    (h : Vanish w (sums f)) : Vanish v (sums f) := by
  intro δ d
  obtain ⟨m,p⟩ := eventually_atTop.1 (small δ d)
  have low : v (sums f m) < δ := by
    by_contra! high
    obtain ⟨ε,u,e⟩ := separate s g k b (sums_local r m)
    obtain ⟨n,dn,mn⟩ := ((h ε u).and (eventually_ge_atTop m)).exists
    obtain ⟨L,l⟩ := tail r d p mn
    have a := e _ L (l.trans_le high)
    rw [add_sub_cancel] at a
    exact dn.not_ge a
  filter_upwards [eventually_ge_atTop m] with n mn
  have a := (v.map_add _ _).trans_lt (max_lt low (tail r d p mn).2)
  rwa [add_sub_cancel] at a

#print axioms sums_step
#print axioms sums_local
#print axioms tail
#print axioms series
end
end SigmaPlume

/-! Stability of vanishing linear combinations under scalar operations and bounded differentiation. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}
variable {U V : Submodule F K} {R : Subring K}
open Filter
variable {I : Type} {c : I → K} {a₀ : ℕ → I} {Z : ℕ → K} {f : ℕ → K}

def Test (w : Valuation K ℝ≥0) (Z : ℕ → K) (a₀ : ℕ → I) (c : I → K) : Prop :=
  Vanish w (sums (fun j => Z j * c (a₀ j)))

omit [CharZero K] in
lemma Vanish.bound {g : ℕ → K} (s : Vanish w f) (R : ℝ≥0)
    (p : ∀ n, w (g n) ≤ R*w (f n)) : Vanish w g := by
  intro δ d
  filter_upwards [s _ (div_pos d (show 0 < R+1 by positivity))] with n m
  apply (p n).trans_lt
  rw [mul_comm]
  exact (mul_le_mul' le_rfl (show R ≤ R+1 by simp)).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < R+1)).mp m)

omit [CharZero K] in
lemma Test.scale (s : Test w Z a₀ c) (a : K) : Test w Z a₀ (fun i => a*c i) := by
  apply Vanish.bound s (w a)
  intro n
  simp only [sums, mul_left_comm _ a, ← Finset.mul_sum,map_mul,le_refl]

omit [CharZero K] in
lemma Test.sub {b : I → K} (s : Test w Z a₀ c) (p : Test w Z a₀ b) :
    Test w Z a₀ (fun i => c i-b i) := by
  intro δ d
  filter_upwards [s δ d,p δ d] with n hn kn
  simp only [sums,mul_sub,sum_sub_distrib] at hn kn ⊢
  rw [sub_eq_add_neg]
  refine (w.map_add _ _).trans_lt (max_lt hn ?_)
  rwa [w.map_neg]

omit [CharZero K] in
lemma Test.zero (w : Valuation K ℝ≥0) (Z : ℕ → K) (a₀ : ℕ → I) :
    Test w Z a₀ (fun _ => 0) := by
  intro δ d
  simp [sums,d]

lemma Test.diff (s : Test w Z a₀ c) (k : ∀ i, D (Z i) = 0)
    (b : ∃ R : ℝ≥0, ∀ y, w (D y) ≤ R*w y) : Test w Z a₀ (fun i => D (c i)) := by
  obtain ⟨R,h⟩ := b
  apply Vanish.bound s R
  intro n
  simpa only [sums,map_sum,D.leibniz,k,smul_eq_mul,mul_zero,add_zero] using
    h (sums (fun i => Z i*c (a₀ i)) n)

#print axioms Vanish.bound
#print axioms Test.scale
#print axioms Test.sub
#print axioms Test.zero
#print axioms Test.diff
end
end SigmaPlume

/-! Minimal supports reduce a comparison of two valuations to the constants of the available derivations. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}
variable {U V : Submodule F K} {R : Subring K}
open Filter
variable {I : Type} {c : I → K} {a₀ : ℕ → I} {Z : ℕ → K} {f : ℕ → K}

omit [CharZero K] in
lemma Test.unscale (n : a ≠ 0) (p : Test w Z a₀ (fun i => a*c i)) :
    Test w Z a₀ c := by
  simpa only [inv_mul_cancel_left₀ n] using p.scale a⁻¹

omit [CharZero K] in
lemma Test.recover {b : I → K} (s : Test w Z a₀ (fun i => c i-b i))
    (p : Test w Z a₀ b) : Test w Z a₀ c := by
  have k := s.sub (p.scale (-1))
  simpa using k

theorem descend (A : K → Prop) (detect : ∀ x, ¬ A x →
      ∃ P : Derivation ℚ K K, P x ≠ 0 ∧ (∀ j, P (Z j)=0) ∧
        ∃ R : ℝ≥0, ∀ y, w (P y) ≤ R*w y)
    (closed : ∀ b : I → K, (∀ i, A (b i)) → Test w Z a₀ b → Test v Z a₀ b)
    (S : Finset I) (cover : ∀ i, c i ≠ 0 → i ∈ S) (h : Test w Z a₀ c) :
    Test v Z a₀ c := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    by_cases z : ∀ i, c i = 0
    · rw [show c=(fun _ => 0) by exact funext z]
      exact Test.zero v Z a₀
    push Not at z
    obtain ⟨i,hi⟩ := z
    let b := fun j => (c i)⁻¹*c j
    have bw : Test w Z a₀ b := h.scale _
    apply Test.unscale (inv_ne_zero hi)
    change Test v Z a₀ b
    by_cases e : ∀ j, A (b j)
    · exact closed b e bw
    push Not at e
    obtain ⟨j,hj⟩ := e
    obtain ⟨P,p,k,r⟩ := detect _ hj
    let d := fun l => P (b l)
    have dw : Test w Z a₀ d := bw.diff k r
    have ne (t : I) (ht : d t ≠ 0) : c t ≠ 0 := by
      intro a
      apply ht
      simp [d,b,a]
    have dv : Test v Z a₀ d := by
      apply ih _ (erase_ssubset (cover i hi)) _ dw
      intro t ht
      refine mem_erase.mpr ⟨?_,cover _ (ne t ht)⟩
      intro u;subst t
      have idb : b i = 1 := inv_mul_cancel₀ hi
      exact ht (by change P (b i) = 0; rw [idb,P.map_one_eq_zero])
    let a := b j/d j
    apply Test.recover _ (dv.scale a)
    apply ih _ (erase_ssubset (cover j (ne j p))) _ (bw.sub (dw.scale a))
    intro t ht
    refine mem_erase.mpr ⟨?_,cover _ ?_⟩
    · intro u;subst t
      apply ht
      rw [show a*d j=b j by exact div_mul_cancel₀ _ p,sub_self]
    · intro l
      apply ht
      simp [d,b,l]

#print axioms Test.unscale
#print axioms Test.recover
#print axioms descend
end
end SigmaPlume

/-! Finite choices of locally finite coefficients suffice after a single common rescaling. -/

namespace SigmaPlume
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
variable {W P Q : Submodule C K} {A : Finset K}
variable {U V : Submodule F K} {R : Subring K}
open Filter
variable {I : Type} {c : I → K} {a₀ : ℕ → I} {Z : ℕ → K} {f : ℕ → K}

omit [CharZero K] in
lemma Vanish.tag [Finite I] (p : Vanish v Z) (a₀ : ℕ → I) (c : I → K) :
    Vanish v (fun i => Z i*c (a₀ i)) := by
  let _ := Fintype.ofFinite I
  apply p.bound (∑ j, v (c j))
  intro i
  rw [map_mul,mul_comm]
  exact mul_le_mul' (single_le_sum (f:=fun j => v (c j)) (fun _ _ => zero_le)
    (mem_univ (a₀ i))) le_rfl

theorem compare [Finite I] (s : Separates D F v) (g : Flat v F)
    (k : Flat w F) (b : ∀ a, w (D a) ≤ w a)
    (z : ∀ j, Eigen D F (Z j)) (f : Fixed D F) (p : Vanish v Z)
    (c₀ : ∃ y : K, y ≠ 0 ∧ ∀ i, Local D F (y*c i))
    (h : Test w Z a₀ c) : Test v Z a₀ c := by
  obtain ⟨y,hy,m⟩ := c₀
  apply Test.unscale hy
  exact series s g k b (fun j => (m (a₀ j)).mul_eigen (z j) f)
    (p.tag a₀ (fun i => y*c i)) (h.scale y)

#print axioms Vanish.tag
#print axioms compare
end
end SigmaPlume
