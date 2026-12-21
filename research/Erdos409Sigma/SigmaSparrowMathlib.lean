import Mathlib

/-! Comparison of real-valued nonarchimedean valuations by differential descent and separation. -/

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

/-! A multiplicative group of eigenvectors whose eigenvalues separate the values of a valuation. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}

structure Colors (G : Set K) (C F : Subfield K)
    (D : Derivation ℚ K K) (v : Valuation K ℝ≥0) : Prop where
  small : F ≤ C
  trivial : Flat v C
  fixed : Fixed D C
  bounded : ∀ x, v (D x) ≤ v x
  nz : ∀ x ∈ G, x ≠ 0
  mul : ∀ {x y}, x ∈ G → y ∈ G → x*y ∈ G
  inv : ∀ {x}, x ∈ G → x⁻¹ ∈ G
  base : ∀ {x}, x ∈ C → x ≠ 0 → x ∈ G
  unit : ∀ {x}, x ∈ G → v x = 1 → x ∈ C
  eigen : ∀ {x}, x ∈ G → Eigen D F x
  detect : ∀ {x}, x ∈ G → D x = 0 → v x = 1

lemma Colors.one (s : Colors G C F D v) : (1:K) ∈ G :=
  s.base (one_mem _) one_ne_zero

lemma Colors.div (s : Colors G C F D v) (h : x ∈ G) (g : y ∈ G) : x/y ∈ G := by
  rw [div_eq_mul_inv]
  exact s.mul h (s.inv g)

lemma Colors.pow (s : Colors G C F D v) (h : x ∈ G) (n : ℕ) : x^n ∈ G := by
  induction n with
  | zero => rw [pow_zero];exact s.one
  | succ n ih => rw [pow_succ];exact s.mul ih h

lemma Colors.same (s : Colors G C F D v) (h : x ∈ G) (g : y ∈ G)
    (e : v x = v y) : x/y ∈ C := by
  refine s.unit (s.div h g) ?_
  rw [map_div₀,e,div_self (v.ne_zero_iff.mpr (s.nz _ g))]

lemma Colors.shrink (s : Colors G C F D v) (g : y ∈ G)
    (e : v x < v y) : v (x/y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (s.nz _ g)))).mpr e

#print axioms Colors.one
#print axioms Colors.div
#print axioms Colors.pow
#print axioms Colors.same
#print axioms Colors.shrink
end
end SigmaSparrow

/-! A dependence written using eigenvectors and with no repeated value at one order. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
variable {I : Type} {s : Finset I} {b : I → K} {k : I → ℕ}

structure Identity (G : Set K) (v : Valuation K ℝ≥0) (f : ℕ → K)
    (s : Finset I) (b : I → K) (k : I → ℕ) : Prop where
  exists_term : s.Nonempty
  good : ∀ i ∈ s, b i ∈ G
  sep : ∀ i ∈ s, ∀ j ∈ s, k i=k j → v (b i)=v (b j) → i=j
  vanish : ∑ i ∈ s, b i * f (k i) = 0

def HasIdentity (G : Set K) (v : Valuation K ℝ≥0) (f : ℕ → K) : Prop :=
  ∃ (I : Type) (s : Finset I) (b : I → K) (k : I → ℕ), Identity G v f s b k

omit [CharZero K] in
lemma tie (h : s.Nonempty) (nz : ∀ i ∈ s, b i ≠ 0) (e : ∑ i ∈ s, b i=0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (b i) = v (b j) := by
  obtain ⟨i,hi,w⟩ := s.exists_max_image (fun i => v (b i)) h
  by_contra! g
  have r : v (∑ j ∈ s,b j) = v (b i) := by
    apply v.map_sum_eq_of_lt hi
    intro j hj
    obtain ⟨a,l⟩ := mem_sdiff.mp hj
    exact (w _ a).lt_of_ne (g j a i hi (fun p => l (mem_singleton.mpr p)))
  rw [e,map_zero] at r
  exact v.ne_zero_iff.mpr (nz i hi) r.symm

theorem lift_power (c : Colors G C F D v) (h : x ≠ 0)
    (p : HasIdentity G v (fun i => x^i)) :
    ∃ (m : ℕ) (a : K), 0 < m ∧ a ∈ G ∧ v a = v x ^ m := by
  obtain ⟨I,s,b,k,q⟩ := p
  have e (i j : I) (a : i ∈ s) (l : j ∈ s)
      (r : v (b i * x^k i) = v (b j * x^k j)) (t : k j < k i) :
      ∃ (m : ℕ) (a : K), 0 < m ∧ a ∈ G ∧ v a = v x ^ m := by
    refine ⟨k i-k j,b j/b i,Nat.sub_pos_of_lt t,c.div (q.good _ l) (q.good _ a),?_⟩
    rw [map_div₀,div_eq_iff (v.ne_zero_iff.mpr (c.nz _ (q.good _ a)))]
    apply mul_right_cancel₀ (pow_ne_zero (k j) (v.ne_zero_iff.mpr h))
    rw [mul_comm _ (v (b i)),mul_assoc,←pow_add,Nat.sub_add_cancel t.le]
    simpa only [map_mul,map_pow] using r.symm
  obtain ⟨i,hi,j,hj,n,w⟩ := tie (v:=v) q.exists_term
    (fun i hi => mul_ne_zero (c.nz _ (q.good i hi)) (pow_ne_zero _ h)) q.vanish
  rcases lt_trichotomy (k j) (k i) with t|t|t
  · exact e i j hi hj w t
  · apply False.elim
    apply n
    apply q.sep i hi j hj t.symm
    simp only [map_mul,t] at w
    exact mul_right_cancel₀ (v.ne_zero_iff.mpr (pow_ne_zero _ h)) w
  · exact e j i hj hi w.symm t

#print axioms tie
#print axioms lift_power
end
end SigmaSparrow

/-! If a value-one argument moves in the residue field, its different powers cannot cancel there. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
variable {I : Type} {s : Finset I} {b : I → K} {k : I → ℕ}

lemma term (c : Colors G C F D v) (x : K)
    (h : a ∈ C) (i : ℕ) :
    x * D (a*x^i) = D x * ((i:K)*a*x^i) := by
  rw [D.leibniz,c.fixed _ h,smul_eq_mul,smul_zero,add_zero]
  cases i with
  | zero => simp
  | succ n =>
    rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,pow_succ]
    ring

theorem units (c : Colors G C F D v) (u : v x = 1) (d : v (D x) = 1)
    (h : s.Nonempty) (m : ∀ i ∈ s, b i ∈ C) (p : ∀ i ∈ s, b i ≠ 0)
    (e : Set.InjOn k s) : ¬ v (∑ i ∈ s,b i*x^k i) < 1 := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    obtain ⟨j,hj⟩ := h
    let t := s.erase j
    by_cases z : t.Nonempty
    · let a := fun i => ((k i:K)-k j)*b i
      have l : t ⊆ s := erase_subset _ _
      have ma (i) (hi : i ∈ t) : a i ∈ C :=
        mul_mem (sub_mem (natCast_mem _ _) (natCast_mem _ _)) (m i (l hi))
      have pa (i) (hi : i ∈ t) : a i ≠ 0 := by
        have r : k i ≠ k j := fun r => (mem_erase.mp hi).1 (e (l hi) hj r)
        exact mul_ne_zero (sub_ne_zero.mpr (fun w => r (Nat.cast_injective w))) (p i (l hi))
      apply mt _ (ih _ (erase_ssubset hj) z ma pa (e.mono l))
      intro g
      let y := ∑ i ∈ s,b i*x^k i
      have w : D x * (∑ i ∈ t,a i*x^k i) = x*D y - (k j:K)*D x*y := by
        dsimp only [t,y]
        have se := sum_erase_add (s:=s) (fun i => a i*x^k i) hj
        rw [show a j = 0 by simp [a],zero_mul,add_zero] at se
        rw [se,map_sum,
          mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
        refine sum_congr rfl ?_
        intro i hi
        rw [term c x (m i hi)]
        dsimp [a]
        ring
      have r : v (x*D y - (k j:K)*D x*y) < 1 := by
        rw [sub_eq_add_neg]
        apply (v.map_add _ _).trans_lt
        rw [v.map_neg,map_mul,map_mul,map_mul,u,d,one_mul,mul_one]
        refine max_lt ((c.bounded y).trans_lt g) ?_
        have q : v (k j:K) ≤ 1 := by
          by_cases s₀ : (k j:K)=0
          · simp [s₀]
          exact (c.trivial _ (natCast_mem _ _) s₀).le
        exact (mul_le_of_le_one_left zero_le q).trans_lt g
      rwa [←w,map_mul,d,one_mul] at r
    · have l : s = {j} := by
        ext i
        exact ⟨fun g => mem_singleton.mpr (by
          by_contra f
          exact z ⟨i,mem_erase.mpr ⟨f,g⟩⟩),fun g => mem_singleton.mp g ▸ hj⟩
      rw [l,sum_singleton,map_mul,c.trivial _ (m _ hj) (p _ hj),map_pow,u,one_pow,one_mul]
      exact lt_irrefl _

#print axioms term
#print axioms units
end
end SigmaSparrow

/-! Differentiation lowers the value of every algebraic element of value one. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
variable {I : Type} {s : Finset I} {b : I → K} {k : I → ℕ}

omit [CharZero K] in
lemma sum_small (s : Finset I) (p : ∀ i ∈ s, v (b i) < 1) : v (∑ i ∈ s,b i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (v.map_add _ _).trans_lt (max_lt (p i (mem_insert_self ..))
      (ih (fun j hj => p j (mem_insert_of_mem hj))))

theorem residue (c : Colors G C F D v) (u : v x = 1)
    (h : HasIdentity G v (fun i => x^i)) : v (D x) < 1 := by
  apply lt_of_le_of_ne ((c.bounded _).trans u.le)
  intro d
  obtain ⟨I,s,b,k,q⟩ := h
  obtain ⟨j,hj,m⟩ := s.exists_max_image (fun i => v (b i)) q.exists_term
  let t := s.filter fun i => v (b i) = v (b j)
  have r := q.good _ hj
  have nz := c.nz _ r
  have rt : t.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  have mem (i : I) (p : i ∈ t) : i ∈ s ∧ v (b i) = v (b j) := mem_filter.mp p
  have sep : Set.InjOn k t := by
    intro i p l e w
    exact q.sep _ (mem i p).1 _ (mem l e).1 w ((mem i p).2.trans (mem l e).2.symm)
  apply units (b:=fun i => b i/b j) c u d rt
    (fun i p => c.same (q.good _ (mem i p).1) r (mem i p).2)
    (fun i p => div_ne_zero (c.nz _ (q.good _ (mem i p).1)) nz) sep
  let f := fun i => b i/b j*x^k i
  have g : ∑ i ∈ s,f i = 0 := by
    simp_rw [f,div_mul_eq_mul_div]
    rw [←Finset.sum_div,q.vanish,zero_div]
  have e : ∑ i ∈ t,f i = -(∑ i ∈ s \ t,f i) := by
    rw [eq_neg_iff_add_eq_zero,add_comm,sum_sdiff (filter_subset _ _)]
    exact g
  change v (∑ i ∈ t,f i) < 1
  rw [e,v.map_neg]
  apply sum_small
  intro i hi
  obtain ⟨p,l⟩ := mem_sdiff.mp hi
  simp only [f,map_mul,map_pow,u,one_pow,mul_one]
  exact c.shrink r ((m _ p).lt_of_ne (fun g => l (mem_filter.mpr ⟨p,g⟩)))

#print axioms sum_small
#print axioms residue
end
end SigmaSparrow

/-! A logarithmic rate from a matching power identifies the original value. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}

def Rate (G : Set K) (D : Derivation ℚ K K) (v : Valuation K ℝ≥0) (x a : K) : Prop :=
  ∃ (m : ℕ) (z : K), 0 < m ∧ z ∈ G ∧ v z = v x ^ m ∧ D z = m*a*z

lemma eigen_pow (h : D x = a*x) (m : ℕ) : D (x^m) = m*a*x^m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,h,pow_succ]
    ring

lemma rate (c : Colors G C F D v) (h : x ≠ 0)
    (p : HasIdentity G v (fun i => x^i)) : ∃ a ∈ F, Rate G D v x a := by
  obtain ⟨m,z,l,g,e⟩ := lift_power c h p
  obtain ⟨t,j,f⟩ := c.eigen g
  have n : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr l.ne'
  exact ⟨t/m,div_mem j (natCast_mem _ _),m,z,l,g,e,by rw [f,mul_div_cancel₀ t n]⟩

lemma Rate.distinct (c : Colors G C F D v)
    (r : Rate G D v x a) (s : Rate G D v y a) : v x = v y := by
  obtain ⟨m,p,hp,u,i,k⟩ := r
  obtain ⟨n,q,hq,t,j,w⟩ := s
  have e : D (p^n/q^m) = 0 := by
    rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,eigen_pow k n,eigen_pow w m]
    ring
  have a₀ := c.detect (c.div (c.pow u n) (c.pow t m)) e
  rw [map_div₀,div_eq_one_iff_eq (v.ne_zero_iff.mpr (c.nz _ (c.pow t m))),map_pow,
    map_pow,i,j,←pow_mul,←pow_mul,mul_comm n m] at a₀
  exact (pow_left_inj₀ zero_le zero_le (Nat.mul_ne_zero hp.ne' hq.ne')).mp a₀

#print axioms eigen_pow
#print axioms rate
#print axioms Rate.distinct
end
end SigmaSparrow

/-! Subtracting the correct rate drops only its own value level. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}

lemma Rate.drop (c : Colors G C F D v)
    (p : ∀ x : K, HasIdentity G v (fun i => x^i))
    (h : x ≠ 0) (g : Rate G D v x a) : v (D x-a*x) < v x := by
  obtain ⟨m,z,k,w,f,q⟩ := g
  have nz := c.nz _ w
  have em : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr k.ne'
  have eq : v (x^m/z)=1 := by
    rw [map_div₀,map_pow,←f,div_self (v.ne_zero_iff.mpr nz)]
  have e : x * D (x^m/z) = (m:K) * (x^m/z) * (D x-a*x) := by
    have t : x * D (x^m) = m * x^m * D x := by
      obtain _|l := m
      · simp
      rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,pow_succ]
      ring
    rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,q]
    field_simp
    linear_combination t
  have r := residue c eq (p _)
  have g : v (x*D (x^m/z)) < v x := by
    rw [map_mul]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr h)) r
  rwa [e,map_mul,map_mul,c.trivial _ (natCast_mem _ _) em,eq,one_mul,one_mul] at g

theorem separates (c : Colors G C F D v)
    (p : ∀ x : K, HasIdentity G v (fun i => x^i)) : Separates D F v := by
  intro x hx
  obtain ⟨a,ha,r⟩ := rate c hx (p x)
  refine ⟨a,ha,Rate.drop c p hx r,?_⟩
  intro y h
  have ny := v.ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt zero_le h))
  obtain ⟨d,hd,g⟩ := rate c ny (p y)
  have ne : d ≠ a := by
    rintro rfl
    exact h.ne (Rate.distinct c r g)
  have l : v ((d-a)*y) = v y := by
    rw [map_mul,c.trivial _ (c.small (sub_mem hd ha)) (sub_ne_zero.mpr ne),one_mul]
  have q := Rate.drop c p ny g
  rw [show D y-a*y = (D y-d*y)+(d-a)*y by ring]
  exact (v.map_add_eq_of_lt_right (q.trans_eq l.symm)).trans l

#print axioms Rate.drop
#print axioms separates
end
end SigmaSparrow

/-! A differential relation with monomial coefficients contracts after normalization at a leading term. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
variable {I : Type} {s : Finset I} {b : I → K} {k : I → ℕ}

omit [CharZero K] in
lemma choose_term (v : Valuation K ℝ≥0) (b : I → K) (k : I → ℕ) (h : s.Nonempty) :
    ∃ j ∈ s, (∀ i ∈ s,v (b i) ≤ v (b j)) ∧
      ∀ i ∈ s, v (b i) = v (b j) → k i ≤ k j := by
  obtain ⟨l,hl,m⟩ := s.exists_max_image (fun i => v (b i)) h
  let t := s.filter fun i => v (b i)=v (b l)
  have n : t.Nonempty := ⟨l,mem_filter.mpr ⟨hl,rfl⟩⟩
  obtain ⟨j,hj,r⟩ := t.exists_max_image k n
  obtain ⟨a,e⟩ : j ∈ s ∧ v (b j)=v (b l) := mem_filter.mp hj
  exact ⟨j,a,fun i hi => (m i hi).trans e.ge,
    fun i hi w => r i (mem_filter.mpr ⟨hi,w.trans e⟩)⟩

theorem differential_relation (c : Colors G C F D v)
    (g : HasIdentity G v (fun i => D^[i] x)) :
    ∃ (m : ℕ) (A : Finset K), (∀ a ∈ A, Eigen D C a) ∧ (∀ a ∈ A, v a < 1) ∧
      D^[m] x ∈ initial D C x m ⊔ step A (orbit D C x) := by
  obtain ⟨I,s,b,k,q⟩ := g
  obtain ⟨j,hj,p,r⟩ := choose_term v b k q.exists_term
  let A := (s.filter fun i => v (b i) < v (b j)).image fun i => b i/b j
  have gj := q.good _ hj
  refine ⟨k j,A,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,e⟩ := c.eigen (c.div (q.good _ (mem_filter.mp hi).1) gj)
    exact ⟨u,c.small hu,e⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact c.shrink gj (mem_filter.mp hi).2
  · let f := fun i => b i / b j * D^[k i] x
    have l : ∑ i ∈ s,f i = 0 := by
      simp_rw [f,div_mul_eq_mul_div]
      rw [←Finset.sum_div,q.vanish,zero_div]
    have eq : D^[k j] x = -(∑ i ∈ s.erase j,f i) := by
      have e := sum_erase_add s f hj
      rw [l,show f j = D^[k j] x by simp [f,c.nz _ gj]] at e
      rw [eq_neg_iff_add_eq_zero,add_comm]
      exact e
    rw [eq]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro i hi
    obtain ⟨ne,a⟩ := mem_erase.mp hi
    rcases (p i a).lt_or_eq with w|w
    · have m : b i/b j ∈ A := mem_image.mpr ⟨i,mem_filter.mpr ⟨a,w⟩,rfl⟩
      exact Submodule.mem_sup_right (enter m (at_orbit D C x _))
    · have hi := (r i a w).lt_of_ne (fun e => ne (q.sep _ a _ hj e w))
      have m := c.same (q.good _ a) gj w
      exact Submodule.mem_sup_left ((initial D C x (k j)).smul_mem
        (⟨_,m⟩:C) (early D C x hi))

#print axioms choose_term
#print axioms differential_relation
end
end SigmaSparrow

/-! Expand coefficients in a basis of eigenvectors, with different values at each order. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
variable {B : Set K} {f : ℕ → K}

lemma independent_levels (c : Colors G C F D v) (e : B ⊆ G)
    (h : LinearIndependent C (Subtype.val : B → K)) :
    Set.InjOn v B := by
  intro x hx y hy w
  by_contra k
  apply h.notMem_span ⟨x,hx⟩
  have l : y ∈ Submodule.span C
      ((Subtype.val : B → K) '' ({⟨x,hx⟩} : Set B)ᶜ) := by
    apply Submodule.subset_span
    refine ⟨⟨y,hy⟩,?_,rfl⟩
    exact fun d => k (congrArg Subtype.val (Set.mem_singleton_iff.mp d)).symm
  have g := c.same (e hx) (e hy) w
  have z := Submodule.smul_mem _ (⟨x/y,g⟩:C) l
  rw [show (⟨x/y,g⟩:C) • y = x from div_mul_cancel₀ _ (c.nz _ (e hy))] at z
  exact z

lemma expansion (c : Colors G C F D v) (h : x ∈ Algebra.adjoin C G) :
    ∃ (s : Finset K) (b : K → K), (∀ i ∈ s, b i ∈ G) ∧
      (∀ i ∈ s, ∀ j ∈ s, v (b i) = v (b j) → i = j) ∧
      (∑ i ∈ s, b i) = x := by
  obtain ⟨S,hS,m,l⟩ := exists_linearIndependent C G
  let M : Submonoid K := { carrier := G, one_mem' := c.one, mul_mem' := c.mul }
  have hx : x ∈ Submodule.span C S := by
    change x ∈ (Algebra.adjoin C (M:Set K)).toSubmodule at h
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at h
    rw [m]
    exact h
  obtain ⟨t,u,r⟩ := Submodule.mem_span_set.mp hx
  have nonzero (i) (hi : i ∈ t.support) : (t i : K) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (Finsupp.mem_support_iff.mp hi)
  have val (i) (hi : i ∈ t.support) : v ((t i:K)*i) = v i := by
    rw [map_mul,c.trivial _ (t i).property (nonzero i hi),one_mul]
  refine ⟨t.support,fun i => (t i:K)*i,?_,?_,r⟩
  · exact fun i hi => c.mul (c.base (t i).property (nonzero i hi)) (hS (u hi))
  · intro i hi j hj p
    exact independent_levels c hS l (u hi) (u hj)
      ((val i hi).symm.trans (p.trans (val j hj)))

#print axioms independent_levels
#print axioms expansion
end
end SigmaSparrow

/-! One denominator makes the whole dependence polynomial in the eigenvectors. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
variable {B : Set K} {f : ℕ → K}

abbrev Ground (C : Subfield K) (G : Set K) := IntermediateField.adjoin C G

omit [CharZero K] in
lemma clear_one (h : x ∈ Ground C G) :
    ∃ y ∈ Algebra.adjoin C G, y ≠ 0 ∧ y*x ∈ Algebra.adjoin C G := by
  by_cases n : x=0
  · exact ⟨1,one_mem _,one_ne_zero,by simp [n]⟩
  obtain ⟨r,q,s,u,e⟩ := IntermediateField.mem_adjoin_iff_div.mp h
  have t : s ≠ 0 := by
    intro l
    rw [l,div_zero] at e
    exact n e
  exact ⟨s,u,t,by rw [e,mul_div_cancel₀ _ t];exact q⟩

omit [CharZero K] in
lemma clear_many (t : Finset ℕ) (b : ℕ → Ground C G) :
    ∃ a ∈ Algebra.adjoin C G, a ≠ 0 ∧ ∀ i ∈ t, a*(b i:K) ∈ Algebra.adjoin C G := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,one_ne_zero,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,h,l,p⟩ := ih
    obtain ⟨y,g,n,r⟩ := clear_one (b i).property
    refine ⟨a*y,mul_mem h g,mul_ne_zero l n,?_⟩
    intro j hj
    rcases mem_insert.mp hj with e|e
    · rw [e,mul_assoc];exact mul_mem h r
    · rw [mul_comm a,mul_assoc];exact mul_mem g (p j e)

omit [CharZero K] in
theorem relation (h : ¬ LinearIndependent (Ground C G) f) :
    ∃ (s : Finset ℕ) (a : ℕ → K), (∀ i, a i ∈ Algebra.adjoin C G) ∧
      (∑ i ∈ s,a i*f i)=0 ∧ ∃ i ∈ s, a i ≠ 0 := by
  rw [linearIndependent_iff'] at h
  push Not at h
  obtain ⟨s,b,l,j,m,n⟩ := h
  obtain ⟨r,_,p,q⟩ := clear_many s b
  let a := fun i => if i ∈ s then r*(b i:K) else 0
  refine ⟨s,a,?_,?_,j,m,?_⟩
  · intro i
    by_cases w : i ∈ s
    · simpa [a,w] using q i w
    · simp [a,w]
  · rw [←mul_zero r,←l,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    change a i*f i=r*((b i:K)*f i)
    rw [←mul_assoc,show a i=r*(b i:K) by simp [a,hi]]
  · rw [show a j=r*(b j:K) by simp [a,m]]
    exact mul_ne_zero p (fun e => n (Subtype.ext e))

#print axioms clear_one
#print axioms clear_many
#print axioms relation
end
end SigmaSparrow

/-! All sequences in a finite extension of the eigenvector field satisfy an identity of the required form. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
variable {B : Set K} {f : ℕ → K}

theorem identity (c : Colors G C F D v) [FiniteDimensional (Ground C G) K]
    (f : ℕ → K) : HasIdentity G v f := by
  obtain ⟨s,a,p,w,j,hj,n⟩ := relation
    (Module.Finite.not_linearIndependent_of_infinite (R:=Ground C G) f)
  choose t b g e r using fun i => expansion c (p i)
  let I := Σ _ : ℕ, K
  let l : I → K := fun x => b x.1 x.2
  refine ⟨I,s.sigma t,l,Sigma.fst,⟨?_,?_,?_,?_⟩⟩
  · have nt : (t j).Nonempty := by
      by_contra k
      have m := r j
      rw [not_nonempty_iff_eq_empty.mp k,sum_empty] at m
      exact n m.symm
    obtain ⟨x,hx⟩ := nt
    exact ⟨⟨j,x⟩,mem_sigma.mpr ⟨hj,hx⟩⟩
  · rintro ⟨i,x⟩ h
    exact g i x (mem_sigma.mp h).2
  · rintro ⟨i,x⟩ h ⟨i',y⟩ u r₀ l₀
    change i=i' at r₀
    subst i'
    have m : x=y := e i x (mem_sigma.mp h).2 y (mem_sigma.mp u).2 l₀
    rw [m]
  · rw [Finset.sum_sigma,←w]
    apply sum_congr rfl
    intro i _
    change (∑ x ∈ t i,b i x*f i) = a i*f i
    rw [←Finset.sum_mul,r]

theorem local_action (c : Colors G C F D v) [FiniteDimensional (Ground C G) K]
    {R : Subring K} (i : ∀ a ∈ F, a ∈ R) (p : ∀ a ∈ R, D a ∈ R)
    (b : ∀ a ∈ R, a ≠ 0 → 1 ≤ v a) (g : x ∈ R) : Local D F x := by
  obtain ⟨m,A,e,s,q⟩ := differential_relation (x:=x) c (identity c _)
  exact of_relation c.trivial c.fixed c.bounded e s q c.small
    (separates c (fun _ => identity c _)) i p b g

#print axioms identity
#print axioms local_action
end
end SigmaSparrow

/-! An algebraic coefficient becomes integral after multiplication by one nonzero scalar. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
open IntermediateField
variable {S : Set K} {R : Subring K} {I : Type} {c : I → K} {j : ℕ → I} {Z : ℕ → K}

lemma finite_ground [Algebra.EssFiniteType ℚ K]
    (s : S ⊆ G) (h : ∀ x : K, IsAlgebraic (adjoin ℚ S) x) :
    FiniteDimensional (Ground C G) K := by
  let E := Ground C G
  have l : adjoin ℚ S ≤ E.restrictScalars ℚ := by
    apply adjoin_le_iff.mpr
    exact fun _ p => subset_adjoin C G (s p)
  let _ := Algebra.EssFiniteType.of_comp ℚ E K
  have alg : Algebra.IsAlgebraic E K := by
    constructor
    intro y
    exact IsAlgebraic.tower_top_of_subalgebra_le (show (adjoin ℚ S).toSubalgebra ≤
      (E.restrictScalars ℚ).toSubalgebra from l) (h y)
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic (F:=E) (E:=K)

lemma make_integral (h : IsAlgebraic (adjoin ℚ S) x) :
    ∃ a : Algebra.adjoin ℚ S, (a:K) ≠ 0 ∧
      IsIntegral (Algebra.adjoin ℚ S) ((a:K)*x) := by
  obtain ⟨p,n,e⟩ := (IntermediateField.isAlgebraic_adjoin_iff.mp h)
  refine ⟨p.leadingCoeff,?_,isIntegral_leadingCoeff_smul p x e⟩
  exact fun t => Polynomial.leadingCoeff_ne_zero.mpr n (Subtype.ext t)

lemma scale_one (h : IsAlgebraic (adjoin ℚ S) x)
    (i : ∀ t ∈ Algebra.adjoin ℚ S, t ∈ R)
    (q : ∀ y : K, IsIntegral (Algebra.adjoin ℚ S) y → y ∈ R) :
    ∃ y ∈ R, y ≠ 0 ∧ y*x ∈ R := by
  obtain ⟨a,n,e⟩ := make_integral h
  exact ⟨a,i _ a.property,n,q _ e⟩

omit [CharZero K] in
lemma scale_many (u : ∀ i, ∃ y ∈ R, y ≠ 0 ∧ y*c i ∈ R) (A : Finset I) :
    ∃ y ∈ R, y ≠ 0 ∧ ∀ i ∈ A, y*c i ∈ R := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,one_ne_zero,by simp⟩
  | @insert i B _ ih =>
    obtain ⟨a,g,n,r⟩ := u i
    obtain ⟨b,k,t,l⟩ := ih
    refine ⟨b*a,mul_mem k g,mul_ne_zero t n,?_⟩
    intro j p
    rcases mem_insert.mp p with e|e
    · rw [e,mul_assoc];exact mul_mem k r
    · rw [mul_comm b,mul_assoc];exact mul_mem g (l j e)

#print axioms finite_ground
#print axioms make_integral
#print axioms scale_one
#print axioms scale_many
end
end SigmaSparrow

/-! Comparison of two places for a finite algebraic extension of the eigenvector field. -/

namespace SigmaSparrow
noncomputable section
open scoped NNReal Classical
open Finset Module
variable {K : Type} [Field K] [CharZero K]
variable {v w : Valuation K ℝ≥0} {C F : Subfield K} {D : Derivation ℚ K K}
variable {x y z a : K} {t r : ℝ≥0} {m n : ℕ}
open SigmaPlume
variable {G : Set K}
open IntermediateField
variable {S : Set K} {R : Subring K} {I : Type} {c : I → K} {j : ℕ → I} {Z : ℕ → K}

theorem bridge [Finite I] [Algebra.EssFiniteType ℚ K]
    (p : Colors G C F D v) (s : S ⊆ G)
    (alg : ∀ x : K, IsAlgebraic (adjoin ℚ S) x)
    (i : ∀ t ∈ Algebra.adjoin ℚ S, t ∈ R)
    (q : ∀ y : K, IsIntegral (Algebra.adjoin ℚ S) y → y ∈ R)
    (h : ∀ a ∈ F, a ∈ R) (g : ∀ a ∈ R, D a ∈ R)
    (b : ∀ a ∈ R, a ≠ 0 → 1 ≤ v a)
    (k : Flat w F) (l : ∀ a, w (D a) ≤ w a)
    (z : ∀ n, Z n ∈ G) (u : Vanish v Z)
    (e : Test w Z j c) : Test v Z j c := by
  let _ := Fintype.ofFinite I
  let _ : FiniteDimensional (Ground C G) K := finite_ground s alg
  have a := separates p (fun _ => identity p _)
  have t : Flat v F := fun x hx => p.trivial _ (p.small hx)
  refine SigmaPlume.compare a t k l (fun n => p.eigen (z n))
    (fun x hx => p.fixed _ (p.small hx)) u ?_ e
  obtain ⟨d,_,nd,v⟩ := scale_many (c:=c) (fun i₀ => scale_one (alg (c i₀)) i q) univ
  exact ⟨d,nd,fun l => local_action p h g b (v l (mem_univ _))⟩

#print axioms bridge
end
end SigmaSparrow
