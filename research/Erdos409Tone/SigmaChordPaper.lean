import SigmaTonePaper

/-! Infinite rational rank and finite switching rules for prime chains. -/

/-! The pointwise nonarchimedean size of a germ over the p-adic numbers. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}

abbrev FieldAt (u : Ultrafilter ℕ) (p : ℕ) [Fact p.Prime] := Germ (u : Filter ℕ) ℚ_[p]
abbrev Value (u : Ultrafilter ℕ) := Germ (u : Filter ℕ) ℝ

def size (x : FieldAt u p) : Value u := Germ.map norm x
abbrev std (x : ℝ) : Value u := Germ.const x
variable {x y : FieldAt u p}

lemma size_mk (a : ℕ → ℚ_[p]) :
    size (a : FieldAt u p) = ((fun i => ‖a i‖) : Value u) := rfl

@[simp] lemma size_zero : size (0 : FieldAt u p) = 0 := by
  rw [←Germ.coe_zero,size_mk]
  simp only [Pi.zero_apply,norm_zero]
  rfl

@[simp] lemma size_one : size (1 : FieldAt u p) = 1 := by
  rw [←Germ.coe_one,size_mk]
  simp only [Pi.one_apply,norm_one]
  rfl

lemma size_pos (h : x≠0) : 0 < size x := by
  induction x using Germ.inductionOn with | _ a =>
  rw [size_mk,Germ.coe_pos]
  rw [ne_eq,←Germ.coe_zero,Germ.coe_eq] at h
  exact (Ultrafilter.eventually_not.mpr h).mono fun _ w => norm_pos_iff.mpr w

lemma size_nn (x : FieldAt u p) : 0 ≤ size x := by
  by_cases e : x=0
  · simp [e]
  exact (size_pos e).le

lemma size_mul (x y : FieldAt u p) : size (x*y)=size x*size y := by
  induction x using Germ.inductionOn with | _ a =>
  induction y using Germ.inductionOn with | _ b =>
  simp only [←Germ.coe_mul,size_mk,Pi.mul_apply,norm_mul]
  rfl

lemma size_smul (c : ℚ_[p]) (x : FieldAt u p) : size (c • x) = std ‖c‖ * size x := by
  induction x using Germ.inductionOn with | _ a =>
  simp only [←Germ.coe_smul,size_mk,Pi.smul_apply,smul_eq_mul,norm_mul]
  rfl

lemma size_add (x y : FieldAt u p) : size (x+y) ≤ max (size x) (size y) := by
  induction x using Germ.inductionOn with | _ a =>
  induction y using Germ.inductionOn with | _ b =>
  rcases le_total (size (a : FieldAt u p)) (size (b : FieldAt u p)) with h|h
  · rw [max_eq_right h,←Germ.coe_add,size_mk,size_mk]
    rw [size_mk,size_mk] at h
    exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun i t =>
      (Padic.nonarchimedean (a i) (b i)).trans (max_le t le_rfl))
  rw [max_eq_left h,←Germ.coe_add,size_mk,size_mk]
  rw [size_mk,size_mk] at h
  exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun i t =>
    (Padic.nonarchimedean (a i) (b i)).trans (max_le le_rfl t))

end
end SigmaHarp

/-! A strict leading term gives the precise nonarchimedean size. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}

lemma std_pos {x : ℝ} (h : 0 < x) : (0 : Value u) < std x := Germ.const_lt h

lemma size_exact (h : size y < size x) : size (x+y)=size x := by
  apply le_antisymm ((size_add x y).trans (max_le le_rfl h.le))
  have k := size_add (x+y) ((-1:ℚ_[p]) • y)
  rw [size_smul,norm_neg,norm_one,show std (u:=u) 1=1 from rfl,one_mul,neg_smul,
    one_smul,add_neg_cancel_right] at k
  exact (le_max_iff.mp k).resolve_right h.not_ge

lemma size_sum {t : Finset I} {f : I → FieldAt u p} (e : 0 < r)
    (g : ∀ j∈t,size (f j) < r) : size (∑ j∈t,f j) < r := by
  induction t using Finset.induction_on with
  | empty => simpa
  | @insert i t m ih =>
    rw [sum_insert m]
    exact (size_add _ _).trans_lt (max_lt (g i (mem_insert_self ..))
      (ih fun j q => g j (mem_insert_of_mem q)))

lemma top_term {t : Finset I} {f : I → FieldAt u p} {i : I} (h : i∈t)
    (e : 0 < size (f i)) (g : ∀ j∈t,j≠i → size (f j) < size (f i)) :
    size (∑ j∈t,f j) = size (f i) := by
  rw [←add_sum_erase t f h]
  exact size_exact (size_sum e fun j q => g j (mem_erase.mp q).2 (mem_erase.mp q).1)

lemma size_ne_zero (h : x≠0) : size x≠0 := (size_pos h).ne'

lemma size_zero_iff : size x=0 ↔ x=0 :=
  ⟨fun e => by_contra fun h => size_ne_zero h e,by rintro rfl; simp⟩

lemma scale_cancel (e : x ≠ 0) (h : size (a • x)=size (b • x)) : ‖a‖=‖b‖ := by
  rw [size_smul,size_smul] at h
  have g : std (u:=u) ‖a‖=std ‖b‖ := mul_right_cancel₀ (size_ne_zero e) h
  exact (Germ.coe_eq.mp g).exists.choose_spec

end
end SigmaHarp

/-! Cancel a common scale using a p-adic limit of the ratio. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}

def below (x y : FieldAt u p) := ∀ a : ℚ_[p],a ≠ 0 → size x < size (a • y)

lemma below.lt (h : below x y) : size x < size y := by
  simpa only [one_smul] using h 1 one_ne_zero

lemma below.rescale (h : below x (b • y)) (k : b≠0) : below x y := by
  intro a t
  simpa only [smul_smul,div_mul_cancel₀ _ k] using h (a/b) (div_ne_zero t k)

lemma cluster (f : ℕ → ℚ_[p]) (e : ∀ᶠ i in u, ‖f i‖ ≤ 1) :
    ∃ c,Tendsto f u (𝓝 c) := by
  have k : (Ultrafilter.map f u : Filter ℚ_[p]) ≤ 𝓟 (Metric.closedBall 0 1) := by
    rw [le_principal_iff]
    exact e.mono fun i t => show f i ∈ Metric.closedBall 0 1 by
      simpa only [Metric.mem_closedBall,dist_zero_right] using t
  obtain ⟨c,_,h⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ k
  exact ⟨c,h⟩

lemma drop (e : size x=size y) (h : y ≠ 0) :
    ∃ c : ℚ_[p], below (x-c • y) y := by
  induction x using Germ.inductionOn with | _ f =>
  induction y using Germ.inductionOn with | _ g =>
  rw [size_mk,size_mk,Germ.coe_eq] at e
  rw [ne_eq,←Germ.coe_zero,Germ.coe_eq] at h
  have z : ∀ᶠ i in u,g i≠0 := Ultrafilter.eventually_not.mpr h
  obtain ⟨c,t⟩ := cluster (u:=u) (fun i => f i/g i) (by
    filter_upwards [e,z] with i a b
    rw [norm_div,a,div_self (norm_ne_zero_iff.mpr b)])
  refine ⟨c,fun a s => ?_⟩
  rw [←Germ.coe_smul,←Germ.coe_smul,←Germ.coe_sub,size_mk,size_mk,Germ.coe_lt]
  filter_upwards [z,t.eventually (Metric.ball_mem_nhds c (norm_pos_iff.mpr s))] with i m w
  rw [dist_eq_norm] at w
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [←div_mul_cancel₀ (f i) m,←sub_mul,norm_mul,norm_mul]
  exact mul_lt_mul_of_pos_right w (norm_pos_iff.mpr m)

end
end SigmaHarp

/-! A family separated by relative size is linearly independent. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}

def agree (x y : FieldAt u p) := ∃ b : ℚ_[p],b≠0 ∧ size x=size (b • y)

lemma agree.refl (x : FieldAt u p) : agree x x :=
  ⟨1,one_ne_zero,by rw [one_smul]⟩

lemma agree.by_scale (t : a≠0) (w : b≠0) (h : size (a • x)=size (b • y)) :
    agree x y := by
  refine ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero t) w,?_⟩
  rw [mul_smul,size_smul,←h,←size_smul,inv_smul_smul₀ t]

lemma agree.symm (h : agree x y) : agree y x := by
  obtain ⟨b,k,z⟩ := h
  exact agree.by_scale k one_ne_zero (by rw [one_smul,z])

structure Separate (z : I → FieldAt u p) : Prop where
  nz : ∀ i,z i ≠ 0
  unique : ∀ i j,agree (z i) (z j) → i=j

variable {f : I → FieldAt u p}

lemma Separate.unique_term (s : Separate f) {i j : I}
    (w : 0 < size (a • f i)) (h : size (a • f i)=size (b • f j)) : i=j := by
  apply s.unique
  apply agree.by_scale _ _ h
  · rintro rfl;simp at w
  rintro rfl;rw [h] at w;simp at w

theorem Separate.independent (s : Separate f) : LinearIndependent ℚ_[p] f := by
  apply linearIndependent_iff'.mpr
  intro t g e j m
  by_contra h
  obtain ⟨i,k,r⟩ := exists_max_image t (fun j => size (g j • f j)) ⟨j,m⟩
  have w := (size_pos (smul_ne_zero h (s.nz j))).trans_le (r j m)
  have z := top_term (f:=fun i => g i • f i) k w (fun l b c =>
    lt_of_le_of_ne (r l b) fun q => c (s.unique_term w q.symm).symm)
  rw [e,size_zero] at z
  exact w.ne z

end
end SigmaHarp

/-! Maximize the family of distinct relative sizes in a p-adic subspace. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}

lemma maximal (V : Submodule ℚ_[p] (FieldAt u p)) :
    ∃ A : Set V, Separate (fun i : A => (i.val:FieldAt u p)) ∧
      ∀ x : V,x ≠ 0 → ∃ y : A,agree (x:FieldAt u p) y.val := by
  let S : Set (Set V) := {T | (∀ x∈T,(x:FieldAt u p)≠0) ∧
    ∀ x∈T,∀ y∈T,agree (x:FieldAt u p) y → x=y}
  have k : ∃ A, Maximal (fun T => T∈S) A := by
    apply zorn_subset
    intro c h t
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun s m => Set.subset_sUnion_of_mem m⟩
    · intro x b
      obtain ⟨s,m,n⟩ := Set.mem_sUnion.mp b
      exact (h m).1 x n
    intro x b y g e
    obtain ⟨s,m,n⟩ := Set.mem_sUnion.mp b
    obtain ⟨r,w,v⟩ := Set.mem_sUnion.mp g
    rcases t.total w m with l|l
    · exact (h m).2 x n y (l v) e
    exact (h w).2 x (l n) y v e
  obtain ⟨A,r,q⟩ := k
  refine ⟨A,⟨fun i => r.1 _ i.property,fun i j h =>
    Subtype.ext (r.2 _ i.property _ j.property h)⟩,?_⟩
  intro x t
  by_contra! g
  have a : insert x A ∈ S := by
    refine ⟨?_,?_⟩
    · rintro y (rfl|h)
      · exact fun e => t (Subtype.ext e)
      exact r.1 y h
    rintro y (rfl|b) z (rfl|c) e
    · rfl
    · exact (g ⟨z,c⟩ e).elim
    · exact (g ⟨y,b⟩ e.symm).elim
    exact r.2 y b z c e
  have m : x∈A := q a (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact g ⟨x,m⟩ (agree.refl _)

end
end SigmaHarp

/-! A basis with distinct relative sizes in every finite-dimensional p-adic space of germs. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}

lemma covers (g : ∀ x : V,x ≠ 0 → ∃ i,agree (x:FieldAt u p) (f i)) (t : Finset I)
    (x : V) (w : ∀ z : FieldAt u p,size z ≤ size (x:FieldAt u p) →
      ∀ i,agree z (f i) → i∈t) :
    x ∈ Submodule.span ℚ_[p] (Set.range f) := by
  induction t using Finset.strongInductionOn generalizing x with
  | _ t ih =>
    by_cases e : x=0
    · rw [e]; exact Submodule.zero_mem _
    obtain ⟨i,b⟩ := g x e
    have z := w x le_rfl i b
    obtain ⟨a,k,l⟩ := b
    have h : a • (f i:FieldAt u p)≠0 := by
      intro j
      rw [j,size_zero,size_zero_iff] at l
      exact e (Subtype.ext l)
    obtain ⟨c,m⟩ := drop l h
    have q : x-c • a • f i ∈ Submodule.span ℚ_[p] (Set.range f) := by
      apply ih (t.erase i) (erase_ssubset z)
      intro y n j r
      apply mem_erase.mpr
      refine ⟨?_,w y (n.trans (m.lt.trans_eq l.symm).le) j r⟩
      rintro rfl
      obtain ⟨v,u,g⟩ := r
      exact (m.rescale k v u).not_ge (g ▸ n)
    exact (Submodule.sub_mem_iff_left _
      (Submodule.smul_mem _ c (Submodule.smul_mem _ a (Submodule.subset_span
        (Set.mem_range_self i))))).mp q

theorem basis (V : Submodule ℚ_[p] (FieldAt u p)) [FiniteDimensional ℚ_[p] V] :
    ∃ (I : Type) (_ : Fintype I) (b : Module.Basis I ℚ_[p] V),
      Separate (fun i => (b i : FieldAt u p)) := by
  obtain ⟨A,s,h⟩ := maximal V
  have l : LinearIndependent ℚ_[p] (fun i : A => i.val) :=
    LinearIndependent.of_comp V.subtype s.independent
  let : Finite A := l.finite
  let : Fintype A := Fintype.ofFinite A
  have e : ⊤ ≤ Submodule.span ℚ_[p] (Set.range (fun i : A => i.val)) :=
    fun x _ => covers h univ x (fun _ _ _ _ => mem_univ _)
  refine ⟨A,inferInstance,Module.Basis.mk l e,?_⟩
  simpa only [Module.Basis.mk_apply] using s

end
end SigmaHarp

/-! Coordinate functionals for a finite space of germs with separated basis vectors. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}

structure Chart (u : Ultrafilter ℕ) (p : ℕ) [Fact p.Prime] (I : Type) where
  elem : I → FieldAt u p
  loc : FieldAt u p →ₗ[ℚ_[p]] (I → ℚ_[p])
  sep : Separate elem

variable [Fintype I] (D : Chart u p I)

def Chart.part (x : FieldAt u p) (i : I) := D.loc x i • D.elem i
def Chart.has (x : FieldAt u p) := ∑ i,D.part x i=x

theorem chart (V : Submodule ℚ_[p] (FieldAt u p)) [FiniteDimensional ℚ_[p] V] :
    ∃ (I : Type) (_ : Fintype I) (D : Chart u p I),
      (∀ i,D.elem i∈V) ∧ (∀ x∈V,D.has x) := by
  obtain ⟨I,g,b,s⟩ := basis V
  obtain ⟨f,h⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let D : Chart u p I :=
    ⟨fun i => b i,b.equivFun.toLinearMap.comp f,s⟩
  refine ⟨I,g,D,fun i => (b i).property,?_⟩
  intro x z
  let y : V := ⟨x,z⟩
  have r : f x=y := LinearMap.congr_fun h y
  change ∑ i,b.equivFun (f x) i • ((b i) : FieldAt u p)=x
  rw [r]
  simpa only [map_sum,map_smul] using! congrArg V.subtype (b.sum_equivFun y)

lemma Chart.has.add {D : Chart u p I} (h : D.has x) (k : D.has y) : D.has (x+y) := by
  simp only [has,part,map_add,Pi.add_apply,add_smul,sum_add_distrib]
  exact congrArg₂ (· + ·) h k

lemma Chart.has.smul {D : Chart u p I} (h : D.has x) (c : ℚ_[p]) : D.has (c • x) := by
  unfold has part
  rw [map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,mul_smul,←Finset.smul_sum]
  exact congrArg (c • ·) h

end
end SigmaHarp

/-! At a standard sample take the maximum of the weighted coordinate sizes. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

def point (x : FieldAt u p) : ℕ → ℚ_[p] := Quotient.out x
lemma mk_point (x : FieldAt u p) : (point x : FieldAt u p)=x := Quotient.out_eq x

lemma read_size (x : FieldAt u p) : ((fun i => ‖point x i‖) : Value u)=size x := by
  rw [←size_mk,mk_point]

variable (D) (n)
def Chart.vector : FieldAt u p →ₗ[ℚ_[p]] (I → ℚ_[p]) where
  toFun x i := D.loc x i * point (D.elem i) n
  map_add' x y := by ext i; simp only [map_add,Pi.add_apply,add_mul]
  map_smul' c x := by ext i; simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]

def Chart.cost (x : FieldAt u p) (i : I) := ‖D.loc x i‖ * ‖point (D.elem i) n‖
def Chart.mass (x : FieldAt u p) := ‖D.vector n x‖

omit [Fintype I] in
lemma Chart.cost_nn (x : FieldAt u p) (i : I) : 0 ≤ D.cost n x i :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma Chart.mass_nn (x : FieldAt u p) : 0 ≤ D.mass n x := norm_nonneg _

lemma Chart.cost_le (x : FieldAt u p) (i : I) : D.cost n x i ≤ D.mass n x := by
  rw [cost,←norm_mul]
  exact norm_le_pi_norm (D.vector n x) i

lemma Chart.mass_le {d : ℝ} (h : 0 ≤ d) (e : ∀ i,D.cost n x i ≤ d) : D.mass n x ≤ d := by
  apply (pi_norm_le_iff_of_nonneg h).mpr
  intro i
  change ‖D.loc x i * point (D.elem i) n‖ ≤ d
  rw [norm_mul]
  exact e i

lemma Chart.mass_add (x y : FieldAt u p) :
    D.mass n (x+y) ≤ max (D.mass n x) (D.mass n y) := by
  unfold mass
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma Chart.mass_smul (c : ℚ_[p]) (x : FieldAt u p) :
    D.mass n (c • x) = ‖c‖*D.mass n x := by
  unfold mass
  rw [map_smul,norm_smul]

end
end SigmaHarp

/-! Every nonzero represented germ has a unique leading term. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

lemma Chart.lead (h : D.has x) (e : x≠0) :
    ∃ i,size (D.part x i)=size x ∧
      ∀ j,size (D.part x j) ≤ size (D.part x i) := by
  have z : ∃ j,D.part x j ≠ 0 := by
    by_contra! g
    exact e (h.symm.trans (sum_eq_zero fun i _ => g i))
  obtain ⟨j,k⟩ := z
  obtain ⟨i,r,u⟩ := exists_max_image univ (fun i => size (D.part x i)) ⟨j,mem_univ _⟩
  have p := (size_pos k).trans_le (u j (mem_univ _))
  have w := top_term (f:=D.part x) r p (fun l b c =>
    lt_of_le_of_ne (u l b) fun q => c (D.sep.unique_term p q.symm).symm)
  rw [show ∑ i,D.part x i=x from h] at w
  exact ⟨i,w.symm,fun j => u j (mem_univ _)⟩

omit [Fintype I] in
lemma Chart.cost_size (D : Chart u p I) (x : FieldAt u p) (i : I) :
    ((fun n => D.cost n x i) : Value u)=size (D.part x i) := by
  rw [part,size_smul,←read_size]
  rfl

omit [Fintype I] in
lemma Chart.same (h : 0 < size (D.part x i)) (g : size (D.part x i)=size (D.part y j)) :
    D.cost n x i=D.cost n y j := by
  obtain rfl := D.sep.unique_term h g
  unfold cost
  rw [scale_cancel (D.sep.nz _) g]

lemma Chart.floor (h : D.has y) (g : size (D.part x i)=size y) :
    D.cost n x i ≤ D.mass n y := by
  by_cases e : y=0
  · rw [e,size_zero,size_zero_iff] at g
    have v := (smul_eq_zero.mp g).resolve_right (D.sep.nz i)
    unfold cost
    rw [v,norm_zero,zero_mul]
    exact D.mass_nn _ _
  obtain ⟨j,r,_⟩ := Chart.lead h e
  rw [Chart.same (g.symm ▸ size_pos e : 0 < size (D.part x i)) (g.trans r.symm) (n:=n)]
  exact D.cost_le _ _ _

end
end SigmaHarp

/-! For every fixed germ its sampled cost eventually realizes the lowest cost at its size. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

def Chart.Tight (D : Chart u p I) (n : ℕ) (x : FieldAt u p) :=
  ∀ y,D.has y → size x=size y → D.mass n x ≤ D.mass n y

lemma Chart.Tight.smul (h : D.Tight n x) (a : ℚ_[p]) : D.Tight n (a • x) := by
  intro y v z
  by_cases t : a=0
  · rw [D.mass_smul,t,norm_zero,zero_mul]
    exact D.mass_nn _ _
  have k : size x = size (a⁻¹ • y) := by
    rw [size_smul,←z,←size_smul,inv_smul_smul₀ t]
  have r := mul_le_mul_of_nonneg_left (h _ (v.smul a⁻¹) k) (norm_nonneg a)
  rwa [←D.mass_smul,←D.mass_smul,smul_inv_smul₀ t] at r

theorem Chart.tight (h : D.has x) :
    ∀ᶠ n in u,D.Tight n x ∧ D.mass n x = ‖point x n‖ := by
  by_cases e : x=0
  · rw [e]
    have k : ((fun n => ‖point (0 : FieldAt u p) n‖) : Value u)=0 :=
      (read_size _).trans size_zero
    filter_upwards [Germ.coe_eq.mp k] with n t
    have g : D.mass n 0 = 0 := by rw [mass,map_zero,norm_zero]
    refine ⟨fun y _ _ => g.trans_le (D.mass_nn _ _),g.trans ?_⟩
    exact t.symm
  obtain ⟨i,r,w⟩ := D.lead h e
  have a : ∀ᶠ n in u,D.cost n x i = ‖point x n‖ :=
    Germ.coe_eq.mp ((D.cost_size x i).trans (r.trans (read_size _).symm))
  have b : ∀ᶠ n in u,∀ j,D.cost n x j ≤ D.cost n x i := by
    rw [eventually_all]
    intro j
    exact Germ.coe_le.mp ((D.cost_size x j).trans_le
      ((w j).trans_eq (D.cost_size x i).symm))
  filter_upwards [a,b] with n m k
  have v := D.mass_le n (D.cost_nn _ _ i) k
  exact ⟨fun _ t l => v.trans (Chart.floor t (r.trans l)),(v.antisymm (D.cost_le _ _ _)).trans m⟩

lemma Chart.mass_size (h : D.has x) : ((fun n => D.mass n x) : Value u)=size x :=
  (Germ.coe_eq.mpr ((Chart.tight h).mono fun _ e => e.2)).trans (read_size x)

end
end SigmaHarp

/-! Split off the tied maximal terms and use their leading germ to prevent cancellation. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

lemma Chart.has.sum {t : Finset J} {m : J → FieldAt u p} (g : ∀ i∈t,D.has (m i)) :
    D.has (∑ i∈t,m i) := by
  induction t using Finset.induction_on with
  | empty => simp [Chart.has,Chart.part]
  | @insert j t e ih =>
    rw [sum_insert e]
    exact (g j (mem_insert_self ..)).add (ih fun _ h => g _ (mem_insert_of_mem h))

lemma Chart.mass_part {m : J → FieldAt u p} {c : ℝ} {t : Finset J}
    (p : 0 < c) (g : ∀ i∈t,D.mass n (m i) < c) :
    D.mass n (∑ i∈t,m i) < c := by
  induction t using Finset.induction_on with
  | empty => simpa [mass]
  | @insert j t e ih =>
    rw [sum_insert e]
    exact (D.mass_add _ _ _).trans_lt (max_lt (g j (mem_insert_self ..))
      (ih fun _ h => g _ (mem_insert_of_mem h)))

theorem Chart.cluster_bound {t : Finset J} {m : J → FieldAt u p} {i : J}
    (e : i∈t) (a : ∀ j∈t,D.has (m j)) (r : D.Tight n (m i))
    (pi : 0 < size (m i)) (w : ∀ j∈t,D.mass n (m j) ≤ D.mass n (m i))
    (v : ∀ j∈t,D.mass n (m j)=D.mass n (m i) → j≠i → size (m j) < size (m i)) :
    D.mass n (m i) ≤ D.mass n (∑ j∈t,m j) := by
  let S := t.filter (fun j => D.mass n (m j) = D.mass n (m i))
  have g : size (∑ j∈S,m j)=size (m i) :=
    top_term (mem_filter.mpr ⟨e,rfl⟩) pi fun j s =>
      v j (mem_filter.mp s).1 (mem_filter.mp s).2
  have l := r _ (Chart.has.sum fun j s => a j (mem_filter.mp s).1) g.symm
  by_contra! b
  have k : D.mass n (∑ j∈t \ S,m j) < D.mass n (m i) := by
    apply Chart.mass_part ((D.mass_nn _ _).trans_lt b)
    intro j h
    obtain ⟨z,c⟩ := mem_sdiff.mp h
    exact lt_of_le_of_ne (w j z) fun e => c (mem_filter.mpr ⟨z,e⟩)
  have h : ∑ j∈S,m j=(∑ j∈t,m j)+(-1:ℚ_[p]) • ∑ j∈t \ S,m j := by
    rw [neg_smul,one_smul,←sub_eq_add_neg,eq_sub_iff_add_eq,add_comm,
      sum_sdiff (filter_subset _ _)]
  rw [h] at l
  have d := l.trans (D.mass_add _ _ _)
  rw [mass_smul,norm_neg,norm_one,one_mul] at d
  exact (max_lt b k).not_ge d

end
end SigmaHarp

/-! Break a tie in the sampled sizes by the size in the ultrapower. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

structure Peak (D : Chart u p I) (n : ℕ) (x : FieldAt u p) (i : I) : Prop where
  pos : 0 < D.mass n x
  eq : D.cost n x i = D.mass n x
  alive : 0 < size (D.part x i)
  top : ∀ j,D.cost n x j = D.mass n x → size (D.part x j) ≤ size (D.part x i)

lemma Chart.peak (g : 0 < D.mass n x) : ∃ i,Peak D n x i := by
  let T := univ.filter fun i => D.cost n x i=D.mass n x
  have t : T.Nonempty := by
    by_contra e
    apply g.not_ge
    have z : D.mass n x < D.mass n x := by
      apply (pi_norm_lt_iff g).mpr
      intro i
      change ‖D.loc x i * point (D.elem i) n‖ < _
      rw [norm_mul]
      exact lt_of_le_of_ne (D.cost_le _ _ _) fun s =>
        e ⟨i,mem_filter.mpr ⟨mem_univ _,s⟩⟩
    exact (z.false).elim
  obtain ⟨i,h,w⟩ := exists_max_image T (fun i => size (D.part x i)) t
  have v := (mem_filter.mp h).2
  refine ⟨i,g,v,?_,fun j k => w j (mem_filter.mpr ⟨mem_univ _,k⟩)⟩
  apply size_pos
  intro b
  have a := (smul_eq_zero.mp b).resolve_right (D.sep.nz i)
  rw [←v,Chart.cost,a,norm_zero,zero_mul] at g
  exact g.false

lemma Peak.strict (h : Peak D n x i) (a : D.cost n x j = D.mass n x) (b : j≠i) :
    size (D.part x j) < size (D.part x i) :=
  lt_of_le_of_ne (h.top j a) fun e => b (D.sep.unique_term h.alive e.symm).symm

lemma factors {u v w z : ℝ} (p₀ : 0 ≤ u) (p₁ : 0 < v) (p₂ : 0 < z)
    (a : u ≤ v) (b : w ≤ z) (r : u*w=v*z) : u=v ∧ w=z := by
  have s := a.eq_of_not_lt fun l =>
    (r.not_lt ((mul_le_mul_of_nonneg_left b p₀).trans_lt (mul_lt_mul_of_pos_right l p₂)))
  rw [s] at r
  exact ⟨s,mul_left_cancel₀ p₁.ne' r⟩

end
end SigmaHarp

/-! It suffices to test products of basis vectors at the chosen sample. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}

structure Fit (D : Chart u p I) (E : Chart u p J) (n : ℕ) : Prop where
  test : ∀ i j,E.has (D.elem i * D.elem j)
  tight : ∀ i j,E.Tight n (D.elem i * D.elem j)
  scalar : ∀ i j,E.mass n (D.elem i * D.elem j) = ‖point (D.elem i) n‖ * ‖point (D.elem j) n‖

lemma fit (h : ∀ i j,E.has (D.elem i * D.elem j)) : ∀ᶠ n in u,Fit D E n := by
  have a : ∀ᶠ n in u,∀ i j,E.Tight n (D.elem i * D.elem j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (Chart.tight (h i j)).mono fun _ t => t.1
  have b : ∀ᶠ n in u,∀ i j,E.mass n (D.elem i * D.elem j) =
      ‖point (D.elem i) n‖ * ‖point (D.elem j) n‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => Germ.coe_eq.mp ?_
    rw [Chart.mass_size (h i j),size_mul,←read_size,←read_size]
    rfl
  exact (a.and b).mono fun _ t => ⟨h,t.1,t.2⟩

lemma multiply (a b : ℚ_[p]) (v w : FieldAt u p) :
    (a • v)*(b • w)=(a*b) • (v*w) := by
  induction v using Germ.inductionOn with | _ f =>
  induction w using Germ.inductionOn with | _ g =>
  rw [←Germ.coe_smul,←Germ.coe_smul,←Germ.coe_mul,←Germ.coe_mul,←Germ.coe_smul]
  exact Germ.coe_eq.mpr (.of_forall fun i => mul_mul_mul_comm a (f i) b (g i))

variable (D)
def Chart.item (x y : FieldAt u p) (a : I × I) := D.part x a.1 * D.part y a.2

lemma Chart.product_sum (h : D.has x) (k : D.has y) :
    ∑ a,D.item x y a = x*y := by
  rw [Fintype.sum_prod_type]
  simp only [item,←Finset.mul_sum,show ∑ i,D.part y i=y from k,←Finset.sum_mul,
    show ∑ i,D.part x i=x from h]

omit [Fintype I] in
lemma Chart.item_eq (x y : FieldAt u p) (a : I × I) :
    D.item x y a = (D.loc x a.1 * D.loc y a.2) • (D.elem a.1 * D.elem a.2) := by
  rw [item,part,part,multiply]
variable {D}

omit [Fintype I] in
lemma Fit.cost (s : Fit D E n) (x y : FieldAt u p) (a : I × I) :
    E.mass n (D.item x y a) = D.cost n x a.1 * D.cost n y a.2 := by
  rw [Chart.item_eq,Chart.mass_smul,s.scalar,norm_mul,Chart.cost,Chart.cost]
  ring

end
end SigmaHarp

/-! The pair of leading terms is the unique largest in the germ among the maximal products. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}

lemma Fit.strict (s : Fit D E n) (a : Peak D n x i) (b : Peak D n y j) (q : I × I)
    (h : E.mass n (D.item x y q) = E.mass n (D.item x y (i,j))) (e : q ≠ (i,j)) :
    size (D.item x y q) < size (D.item x y (i,j)) := by
  rcases q with ⟨k,l⟩
  simp only [s.cost,a.eq,b.eq] at h
  obtain ⟨r,t⟩ := factors (D.cost_nn _ _ _) a.pos b.pos (D.cost_le _ _ _) (D.cost_le _ _ _) h
  simp only [Chart.item,size_mul]
  by_cases g : k=i
  · subst k
    exact mul_lt_mul_of_pos_left (b.strict t fun z => e (Prod.ext rfl z)) a.alive
  exact (mul_le_mul_of_nonneg_left (b.top _ t) (size_nn _)).trans_lt
    (mul_lt_mul_of_pos_right (a.strict r g) b.alive)

lemma Fit.ge (s : Fit D E n) (h : D.has x) (g : D.has y)
    (a : Peak D n x i) (b : Peak D n y j) :
    D.mass n x * D.mass n y ≤ E.mass n (x*y) := by
  rw [←D.product_sum h g,←a.eq,←b.eq]
  change D.cost n x (i,j).1 * D.cost n y (i,j).2 ≤ _
  rw [←s.cost]
  apply Chart.cluster_bound (mem_univ _)
  · intro q _
    rw [Chart.item_eq]
    exact (s.test _ _).smul _
  · rw [Chart.item_eq]
    exact (s.tight _ _).smul _
  · rw [Chart.item,size_mul]
    exact mul_pos a.alive b.alive
  · intro q _
    simp only [s.cost,a.eq,b.eq]
    exact mul_le_mul (D.cost_le _ _ _) (D.cost_le _ _ _) (D.cost_nn _ _ _) (D.mass_nn _ _)
  intro q _
  exact s.strict a b q

end
end SigmaHarp

/-! The weighted norm of every product equals the product of the weighted norms. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}

theorem Fit.mul (s : Fit D E n) (h : D.has x) (g : D.has y) :
    E.mass n (x*y) = D.mass n x * D.mass n y := by
  apply le_antisymm
  · by_contra! v
    have w := (mul_nonneg (D.mass_nn n x) (D.mass_nn n y)).trans_lt v
    apply lt_irrefl (E.mass n (x*y))
    conv_lhs => rw [←D.product_sum h g]
    apply Chart.mass_part w
    intro q _
    rw [s.cost]
    exact (mul_le_mul (D.cost_le _ _ _) (D.cost_le _ _ _)
      (D.cost_nn _ _ _) (D.mass_nn _ _)).trans_lt v
  rcases (D.mass_nn n x).eq_or_lt with e|a
  · rw [←e,zero_mul];exact E.mass_nn _ _
  rcases (D.mass_nn n y).eq_or_lt with e|b
  · rw [←e,mul_zero];exact E.mass_nn _ _
  obtain ⟨i,c⟩ := Chart.peak a
  obtain ⟨j,d⟩ := Chart.peak b
  exact s.ge h g c d

lemma Fit.equal (s : Fit D E n) (o : D.has 1) (r : D.mass n 1=1) (h : D.has x) :
    E.mass n x=D.mass n x := by
  simpa only [r,mul_one] using s.mul h o

lemma Fit.self (s : Fit D E n) (o : D.has 1) (r : D.mass n 1=1)
    (h : D.has x) (g : D.has y) (z : D.has (x*y)) :
    D.mass n (x*y)=D.mass n x * D.mass n y :=
  (s.equal o r z).symm.trans (s.mul h g)

end
end SigmaHarp

/-! Enlarge the finite-dimensional input space by all pairwise products. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}
variable {A Q : ℕ → FieldAt u p}

lemma product_space (G : Chart u p I) :
    ∃ W : Submodule ℚ_[p] (FieldAt u p),FiniteDimensional ℚ_[p] W ∧
      ∀ x y,G.has x → G.has y → x*y∈W := by
  let g : I × I → FieldAt u p := fun q => G.elem q.1 * G.elem q.2
  let W := Submodule.span ℚ_[p] (Set.range g)
  refine ⟨W,Module.Finite.span_of_finite _ (Set.finite_range g),?_⟩
  intro x y h z
  rw [←G.product_sum h z]
  exact W.sum_mem fun q _ => by
    rw [Chart.item_eq]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self q))

lemma enlarge (V : Submodule ℚ_[p] (FieldAt u p)) [FiniteDimensional ℚ_[p] V] (o : 1∈V) :
    ∃ (I : Type) (_ : Fintype I) (D : Chart u p I),
      (∀ x∈V,D.has x) ∧ ∀ x∈V,D.has (x^2) := by
  obtain ⟨L,l,G,_,v⟩ := chart V
  obtain ⟨W,m,w⟩ := product_space G
  obtain ⟨T,t,D,_,z⟩ := chart W
  refine ⟨T,t,D,fun x h => z x ?_,fun x h => z (x^2) ?_⟩
  · simpa only [mul_one] using w _ _ (v x h) (v _ o)
  rw [sq]
  exact w _ _ (v x h) (v x h)

lemma extend (D : Chart u p I) :
    ∃ (J : Type) (_ : Fintype J) (E : Chart u p J),∀ᶠ n in u,Fit D E n := by
  let g : I × I → FieldAt u p := fun q => D.elem q.1 * D.elem q.2
  let W := Submodule.span ℚ_[p] (Set.range g)
  let : FiniteDimensional ℚ_[p] W := Module.Finite.span_of_finite _ (Set.finite_range g)
  obtain ⟨T,t,E,_,w⟩ := chart W
  exact ⟨T,t,E,fit fun i j => w _ (Submodule.subset_span (Set.mem_range_self (i,j)))⟩

end
end SigmaHarp

/-! The transition preserves the sampled unit box once all actual coordinates have p-adic norm one. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}
variable {A Q : ℕ → FieldAt u p}

lemma Fit.step {a q b r : FieldAt u p} (s : Fit D E n)
    (o : D.has 1) (w : D.mass n 1=1)
    (ha : D.has a) (hq : D.has q) (h₂ : D.has (q^2)) (hb : D.has b) (hr : D.has r)
    (h₃ : D.has (r^2))
    (h : b*r^2+1=(a+1)*(q^2+q+1))
    (i : D.mass n a=1) (j : D.mass n q=1) :
    D.mass n b*(D.mass n r)^2 ≤ 1 := by
  have k (x : FieldAt u p) (g : D.has x) (m : D.has (x^2)) :
      D.mass n (x^2)=D.mass n x ^2 := by
    rw [sq] at m
    rw [sq,sq,s.self o w g g m]
  rw [←k r hr h₃,←s.mul hb h₃,eq_sub_iff_add_eq.mpr h,sub_eq_add_neg]
  apply (E.mass_add _ _ _).trans
  apply max_le
  · rw [s.mul (ha.add o) ((h₂.add hq).add o)]
    have y : D.mass n (a+1) ≤ 1 :=
      (D.mass_add _ _ _).trans (max_le i.le w.le)
    have l : D.mass n (q^2+q) ≤ 1 := (D.mass_add _ _ _).trans
      (max_le (by rw [k q hq h₂,j,one_pow]) j.le)
    have t := (D.mass_add n (q^2+q) 1).trans (max_le l w.le)
    exact (mul_le_mul y t (D.mass_nn _ _) zero_le_one).trans (by simp)
  rw [show -(1:FieldAt u p)=(-1:ℚ_[p]) • (1:FieldAt u p) by simp,E.mass_smul,
    norm_neg,norm_one,one_mul,s.equal o w o,w]

lemma force {x y : ℝ} (g : 1 ≤ x) (h : 1 ≤ y) (v : x*y^2 ≤ 1) :
    x=1 ∧ y=1 := by
  have z := one_le_pow₀ h (n:=2)
  have a := (le_mul_of_one_le_right (zero_le_one.trans g) z).trans v
  have b := (le_mul_of_one_le_left (zero_le_one.trans z) g).trans v
  exact ⟨a.antisymm g,(le_of_sq_le_sq (by simpa using b) zero_le_one).antisymm h⟩

end
end SigmaHarp

/-! A single ordinary sample controls the whole infinite list of coefficient vectors. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}
variable {A Q : ℕ → FieldAt u p}

lemma Chart.one (h : D.has x) (s : size x=1) : ∀ᶠ n in u,D.mass n x=1 :=
  Germ.coe_eq.mp ((Chart.mass_size h).trans s)

lemma positive (D : Chart u p I) : ∀ᶠ n in u,∀ i,0 < ‖point (D.elem i) n‖ := by
  apply eventually_all.mpr
  intro i
  exact Germ.coe_pos.mp ((size_pos (D.sep.nz i)).trans_eq (read_size _).symm)

def Law (A Q : ℕ → FieldAt u p) :=
  (∀ i,size (A i)=1 ∧ size (Q i)=1) ∧
  ∀ i,A (i+1)*Q (i+1)^2+1=(A i+1)*(Q i^2+Q i+1)

theorem uniform (v : Law A Q) (o : D.has 1)
    (s : ∀ i,D.has (A i) ∧ D.has (Q i) ∧ D.has (Q i^2)) :
    ∃ n,(∀ i,0 < ‖point (D.elem i) n‖) ∧ ∀ i,D.mass n (A i)=1 ∧ D.mass n (Q i)=1 := by
  obtain ⟨J,j,E,h⟩ := extend D
  have g := (positive D).and (h.and ((Chart.one o size_one).and
    ((Chart.tight o).and ((Chart.one (s 0).1 (v.1 0).1).and
      (Chart.one (s 0).2.1 (v.1 0).2)))))
  obtain ⟨n,r,f,w,⟨t,_⟩,a,b⟩ := g.exists
  refine ⟨n,r,?_⟩
  intro i
  induction i with
  | zero => exact ⟨a,b⟩
  | succ i ih =>
    have y := f.step o w (s i).1 (s i).2.1 (s i).2.2 (s _).1 (s _).2.1
      (s _).2.2 (v.2 i) ih.1 ih.2
    exact force (w.symm.trans_le (t _ (s _).1 (size_one.trans (v.1 _).1.symm)))
      (w.symm.trans_le (t _ (s _).2.1 (size_one.trans (v.1 _).2.symm))) y

end
end SigmaHarp

/-! All p-adic linear functionals are bounded on both prime sequences in finite dimension. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {x y z : FieldAt u p} {a b c : ℚ_[p]} {r s : Value u} {I J : Type}
variable {V : Submodule ℚ_[p] (FieldAt u p)} {f : I → V}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}
variable {A Q : ℕ → FieldAt u p}

lemma control (r : ∀ i,0 < ‖point (D.elem i) n‖) (l : FieldAt u p →ₗ[ℚ_[p]] ℚ_[p])
    (h : D.has x) (g : D.mass n x=1) :
    ‖l x‖ ≤ ∑ i,(1 / ‖point (D.elem i) n‖)*‖l (D.elem i)‖ := by
  have e : l x=∑ i,D.loc x i • l (D.elem i) := by
    simpa only [Chart.part,map_sum,map_smul] using congrArg l h.symm
  rw [e]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (r i)).mpr ((D.cost_le n x i).trans_eq g))
    (norm_nonneg _)

theorem bounded (v : Law A Q) (V : Submodule ℚ_[p] (FieldAt u p))
    [FiniteDimensional ℚ_[p] V] (o : 1∈V) (b : ∀ i,A i∈V ∧ Q i∈V)
    (l : FieldAt u p →ₗ[ℚ_[p]] ℚ_[p]) : ∃ C : ℝ,∀ i,‖l (A i)‖≤ C ∧ ‖l (Q i)‖≤ C := by
  obtain ⟨I,t,D,d,y⟩ := enlarge V o
  obtain ⟨n,r,w⟩ := uniform v (d 1 o)
    (fun i => ⟨d _ (b i).1,d _ (b i).2,y _ (b i).2⟩)
  exact ⟨_,fun i => ⟨control r l (d _ (b i).1) (w i).1,control r l (d _ (b i).2) (w i).2⟩⟩

end
end SigmaHarp

/-! Rational independence of rational-valued germs persists over the p-adic field. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}

abbrev R (u : Ultrafilter ℕ) := Germ (u : Filter ℕ) ℚ

def put (u : Ultrafilter ℕ) (p : ℕ) [Fact p.Prime] : R u →+* FieldAt u p where
  toFun := Germ.map fun r => (r:ℚ_[p])
  map_zero' := by
    change Germ.const ((0:ℚ):ℚ_[p]) = (0 : FieldAt u p)
    rw [Rat.cast_zero];rfl
  map_one' := by
    change Germ.const ((1:ℚ):ℚ_[p]) = (1 : FieldAt u p)
    rw [Rat.cast_one];rfl
  map_add' x y := by
    induction x using Germ.inductionOn with | _ a =>
    induction y using Germ.inductionOn with | _ b =>
    rw [←Germ.coe_add,Germ.map_coe,Germ.map_coe,Germ.map_coe,←Germ.coe_add]
    exact Germ.coe_eq.mpr (.of_forall fun i => Rat.cast_add _ _)
  map_mul' x y := by
    induction x using Germ.inductionOn with | _ a =>
    induction y using Germ.inductionOn with | _ b =>
    rw [←Germ.coe_mul,Germ.map_coe,Germ.map_coe,Germ.map_coe,←Germ.coe_mul]
    exact Germ.coe_eq.mpr (.of_forall fun i => Rat.cast_mul _ _)

def down (u : Ultrafilter ℕ) (L : ℚ_[p] →ₗ[ℚ] ℚ) : FieldAt u p →+ R u where
  toFun := Germ.map L
  map_zero' := by
    change Germ.const (L 0) = (0 : R u)
    rw [map_zero];rfl
  map_add' x y := by
    induction x using Germ.inductionOn with | _ a =>
    induction y using Germ.inductionOn with | _ b =>
    rw [←Germ.coe_add,Germ.map_coe,Germ.map_coe,Germ.map_coe,←Germ.coe_add]
    exact Germ.coe_eq.mpr (.of_forall fun i => map_add L _ _)

lemma reflect (L : ℚ_[p] →ₗ[ℚ] ℚ) (a : ℚ_[p]) (x : R u) :
    down u L (a • put u p x)=L a • x := by
  induction x using Germ.inductionOn with | _ f =>
  change Germ.map L (a • ((fun i => (f i:ℚ_[p])) : FieldAt u p))=_
  rw [←Germ.coe_smul,Germ.map_coe,←Germ.coe_smul]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro i
  change L (a * (f i:ℚ_[p]))=L a * f i
  rw [mul_comm,←Rat.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem persist (p : ℕ) [Fact p.Prime] {f : I → R u} (h : LinearIndependent ℚ f) :
    LinearIndependent ℚ_[p] (fun i => put u p (f i)) := by
  rw [linearIndependent_iff'] at h ⊢
  intro s g e i m
  by_contra z
  obtain ⟨L,t⟩ := Module.Projective.exists_dual_ne_zero ℚ z
  apply t
  have k := congrArg (down u L) e
  simp only [map_sum,map_zero,reflect] at k
  exact h _ _ k i m

end
end SigmaHarp

/-! Read individual rational coefficients using p-adic linear functionals. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}

lemma project {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {f : I → M} (h : LinearIndependent K f) (i : I) :
    ∃ L : M →ₗ[K] K,∀ j,L (f j) = if j=i then 1 else 0 := by
  let V := Submodule.span K (Set.range f)
  obtain ⟨g,s⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  refine ⟨(Finsupp.lapply i).comp (h.repr.comp g),fun j => ?_⟩
  let x : V := ⟨f j,Submodule.subset_span (Set.mem_range_self j)⟩
  have e : g (f j)=x := LinearMap.congr_fun s x
  change h.repr (g (f j)) i = _
  rw [e,h.repr_eq_single j _ rfl,Finsupp.single_apply]

variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}

def comb (f : I → R u) (g : I → ℚ) := ∑ i,g i • f i

lemma put_smul (p : ℕ) [Fact p.Prime] (x : R u) (c : ℚ) :
    put u p (c • x)=(c:ℚ_[p]) • put u p x := by
  induction x using Germ.inductionOn with | _ b =>
  rw [←Germ.coe_smul]
  change ((fun i => ((c • b) i:ℚ_[p])) : FieldAt u p)=
    (c:ℚ_[p]) • ((fun i => (b i:ℚ_[p])) : FieldAt u p)
  rw [←Germ.coe_smul]
  exact Germ.coe_eq.mpr (.of_forall fun i => Rat.cast_mul _ _)

lemma put_comb (p : ℕ) [Fact p.Prime] (f : I → R u) (g : I → ℚ) :
    put u p (comb f g)=∑ i,(g i:ℚ_[p]) • put u p (f i) := by
  simp only [comb,map_sum,put_smul]

lemma put_mem (p : ℕ) [Fact p.Prime] (e : comb f g=x) :
    put u p x ∈ Submodule.span ℚ_[p] (Set.range fun i => put u p (f i)) := by
  rw [←e,put_comb]
  apply Submodule.sum_mem
  exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma put_read {L : FieldAt u p →ₗ[ℚ_[p]] ℚ_[p]} {i : I}
    (w : ∀ j,L (put u p (f j)) = if j=i then 1 else 0) (e : comb f g=x) :
    L (put u p x)=(g i:ℚ_[p]) := by
  rw [←e,put_comb,map_sum]
  simp [map_smul,w,smul_eq_mul]

end
end SigmaHarp

/-! At every fixed prime, the coefficients on any independent rational frame remain bounded. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {A Q : ℕ → R u} {o : I → ℚ} {a q : ℕ → I → ℚ}

structure System (A Q : ℕ → R u) (f : I → R u) (o : I → ℚ) (a q : ℕ → I → ℚ) : Prop where
  free : LinearIndependent ℚ f
  one : comb f o=1
  row : ∀ i,comb f (a i)=A i ∧ comb f (q i)=Q i
  units : ∀ p : ℕ,[Fact p.Prime] → ∀ i,size (put u p (A i))=1 ∧ size (put u p (Q i))=1
  eq : ∀ i,A (i+1)*Q (i+1)^2+1=(A i+1)*(Q i^2+Q i+1)

lemma System.law (s : System A Q f o a q) (p : ℕ) [Fact p.Prime] :
    Law (fun i => put u p (A i)) (fun i => put u p (Q i)) := by
  refine ⟨s.units p,fun i => ?_⟩
  simpa only [map_add,map_mul,map_pow,map_one] using congrArg (put u p) (s.eq i)

theorem System.bounded (s : System A Q f o a q) (p : ℕ) [Fact p.Prime] (j : I) :
    ∃ C : ℝ,∀ i,‖(a i j:ℚ_[p])‖ ≤ C ∧ ‖(q i j:ℚ_[p])‖ ≤ C := by
  obtain ⟨L,t⟩ := project (persist p s.free) j
  let V := Submodule.span ℚ_[p] (Set.range fun i => put u p (f i))
  let : FiniteDimensional ℚ_[p] V := Module.Finite.span_of_finite _ (Set.finite_range _)
  have b : 1 ∈ V := by
    rw [←map_one (put u p)]
    exact put_mem p s.one
  obtain ⟨C,v⟩ := SigmaHarp.bounded (s.law p) V b
    (fun i => ⟨put_mem p (s.row i).1,put_mem p (s.row i).2⟩) L
  refine ⟨C,fun i => ?_⟩
  rw [←put_read t (s.row i).1,←put_read t (s.row i).2]
  exact v i

end
end SigmaHarp

/-! Any rational subspace containing the evaluations on an ultrafilter set is the whole coordinate space. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {z : ℕ → I → ℚ}

def dot (v w : I → ℚ) := ∑ i,v i*w i

def column (u : Ultrafilter ℕ) (z : ℕ → I → ℚ) (i : I) : R u :=
  ((fun n => z n i) : R u)

lemma read_comb (g : I → ℚ) (z : ℕ → I → ℚ) :
    comb (column u z) g = ((fun n => dot g (z n)) : R u) := by
  have e : (fun n => dot g (z n)) = ∑ i,g i • (fun n => z n i) := by
    funext i
    simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e,Germ.coe_sum]
  simp only [comb,column,Germ.coe_smul]

lemma decompose (L : (I → ℚ) →ₗ[ℚ] ℚ) (w : I → ℚ) :
    L w=dot (fun i => L (Pi.single i 1)) w := by
  have h : w=∑ i,w i • (Pi.single i (1:ℚ) : I → ℚ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem full (e : LinearIndependent ℚ (column u z)) (S : Submodule ℚ (I → ℚ))
    (h : ∀ᶠ n in u,z n∈S) : S=⊤ := by
  by_contra b
  obtain ⟨L,v,t⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr b)
  let c := fun i => L (Pi.single i 1)
  have m : comb (column u z) c=0 := by
    rw [read_comb,←Germ.coe_zero]
    apply Germ.coe_eq.mpr
    filter_upwards [h] with n j
    exact (decompose L (z n)).symm.trans (LinearMap.mem_ker.mp (t j))
  have a := Fintype.linearIndependent_iff.mp e c m
  apply v
  apply LinearMap.ext
  intro x
  rw [decompose]
  unfold dot
  exact sum_eq_zero fun i _ => mul_eq_zero_of_left (a i) _

end
end SigmaHarp

/-! For primes tending to infinity, vectors with unusually small evaluation form a rational subspace. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {z : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ} {C : ℕ → I → ℚ} {d : ℕ → ℚ}

structure Moving (P : ℕ → ℕ) : Prop where
  prime : ∀ k,(P k).Prime
  grow : Tendsto P atTop atTop


lemma tame {x : ℚ} {p : ℕ} (t : p.Prime) (h : x.den < p) : padicNorm p x ≤ 1 := by
  let : Fact p.Prime := ⟨t⟩
  have a := Padic.norm_rat_le_one (p:=p) (q:=x) (fun m =>
    h.not_ge (Nat.le_of_dvd x.den_pos m))
  rw [Padic.eq_padicNorm] at a
  exact_mod_cast a

lemma Moving.tame (s : Moving P) (x : ℚ) :
    ∀ᶠ k in atTop,padicNorm (P k) x ≤ 1 :=
  (s.grow.eventually (eventually_gt_atTop x.den)).mono fun k h =>
    SigmaHarp.tame (s.prime k) h

def Moving.space (s : Moving P) (a : (v:Filter ℕ) ≤ atTop) (C : ℕ → I → ℚ)
    (h : ∀ k,0 < d k) : Submodule ℚ (I → ℚ) where
  carrier := {y | ∀ᶠ k in v,padicNorm (P k) (dot (C k) y) < d k}
  zero_mem' := .of_forall fun k => by simpa [dot] using h k
  add_mem' := by
    intro y z f g
    simp only [Set.mem_ofPred_eq] at f g ⊢
    filter_upwards [f,g] with k r t
    let : Fact (P k).Prime := ⟨s.prime _⟩
    rw [show dot (C k) (y+z)=dot (C k) y+dot (C k) z by
      simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]]
    exact padicNorm.nonarchimedean.trans_lt (max_lt r t)
  smul_mem' := by
    intro c y f
    simp only [Set.mem_ofPred_eq] at f ⊢
    filter_upwards [f,(s.tame c).filter_mono a] with k r t
    let : Fact (P k).Prime := ⟨s.prime _⟩
    have m : dot (C k) (c • y) = c*dot (C k) y := by
      simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm c]
    rw [m,padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) t).trans_lt r

end
end SigmaHarp

/-! A moving coefficient of given size is detected at almost every ordinary specialization. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {z : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ} {C : ℕ → I → ℚ} {d : ℕ → ℚ}

theorem Moving.high (s : Moving P) (a : (v:Filter ℕ) ≤ atTop)
    (e : LinearIndependent ℚ (column u z)) (h : ∀ k,0 < d k)
    (f : ∀ k,∃ j,d k ≤ padicNorm (P k) (C k j)) :
    ∀ᶠ n in u,∀ᶠ k in v,d k ≤ padicNorm (P k) (dot (C k) (z n)) := by
  by_contra t
  have r : ∀ᶠ n in u,z n∈s.space a C h := by
    filter_upwards [Ultrafilter.eventually_not.mpr t] with n g
    exact (Ultrafilter.eventually_not.mpr g).mono fun _ w => lt_of_not_ge w
  have b := full e _ r
  have y : ∀ᶠ k in v,∀ i,padicNorm (P k) (C k i) < d k := by
    rw [eventually_all]
    intro i
    have j : (Pi.single i 1 : I → ℚ)∈s.space a C h := by rw [b];trivial
    change ∀ᶠ k in v,padicNorm (P k) (dot (C k) (Pi.single i 1)) < d k at j
    simpa [dot,Pi.single_apply] using j
  obtain ⟨k,g⟩ := y.exists
  obtain ⟨i,t⟩ := f k
  exact (g i).not_ge t

end
end SigmaHarp

/-! Simultaneously specialize every linear combination of a finite family of germs. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {L : R u →ₗ[ℚ] ℚ} {y : I → ℚ}

def quotient (u : Ultrafilter ℕ) : (ℕ → ℚ) →ₗ[ℚ] R u where
  toFun x := (x : R u)
  map_add' a b := Germ.coe_add a b
  map_smul' c a := Germ.coe_smul c a

theorem lift (u : Ultrafilter ℕ) :
    ∃ L : ℕ → R u →ₗ[ℚ] ℚ,∀ x : R u,((fun n => L n x) : R u)=x := by
  have q : Function.Surjective (quotient u) := by
    intro x
    induction x using Germ.inductionOn with | _ a =>
    exact ⟨a,rfl⟩
  obtain ⟨g,h⟩ := (quotient u).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr q)
  exact ⟨fun n => (LinearMap.proj n).comp g,fun x => LinearMap.congr_fun h x⟩

lemma apply_comb (h : ∀ i,L (f i)=y i) (c : I → ℚ) :
    L (comb f c)=dot c y := by
  simp only [comb,dot,map_sum,map_smul,h,smul_eq_mul]

lemma qsmul (x y : R u) (a : ℚ) : (a • x) * y=a • (x*y) := by
  induction x using Germ.inductionOn with | _ f =>
  induction y using Germ.inductionOn with | _ g =>
  rw [←Germ.coe_smul,←Germ.coe_mul,←Germ.coe_mul,←Germ.coe_smul]
  exact Germ.coe_eq.mpr (.of_forall fun i => mul_assoc a (f i) (g i))

lemma apply_mul (L : R u →ₗ[ℚ] ℚ) (f : I → R u) (g : I → ℚ) (x : R u) :
    L (comb f g*x) = ∑ i,g i * L (f i*x) := by
  unfold comb
  rw [Finset.sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  have e : (g i • f i) * x=g i • (f i * x) := by
    exact qsmul _ _ _
  rw [e,map_smul,smul_eq_mul]

end
end SigmaHarp

/-! Finite tests on a basis ensure all products of up to three linear forms specialize correctly. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {L : R u →ₗ[ℚ] ℚ} {y : I → ℚ}

structure Cubic (L : R u →ₗ[ℚ] ℚ) (f : I → R u) (y : I → ℚ) : Prop where
  one : L 1=1
  read : ∀ i,L (f i)=y i
  two : ∀ i j,L (f i*f j)=y i*y j
  three : ∀ i j k,L (f i*(f j*f k))=y i*(y j*y k)

lemma Cubic.pair (h : Cubic L f y) (a b : I → ℚ) :
    L (comb f a * comb f b)=dot a y * dot b y := by
  rw [apply_mul,dot,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_comm (f i),apply_mul,mul_assoc]
  congr 1
  rw [dot,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [h.two]
  ring

lemma Cubic.triple (h : Cubic L f y) (a b c : I → ℚ) :
    L (comb f a * (comb f b*comb f c))=dot a y * (dot b y*dot c y) := by
  have v (i j) : L (f i*(f j*comb f c))=y i*(y j*dot c y) := by
    rw [←mul_assoc,mul_comm (f i * f j),apply_mul,dot,Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [h.three]
    ring
  have w (i) : L (f i*(comb f b*comb f c))=y i*(dot b y*dot c y) := by
    rw [mul_left_comm,apply_mul,dot,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm (f j),v]
    ring
  rw [apply_mul,dot,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [w,mul_assoc]

end
end SigmaHarp

/-! Every transition identity on the germ family holds at a common set of ordinary specializations. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {L : R u →ₗ[ℚ] ℚ} {y : I → ℚ}

def Relates (f : I → R u) (y : I → ℚ) :=
  ∀ a q b r : I → ℚ,comb f b*comb f r^2+1=(comb f a+1)*(comb f q^2+comb f q+1) →
    dot b y * dot r y^2 + 1=(dot a y+1)*(dot q y^2+dot q y+1)

lemma realize (h : Cubic L f y) : Relates f y := by
  intro a q b r e
  have g := congrArg L e
  simp only [sq,add_mul,mul_add,map_add,mul_one,one_mul,h.one,h.pair,h.triple,
    apply_comb h.read] at g
  linear_combination g

theorem specialize (f : I → R u) : ∃ z : ℕ → I → ℚ,
    column u z=f ∧ ∀ᶠ n in u,Relates f (z n) := by
  obtain ⟨H,g⟩ := lift u
  let z n i := H n (f i)
  have o : ∀ᶠ n in u,H n 1=1 := Germ.coe_eq.mp (g 1)
  have a : ∀ᶠ n in u,∀ i j,H n (f i*f j)=z n i*z n j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => Germ.coe_eq.mp ?_
    exact (g _).trans ((congrArg₂ (· * ·) (g (f i)) (g (f j))).symm.trans
      (Germ.coe_mul _ _).symm)
  have b : ∀ᶠ n in u,∀ i j k,H n (f i*(f j*f k))=z n i*(z n j*z n k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      Germ.coe_eq.mp ?_
    have t : ((fun n => z n j*z n k) : R u)=f j*f k :=
      (Germ.coe_mul _ _).trans (congrArg₂ (· * ·) (g (f j)) (g (f k)))
    exact (g _).trans ((congrArg₂ (· * ·) (g (f i)) t).symm.trans (Germ.coe_mul _ _).symm)
  refine ⟨z,funext fun i => g (f i),?_⟩
  filter_upwards [o,a,b] with n r s t
  exact realize (L:=H n) ⟨r,fun _ => rfl,s,t⟩

end
end SigmaHarp

/-! An input of p-adic norm one has some coefficient of norm at least one. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {A Q : ℕ → R u} {o : I → ℚ} {a q : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ}

def Whole (f : I → R u) := ∀ p : ℕ,[Fact p.Prime] → ∀ i,size (put u p (f i)) ≤ 1

lemma lower (z : Whole f) (e : comb f g=x) (h : size (put u p x)=1) :
    ∃ j,1 ≤ padicNorm p (g j) := by
  by_contra! w
  have k (j : I) : ‖(g j:ℚ_[p])‖ < 1 := by
    rw [Padic.eq_padicNorm];exact_mod_cast w j
  rw [←e,put_comb] at h
  apply h.not_lt
  apply size_sum (u:=u) (p:=p) zero_lt_one
  intro i _
  rw [size_smul]
  have m : std (u:=u) ‖(g i:ℚ_[p])‖ < 1 := Germ.const_lt (k i)
  have r : 0 ≤ std (u:=u) ‖(g i:ℚ_[p])‖ := Germ.const_le (norm_nonneg _)
  exact (mul_le_of_le_one_right r (z p i)).trans_lt m

lemma dot_small {y c : I → ℚ} (g : ∀ i,padicNorm p (y i) ≤ 1)
    (v : ∀ i,padicNorm p (c i) ≤ 1) : padicNorm p (dot c y) ≤ 1 := by
  have b (s : Finset I) : padicNorm p (∑ i∈s,c i*y i) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s e ih =>
      rw [sum_insert e]
      apply padicNorm.nonarchimedean.trans
      rw [padicNorm.mul]
      exact max_le ((mul_le_of_le_one_right (padicNorm.nonneg _) (g j)).trans (v j)) ih
  exact b _

end
end SigmaHarp

/-! Detect the maximal norm of an entire row at an ordinary point for moving primes. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {A Q : ℕ → R u} {o : I → ℚ} {a q : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ}

lemma small_step {a q b r : ℚ} (h : b*r^2+1=(a+1)*(q^2+q+1))
    (v : padicNorm p a ≤ 1) (t : padicNorm p q ≤ 1) :
    padicNorm p b * (padicNorm p r)^2 ≤ 1 := by
  have a₁ := padicNorm.nonarchimedean.trans (max_le v padicNorm.one.le)
  have g : padicNorm p (q^2) ≤ 1 := by
    rw [sq,padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) t).trans t
  have k := padicNorm.nonarchimedean.trans (max_le
    (padicNorm.nonarchimedean.trans (max_le g t)) padicNorm.one.le)
  rw [sq,←padicNorm.mul,←sq,←padicNorm.mul,eq_sub_iff_add_eq.mpr h]
  apply padicNorm.sub.trans
  rw [padicNorm.mul]
  exact max_le ((mul_le_of_le_one_left (padicNorm.nonneg _) a₁).trans k) padicNorm.one.le

lemma Moving.attain (m : Moving P) (a : (v:Filter ℕ) ≤ atTop) {z : ℕ → I → ℚ}
    (e : LinearIndependent ℚ (column u z)) (C : ℕ → I → ℚ)
    (g : ∀ k,∃ j,1 ≤ padicNorm (P k) (C k j)) :
    ∀ᶠ n in u,∀ᶠ k in v,1 ≤ padicNorm (P k) (dot (C k) (z n)) ∧
      ∀ j,padicNorm (P k) (C k j) ≤ padicNorm (P k) (dot (C k) (z n)) := by
  have r (k) : ∃ j,1 ≤ padicNorm (P k) (C k j) ∧
      ∀ i,padicNorm (P k) (C k i) ≤ padicNorm (P k) (C k j) := by
    obtain ⟨i,h⟩ := g k
    obtain ⟨j,_,t⟩ := exists_max_image univ (fun r => padicNorm (P k) (C k r))
      ⟨i,mem_univ _⟩
    exact ⟨j,h.trans (t i (mem_univ _)),fun x => t x (mem_univ _)⟩
  choose w t b using r
  have u₀ := m.high a e (C:=C) (fun k => zero_lt_one.trans_le (t k)) (fun k => ⟨w k,le_rfl⟩)
  exact u₀.mono fun n h => h.mono fun k s => ⟨(t k).trans s,fun i => (b k i).trans s⟩

end
end SigmaHarp

/-! Integral coefficient rows stay integral at a moving prime, uniformly over the positions. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {A Q : ℕ → R u} {o : I → ℚ} {a q : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ}

def Clear (p : ℕ) (a q : I → ℚ) :=
  ∀ j,padicNorm p (a j) ≤ 1 ∧ padicNorm p (q j) ≤ 1

lemma System.row_step (s : System A Q f o a q) {y : I → ℚ} (k : Relates f y) (i : ℕ) :
    dot (a (i+1)) y * dot (q (i+1)) y ^2+1=
      (dot (a i) y+1)*(dot (q i) y^2+dot (q i) y+1) := by
  apply k
  rw [(s.row _).1,(s.row _).1,(s.row _).2,(s.row _).2]
  exact s.eq i

theorem System.successor (s : System A Q f o a q) (b : Whole f)
    (m : Moving P) (j : ℕ → ℕ) (c : ∀ k,Clear (P k) (a (j k)) (q (j k))) :
    ∃ k,Clear (P k) (a (j k+1)) (q (j k+1)) := by
  let v : Ultrafilter ℕ := Ultrafilter.of atTop
  have t : (v:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨z,r,h⟩ := specialize f
  have p₀ : LinearIndependent ℚ (column u z) := r.symm ▸ s.free
  have av := m.attain t p₀ (fun k => a (j k+1)) (fun k => by
    let : Fact (P k).Prime := ⟨m.prime _⟩
    exact lower b (s.row _).1 (s.units (P k) _).1)
  have qv := m.attain t p₀ (fun k => q (j k+1)) (fun k => by
    let : Fact (P k).Prime := ⟨m.prime _⟩
    exact lower b (s.row _).2 (s.units (P k) _).2)
  obtain ⟨n,w,g,d⟩ := (h.and (av.and qv)).exists
  have u₀ : ∀ᶠ k in v,∀ i,padicNorm (P k) (z n i) ≤ 1 :=
    eventually_all.mpr fun i => (m.tame _).filter_mono t
  obtain ⟨k,e,⟨x,l⟩,y,f'⟩ := (u₀.and (g.and d)).exists
  let : Fact (P k).Prime := ⟨m.prime _⟩
  have a₀ := small_step (s.row_step w (j k))
    (dot_small e (fun i => (c k i).1)) (dot_small e (fun i => (c k i).2))
  have v₀ := one_le_pow₀ y (n:=2)
  have a₁ := (le_mul_of_one_le_right (zero_le_one.trans x) v₀).trans a₀
  have a₂ := (le_mul_of_one_le_left (zero_le_one.trans v₀) x).trans a₀
  have a₃ := le_of_sq_le_sq (by simpa using a₂) (zero_le_one : (0:ℚ) ≤ 1)
  exact ⟨k,fun i => ⟨(l i).trans a₁,(f' i).trans a₃⟩⟩

end
end SigmaHarp

/-! For all sufficiently large primes every coordinate row is integral at that prime. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {A Q : ℕ → R u} {o : I → ℚ} {a q : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ}

theorem System.outside (s : System A Q f o a q) (b : Whole f) :
    ∀ᶠ p in atTop,p.Prime → ∀ i,Clear p (a i) (q i) := by
  have k : ∀ᶠ p : ℕ in atTop,p.Prime → Clear p (a 0) (q 0) := by
    have t : ∀ᶠ p in atTop,∀ j,(a 0 j).den < p ∧ (q 0 j).den < p :=
      eventually_all.mpr fun j => (eventually_gt_atTop _).and (eventually_gt_atTop _)
    exact t.mono fun n h r j => ⟨tame r (h j).1,tame r (h j).2⟩
  by_contra r
  have g : ∃ᶠ p in atTop,p.Prime ∧ ∃ j,Clear p (a j) (q j) ∧
      ¬ Clear p (a (j+1)) (q (j+1)) := by
    apply (show ∃ᶠ p in atTop,¬(p.Prime → ∀ i,Clear p (a i) (q i)) by
      exact fun f => r (f.mono fun _ t => not_not.mp t)).and_eventually k |>.mono
    rintro p ⟨v,t⟩
    push Not at v
    obtain ⟨m,i,e⟩ := v
    refine ⟨m,?_⟩
    by_contra! h
    apply e
    clear e
    induction i with
    | zero => exact t m
    | succ j ih => exact h j ih
  choose P h e j t d using frequently_atTop.mp g
  obtain ⟨i,y⟩ := s.successor b ⟨e,tendsto_atTop_mono h tendsto_id⟩ j t
  exact d i y

end
end SigmaHarp

/-! Simultaneous local integrality is integrality, and bounded local sizes admit a multiplier. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {A Q : ℕ → R u} {o : I → ℚ} {a q : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ}

lemma integer {x : ℚ} (e : ∀ p : ℕ,[Fact p.Prime] → ‖(x:ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ,(z:ℚ)=x := by
  refine ⟨x.num,(Rat.den_eq_one_iff x).mp ?_⟩
  by_contra t
  obtain ⟨p,r,k⟩ := Nat.exists_prime_and_dvd t
  let : Fact p.Prime := ⟨r⟩
  have a : (x:ℚ_[p])*x.den=x.num := by
    exact_mod_cast congrArg (fun y : ℚ => (y:ℚ_[p])) x.mul_den_eq_num
  have b : ‖(x.num:ℚ_[p])‖ < 1 := by
    rw [←a,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (e p)).trans_lt
      (Padic.norm_natCast_lt_one_iff.mpr k)
  have c := Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp b)
  have w := Nat.dvd_gcd c k
  rw [x.reduced.gcd_eq_one] at w
  exact r.ne_one (Nat.eq_one_of_dvd_one w)

lemma of_dvd {m n : ℕ} (r : m ∣ n) :
    ‖(n:ℚ_[p])‖ ≤ ‖(m:ℚ_[p])‖ := by
  obtain ⟨x,rfl⟩ := r
  rw [Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p:=p) (x:ℤ))

lemma cutoff (p : ℕ) [Fact p.Prime] (C : ℝ) :
    ∃ m : ℕ,0 < m ∧ ∀ n : ℕ,m ∣ n → ∀ x : ℚ,‖(x:ℚ_[p])‖ ≤ C →
      ‖(n:ℚ_[p])‖*‖(x:ℚ_[p])‖ ≤ 1 := by
  have t : ‖(p:ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr (dvd_refl _)
  have a : (0:ℝ) < max C 1 := lt_max_of_lt_right zero_lt_one
  obtain ⟨i,k⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr a) t
  refine ⟨p^i,pow_pos (Fact.out : p.Prime).pos _,fun n d x h => ?_⟩
  have r := of_dvd (p:=p) d
  rw [Nat.cast_pow,norm_pow] at r
  exact (mul_le_mul (r.trans k.le) (h.trans (le_max_left _ _)) (norm_nonneg _)
    (inv_pos.mpr a).le).trans_eq (inv_mul_cancel₀ a.ne')

end
end SigmaHarp

/-! Clear all denominators of a family using the product of finitely many local multipliers. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {A Q : ℕ → R u} {o : I → ℚ} {a q : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ}

def Clears (n : ℕ) (x : ℚ) := ∃ z : ℤ,(z:ℚ)=n*x

lemma Clears.dvd {n m : ℕ} {x : ℚ} (t : Clears n x) (e : n ∣ m) : Clears m x := by
  obtain ⟨z,h⟩ := t
  obtain ⟨d,rfl⟩ := e
  refine ⟨z*d,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,h,Nat.cast_mul]
  ring

lemma multiplier (X : J → ℚ) (b : ∀ p : ℕ,[Fact p.Prime] → ∃ C : ℝ,∀ i,‖(X i:ℚ_[p])‖ ≤ C)
    (a : ∀ᶠ p : ℕ in atTop,p.Prime → ∀ i,padicNorm p (X i) ≤ 1) :
    ∃ n : ℕ,0 < n ∧ ∀ i,Clears n (X i) := by
  have f (p : ℕ) : ∃ m : ℕ,0 < m ∧ ∀ n : ℕ,m ∣ n →
      ∀ [Fact p.Prime],∀ i,‖(n:ℚ_[p])‖*‖(X i:ℚ_[p])‖ ≤ 1 := by
    by_cases h : p.Prime
    · let : Fact p.Prime := ⟨h⟩
      obtain ⟨C,w⟩ := b p
      obtain ⟨m,t,q⟩ := cutoff p C
      exact ⟨m,t,fun n e _ i => q n e _ (w i)⟩
    exact ⟨1,one_pos,fun _ _ g _ => (h g.out).elim⟩
  choose m t q using f
  obtain ⟨T,y⟩ := eventually_atTop.mp a
  let n := ∏ p∈range T,m p
  refine ⟨n,Finset.prod_pos fun p _ => t p,fun i => integer ?_⟩
  intro p g
  rw [Rat.cast_mul,Rat.cast_natCast,norm_mul]
  by_cases k : p < T
  · exact q p n (dvd_prod_of_mem _ (mem_range.mpr k)) i
  have w : ‖(X i:ℚ_[p])‖ ≤ 1 := by
    rw [Padic.eq_padicNorm]
    exact_mod_cast y p (by omega) g.out i
  exact (mul_le_of_le_one_left (norm_nonneg _) (by
    simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p:=p) (n:ℤ))).trans w

end
end SigmaHarp

/-! A common denominator for all rational linear coefficient rows at all times. -/

namespace SigmaHarp
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime] {u : Ultrafilter ℕ}
variable {I J : Type}
variable [Fintype I] {f : I → R u} {x : R u} {g : I → ℚ}
variable {A Q : ℕ → R u} {o : I → ℚ} {a q : ℕ → I → ℚ}
variable {v : Ultrafilter ℕ} {P : ℕ → ℕ}

theorem System.denominator (s : System A Q f o a q) (b : Whole f) :
    ∃ D : ℕ,0 < D ∧ ∀ i j,Clears D (a i j) ∧ Clears D (q i j) := by
  have co (j : I) : ∃ m : ℕ,0 < m ∧ ∀ i,Clears m (a i j) ∧ Clears m (q i j) := by
    obtain ⟨u,g,x⟩ := multiplier (fun i => a i j)
      (fun p _ => by
        obtain ⟨C,w⟩ := s.bounded p j
        exact ⟨C,fun i => (w i).1⟩)
      ((s.outside b).mono fun p t h i => (t h i j).1)
    obtain ⟨v,k,y⟩ := multiplier (fun i => q i j)
      (fun p _ => by
        obtain ⟨C,w⟩ := s.bounded p j
        exact ⟨C,fun i => (w i).2⟩)
      ((s.outside b).mono fun p t h i => (t h i j).2)
    exact ⟨u*v,mul_pos g k,fun i => ⟨(x i).dvd (dvd_mul_right _ _),
      (y i).dvd (dvd_mul_left _ _)⟩⟩
  choose m h g using co
  refine ⟨∏ j,m j,prod_pos fun j _ => h j,fun i j => ?_⟩
  have r := dvd_prod_of_mem m (mem_univ j)
  exact ⟨(g j i).1.dvd r,(g j i).2.dvd r⟩

end
end SigmaHarp

/-! A single rational linear operator acting at a fixed stride gives a finite shift span. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {X Y : ℕ → R u} {T : Module.End ℚ (R u)} {f : I → R u} {g : ℕ → I → ℚ}

lemma jump (t : ∀ n,T (X n)=X (n+h)) (k n : ℕ) :
    (T^k) (X n)=X (n+h*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,t,Nat.mul_succ,add_assoc]

lemma scalar (x : R u) (c : ℚ) : x*Germ.const c=c • x := by
  induction x using Germ.inductionOn with | _ y =>
  rw [mul_comm]
  rfl

variable [Fintype I]

theorem finite (t : ∀ n,T (X n)=X (n+h)) (e : 0 < h)
    (y : ∀ j,comb f (g j)=X j) : FiniteDimensional (R u) (hull X) := by
  let w : Fin h × I → ℕ → R u := fun b n => Germ.const (g (n+b.1.val) b.2)
  let V := Submodule.span (R u) (Set.range w)
  let : FiniteDimensional (R u) V := Module.Finite.span_of_finite _ (Set.finite_range w)
  have k : hull X ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let r : Fin h := ⟨i%h,Nat.mod_lt i e⟩
    have z : (S (R u)^i) X = ∑ j,(T^(i/h)) (f j) • w (r,j) := by
      funext n
      rw [SigmaTone.jump_pow,Finset.sum_apply]
      conv_lhs =>
        rw [←Nat.mod_add_div i h,←add_assoc,←jump t,←y (n+i%h),comb,map_sum]
      exact sum_congr rfl fun j _ => by
        rw [map_smul]
        exact (scalar _ _).symm
    change (S (R u)^i) X ∈ V
    rw [z]
    exact V.sum_mem fun j _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  exact Module.Finite.of_injective (Submodule.inclusion k) (Submodule.inclusion_injective k)

end
end SigmaChord

/-! Reusing all coordinate rows on a second frame forces a common linear shift. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {X Y : ℕ → R u} {T : Module.End ℚ (R u)} {f : I → R u} {g : ℕ → I → ℚ}

variable [Fintype I]

theorem operator (v : LinearIndependent ℚ f) (b : I → R u) :
    ∃ T : Module.End ℚ (R u),∀ c : I → ℚ,T (comb f c)=comb b c := by
  choose L z using SigmaHarp.project v
  let T : Module.End ℚ (R u) := ∑ i,(L i).smulRight (b i)
  refine ⟨T,fun c => ?_⟩
  simp only [T,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have r (i : I) : L i (comb f c)=c i := by simp [comb,map_sum,map_smul,z,smul_eq_mul]
  exact congrArg (comb b) (funext r)

theorem stride (v : LinearIndependent ℚ f) (h₀ : 0 < h)
    (b : I → R u) (r : ∀ j,comb f (g j)=X j)
    (w : ∀ j,comb b (g j)=X (j+h)) : FiniteDimensional (R u) (hull X) := by
  obtain ⟨T,t⟩ := operator v b
  apply finite (T:=T) _ h₀ r
  intro n
  rw [←r n,t,w]

end
end SigmaChord

/-! A size cutoff and one residue recover both prime coordinates from a signed factorization. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}

lemma recover {a q : ℕ} {b r : ℤ} (pa : a.Prime) (pq : q.Prime) (h : q%3=2)
    (e : (b:ℚ)*(r:ℚ)^2=(a:ℚ)*q^2) (g : r%3=2) (v : |(b:ℚ)| < (a:ℚ)*q^2) :
    b=(a:ℤ) ∧ r=(q:ℤ) := by
  have ez : b*r^2=(a:ℤ)*q^2 := by exact_mod_cast e
  have t := congrArg Int.natAbs ez
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at t
  have r₀ : r.natAbs≠1 := by
    intro k
    have v' : |b| < (a:ℤ)*q^2 := by exact_mod_cast v
    rw [k,one_pow,mul_one] at t
    rw [←Int.natCast_natAbs,t] at v'
    simp at v'
  obtain ⟨x,px,hx⟩ := Nat.exists_prime_and_dvd r₀
  have w : x^2 ∣ a*q^2 := by rw [←t];exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) _
  have d : x ∣ q := by
    rcases px.dvd_mul.mp (dvd_trans (dvd_pow_self x (by decide : 2≠0)) w) with k|k
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq px pa).mp k
      rw [pow_two x] at w
      exact px.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left px.pos w)
    exact px.dvd_of_dvd_pow k
  obtain rfl := (Nat.prime_dvd_prime_iff_eq px pq).mp d
  obtain ⟨c,z⟩ := hx
  rw [z,mul_pow,mul_comm (x^2),←mul_assoc] at t
  have l := Nat.eq_of_mul_eq_mul_right (pow_pos px.pos 2) t
  have t₁ : c=1 := by
    have ds : c^2 ∣ a := l ▸ dvd_mul_left _ _
    rcases pa.eq_one_or_self_of_dvd c ((dvd_pow_self c (by decide : 2≠0)).trans ds) with k|k
    · exact k
    rw [k] at ds
    have := Nat.le_of_dvd pa.pos ds
    nlinarith [pa.two_le]
  rw [t₁,mul_one] at z
  have rx : r=x := by rcases Int.natAbs_eq_iff.mp z with u|u <;> omega
  rw [rx] at e
  have e' := mul_right_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr px.ne_zero)) e
  exact ⟨by exact_mod_cast e',rx⟩

end
end SigmaChord

/-! Matching residues modulo three times the common denominator preserves integrality and the residue mod three. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}

variable [Fintype I] {D n : ℕ} {w y : I → ℕ} {c : I → ℚ}

lemma transfer (r : ∀ i,w i%(3*D)=y i%(3*D))
    (s : ∀ i,Clears D (c i)) (e : dot c (fun i => (w i:ℚ))=(n:ℚ)) :
    ∃ z : ℤ,(z:ℚ)=dot c (fun i => (y i:ℚ)) ∧ z%3=(n:ℤ)%3 := by
  choose a h using s
  have v (i : I) : ∃ t : ℤ,(y i:ℚ)-(w i:ℚ)=3*D*t := by
    obtain ⟨t,k⟩ := Nat.modEq_iff_dvd.mp (show w i ≡ y i [MOD 3*D] from r i)
    exact ⟨t,by exact_mod_cast k⟩
  choose t k using v
  refine ⟨(n:ℤ)+3*∑ i,a i*t i,?_,by omega⟩
  push_cast
  rw [←e]
  unfold dot
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h]
  linear_combination -(c i) * k i

end
end SigmaChord

/-! Each fixed linear form on much smaller integers has modulus below the state. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}

variable [Fintype I]

lemma cutoff (c : I → ℚ) : ∃ C : ℕ,∀ X N : ℕ,C < N → 0 < X →
    ∀ w : I → ℕ,(∀ i,N*w i ≤ X) → |dot c (fun i => (w i:ℚ))| < (X:ℚ) := by
  obtain ⟨C,h⟩ := exists_nat_gt (∑ i,|c i|)
  refine ⟨C,fun X N t x w e => ?_⟩
  have t' : (C:ℚ)< N := by exact_mod_cast t
  have n : (0:ℚ)< N := by exact_mod_cast (show 0< N by omega)
  apply lt_of_mul_lt_mul_left _ n.le
  calc
    (N:ℚ)*|dot c (fun i => (w i:ℚ))| ≤ (N:ℚ)*∑ i,|c i*(w i:ℚ)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) n.le
    _ ≤ (∑ i,|c i|)*X := by
      rw [mul_sum,sum_mul]
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ ↑(w i) from Nat.cast_nonneg _),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast e i) (abs_nonneg _)
    _ < (N:ℚ)*X := mul_lt_mul_of_pos_right (h.trans t') (Nat.cast_pos.mpr x)

end
end SigmaChord

/-! Shifted observations and recurrence of the sampling ultrafilter. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column size)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {p : ℕ} [Fact p.Prime]

def Returns (u : Ultrafilter ℕ) (τ : ℕ → ℕ) :=
  ∀ P : ℕ → Prop,(∀ᶠ n in u,P n) → ∃ h : ℕ,0< h ∧ ∀ᶠ n in u,P (τ^[h] n)

def view (τ a : ℕ → ℕ) (n j : ℕ) := a (τ^[j] n)

lemma add_view (τ a : ℕ → ℕ) (n j h : ℕ) : view τ a (τ^[h] n) j=view τ a n (j+h) := by
  simp only [view,Function.iterate_add_apply]

structure Chain (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (d : ℕ) : Prop where
  tend : Tendsto N u atTop
  left : Track u N d (view τ a)
  right : Track u N d (view τ q)
  step : ∀ j,∀ᶠ n in u,Pair (view τ a n) (view τ q n) j
  rem : ∀ j,∀ᶠ n in u,view τ q n j%3=2

inductive Tag
  | one
  | left (j : ℕ)
  | right (j : ℕ)

def index : Tag → ℕ
  | .one => 0
  | .left j | .right j => j

def raw (τ a q : ℕ → ℕ) : Tag → ℕ → ℕ
  | .one => fun _ => 1
  | .left j => fun n => view τ a n j
  | .right j => fun n => view τ q n j

def data (u : Ultrafilter ℕ) (τ a q : ℕ → ℕ) (t : Tag) := ofNat u (raw τ a q t)

lemma single (u : Ultrafilter ℕ) (τ a q : ℕ → ℕ) : data u τ a q .one=1 := by
  unfold data ofNat
  apply Germ.coe_eq.mpr
  exact .of_forall fun i => Nat.cast_one (R:=ℚ)

end
end SigmaChord

/-! Every sampled coordinate is a unit at every fixed prime. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column size)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {p : ℕ} [Fact p.Prime]

lemma unit (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop)
    {X : ℕ → ℕ → ℕ} (e : Track u N d X) (i : ℕ) :
    size (put u p (seq u X i))=1 := by
  apply Germ.coe_eq.mpr
  filter_upwards [l.eventually (eventually_ge_atTop p),e i] with n t h
  change ‖((X n i:ℚ):ℚ_[p])‖ = (1:ℝ)
  rw [Rat.cast_natCast,Padic.norm_natCast_eq_one_iff]
  have g : p.Prime := Fact.out
  exact g.coprime_iff_not_dvd.mpr fun b =>
    (t.trans_lt h.2.1).ne ((Nat.prime_dvd_prime_iff_eq g h.1).mp b)

lemma Chain.integral (c : Chain u N τ a q d) (t : Tag) (p : ℕ) [Fact p.Prime] :
    size (put u p (data u τ a q t))=1 := by
  cases t with
  | one => rw [single,map_one,SigmaHarp.size_one]
  | left j => exact unit p c.tend c.left j
  | right j => exact unit p c.tend c.right j

end
end SigmaChord

/-! Choose a finite coordinate frame inside the observed sequences and the constant one. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {t : I → Tag} {o : I → ℚ} {A Q : ℕ → I → ℚ}

def span (u : Ultrafilter ℕ) (τ a q : ℕ → ℕ) :=
  Submodule.span ℚ (Set.range (data u τ a q))

def values (τ a q : ℕ → ℕ) (t : I → Tag) (n : ℕ) (i : I) := raw τ a q (t i) n
def points (τ a q : ℕ → ℕ) (t : I → Tag) (n : ℕ) (i : I) := (values τ a q t n i:ℚ)

abbrev Rows [Fintype I] (u : Ultrafilter ℕ) (τ a q : ℕ → ℕ) (t : I → Tag)
    (o : I → ℚ) (A Q : ℕ → I → ℚ) :=
  System (seq u (view τ a)) (seq u (view τ q)) (column u (points τ a q t)) o A Q

lemma Chain.frame (c : Chain u N τ a q d) [FiniteDimensional ℚ (span u τ a q)] :
    ∃ (I : Type) (_ : Fintype I) (t : I → Tag) (o : I → ℚ) (A Q : ℕ → I → ℚ),
      Rows u τ a q t o A Q := by
  let f := data u τ a q
  obtain ⟨J,y,_,w,h⟩ := exists_linearIndependent' ℚ f
  let V := span u τ a q
  let g : J → V := fun i => ⟨f (y i),Submodule.subset_span (Set.mem_range_self _)⟩
  have z : LinearIndependent ℚ g := LinearIndependent.of_comp V.subtype h
  let : Fintype J := @Fintype.ofFinite J z.finite
  have s (j : Tag) : ∃ b,comb (f ∘ y) b=f j := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    rw [w]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose b g' using s
  exact ⟨J,inferInstance,y,b .one,fun i => b (.left i),fun i => b (.right i),h,
    (g' .one).trans (single u τ a q),fun i => ⟨g' (.left i),g' (.right i)⟩,
    fun p _ i => ⟨unit p c.tend c.left i,unit p c.tend c.right i⟩,SigmaTone.link c.step⟩

end
end SigmaChord

/-! Each earlier prime factor is smaller than the current state by a factor tending to infinity. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {t : I → Tag} {o : I → ℚ} {A Q : ℕ → I → ℚ}

def X (τ a q : ℕ → ℕ) (n j : ℕ) := view τ a n j*view τ q n j^2

lemma Chain.monotone (c : Chain u N τ a q d) (h : i≤ j) :
    ∀ᶠ n in u,X τ a q n i ≤ X τ a q n j := by
  induction j,h using Nat.le_induction with
  | base => exact .of_forall fun n => le_rfl
  | succ j _ ih =>
    filter_upwards [ih,c.step j] with n g e
    apply g.trans
    unfold Pair at e
    unfold X
    nlinarith only [e,Nat.zero_le (view τ a n j*view τ q n j),Nat.zero_le (view τ q n j),
      Nat.zero_le (view τ a n j),Nat.zero_le (view τ q n j^2)]

lemma Chain.limit (c : Chain u N τ a q d) (t : Tag) (h : index t≤ j) (k : ℕ) :
    ∀ᶠ n in u,N n*raw τ a q t (τ^[k] n) ≤ X τ a q n (j+k) := by
  have w (i : ℕ) : ∀ᶠ n in u,N n*view τ a n i ≤ X τ a q n i ∧
      N n*view τ q n i ≤ X τ a q n i ∧ N n*1 ≤ X τ a q n i := by
    filter_upwards [c.left i,c.right i] with n r s
    have z : view τ q n i ≤ view τ q n i^2 := Nat.le_self_pow (by decide) _
    have v := Nat.mul_le_mul r.2.1.le z
    have b := (Nat.mul_le_mul_left (N n) (Nat.one_le_iff_ne_zero.mpr s.1.ne_zero)).trans v
    rw [mul_comm (N n) (view τ a n i)]
    exact ⟨Nat.mul_le_mul_left _ (s.2.1.le.trans z),v,b⟩
  filter_upwards [w (index t+k),c.monotone (Nat.add_le_add_right h k)] with n y b
  apply le_trans _ b
  cases t with
  | one => exact y.2.2
  | left i => simp only [raw,add_view];exact y.1
  | right i => simp only [raw,add_view];exact y.2.1

end
end SigmaChord

/-! All polynomial identities hold simultaneously while each fixed row evaluates at its own observation. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {t : I → Tag} {o : I → ℚ} {A Q : ℕ → I → ℚ}
variable [Fintype I] {D : ℕ}

def Correct (τ a q : ℕ → ℕ) (t : I → Tag) (A Q : ℕ → I → ℚ) (j n : ℕ) :=
  dot (A j) (points τ a q t n)=(view τ a n j:ℚ) ∧
  dot (Q j) (points τ a q t n)=(view τ q n j:ℚ)

lemma correct (s : Rows u τ a q t o A Q) (j : ℕ) : ∀ᶠ n in u,Correct τ a q t A Q j n := by
  obtain ⟨x,y⟩ := s.row j
  rw [SigmaHarp.read_comb] at x y
  exact (Germ.coe_eq.mp x).and (Germ.coe_eq.mp y)

lemma universal (u : Ultrafilter ℕ) (z : ℕ → I → ℚ) :
    ∀ᶠ n in u,Relates (column u z) (z n) := by
  obtain ⟨b,e,s⟩ := SigmaHarp.specialize (column u z)
  have r : ∀ᶠ n in u,∀ i,b n i=z n i :=
    eventually_all.mpr fun i => Germ.coe_eq.mp (congrFun e i)
  filter_upwards [s,r] with n w k
  rw [←funext k]
  exact w

lemma color {J : Type} [Finite J] (u : Ultrafilter ℕ) (f : ℕ → J) :
    ∃ v,∀ᶠ n in u,f n=v := by
  by_contra! h
  have t : ∀ᶠ n in u,∀ v, f n ≠ v :=
    eventually_all.mpr h
  obtain ⟨n,k⟩ := t.exists
  exact k (f n) rfl

end
end SigmaChord

/-! A single return matches all initial rows, all residues, and all transition identities. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {t : I → Tag} {o : I → ℚ} {A Q : ℕ → I → ℚ}
variable [Fintype I] {D : ℕ}

structure Repeat (u : Ultrafilter ℕ) (τ a q : ℕ → ℕ) (t : I → Tag) (A Q : ℕ → I → ℚ)
    (D m h : ℕ) : Prop where
  start : ∀ j≤ m,∀ᶠ n in u,Correct τ a q t A Q j (τ^[h] n)
  same : ∀ᶠ n in u,∀ i,values τ a q t n i%(3*D)=values τ a q t (τ^[h] n) i%(3*D)
  rel : ∀ᶠ n in u,Relates (column u (points τ a q t)) (points τ a q t (τ^[h] n))

theorem again (s : Rows u τ a q t o A Q) (r : Returns u τ) (d : 0 < D) (m : ℕ) :
    ∃ h,0< h ∧ Repeat u τ a q t A Q D m h := by
  let g : ℕ → I → Fin (3*D) := fun n i =>
    ⟨values τ a q t n i%(3*D),Nat.mod_lt _ (by omega)⟩
  obtain ⟨v,e⟩ := color u g
  have w := SigmaTone.through (P:=Correct τ a q t A Q) m (fun j _ => correct s j)
  obtain ⟨h,z,k⟩ := r _ (w.and (e.and (universal u (points τ a q t))))
  refine ⟨h,z,fun j l => k.mono (fun n b => b.1 j l),?_,k.mono (fun n b => b.2.2)⟩
  filter_upwards [e,k] with n b y i
  exact congrArg Fin.val (congrFun (b.trans y.2.1.symm) i)

end
end SigmaChord

/-! The next predicted product agrees with the actual state and the predicted cofactor is strictly smaller. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {t : I → Tag} {o : I → ℚ} {A Q : ℕ → I → ℚ}
variable [Fintype I] {D : ℕ}

lemma Chain.shift (c : Chain u N τ a q d) (h j : ℕ) :
    ∀ᶠ n in u,Pair (view τ a (τ^[h] n)) (view τ q (τ^[h] n)) j := by
  filter_upwards [c.step (j+h)] with n e
  simpa only [Pair,add_view,add_right_comm j 1 h] using e

lemma Repeat.product (b : Repeat u τ a q t A Q D m h) (c : Chain u N τ a q d)
    (s : Rows u τ a q t o A Q) (x : ∀ᶠ n in u,Correct τ a q t A Q j (τ^[h] n)) :
    ∀ᶠ n in u,dot (A (j+1)) (points τ a q t (τ^[h] n)) *
      dot (Q (j+1)) (points τ a q t (τ^[h] n))^2=(X τ a q (τ^[h] n) (j+1):ℚ) := by
  filter_upwards [b.rel,x,c.shift h j] with n r e k
  have y := s.row_step r j
  rw [e.1,e.2] at y
  apply add_right_cancel (b:=(1:ℚ))
  rw [y]
  unfold X
  unfold Pair at k
  exact_mod_cast k.symm

lemma Chain.small (c : Chain u N τ a q d) (e : ∀ i,index (t i)≤ j) (h : ℕ) (g : I → ℚ) :
    ∀ᶠ n in u,|dot g (points τ a q t (τ^[h] n))| < (X τ a q (τ^[h] n) j:ℚ) := by
  obtain ⟨C,w⟩ := cutoff g
  have r := eventually_all.mpr (fun i => c.limit (t i) (e i) h)
  filter_upwards [c.tend.eventually (eventually_gt_atTop C),r,c.left (j+h),
    c.right (j+h)] with n v b z y
  simp only [X,add_view]
  exact w _ _ v (mul_pos z.1.pos (pow_pos y.1.pos 2)) (values τ a q t (τ^[h] n)) b

end
end SigmaChord

/-! Signed factorization and agreement modulo three force the prediction at every subsequent time. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {t : I → Tag} {o : I → ℚ} {A Q : ℕ → I → ℚ}
variable [Fintype I] {D : ℕ}

lemma Repeat.propagate (b : Repeat u τ a q t A Q D m h) (c : Chain u N τ a q d)
    (s : Rows u τ a q t o A Q) (g : ∀ j i,Clears D (A j i) ∧ Clears D (Q j i))
    (e : ∀ i,index (t i)≤ m) (j : ℕ) : ∀ᶠ n in u,Correct τ a q t A Q j (τ^[h] n) := by
  induction j with
  | zero => exact b.start _ (Nat.zero_le _)
  | succ j ih =>
    by_cases y : j+1≤ m
    · exact b.start _ y
    have f : ∀ i,index (t i)≤ j+1 := fun i => (e i).trans (le_of_not_ge y)
    have z := c.small f h (A (j+1))
    filter_upwards [b.same,b.product c s ih,correct s (j+1),z,c.left (j+1+h),
      c.right (j+1+h),c.rem (j+1+h),c.rem (j+1)] with n r w k v x y p l
    obtain ⟨B,u,_⟩ := transfer r (fun i => (g _ i).1) k.1
    obtain ⟨R,z,t⟩ := transfer r (fun i => (g _ i).2) k.2
    have rt : R%3=2 := by omega
    unfold Correct
    unfold points at w v ⊢
    rw [←u,←z]
    simp only [X,add_view,Nat.cast_mul,Nat.cast_pow] at w v
    rw [←u,←z] at w
    rw [←u] at v
    obtain ⟨α,β⟩ := recover x.1 y.1 p w rt v
    simp only [add_view,α,β,Int.cast_natCast,and_self]

end
end SigmaChord

/-! Every recurrent sampling of prime chains has infinite rational dimension. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
variable {t : I → Tag} {o : I → ℚ} {A Q : ℕ → I → ℚ}

theorem Chain.infinite (c : Chain u N τ a q d) (r : Returns u τ) :
    ¬FiniteDimensional ℚ (span u τ a q) := by
  intro _
  obtain ⟨I,l,t,o,A,Q,s⟩ := c.frame
  have f : Whole (column u (points τ a q t)) :=
    fun p _ i => (c.integral (t i) p).le
  obtain ⟨D,p,g⟩ := s.denominator f
  let m := univ.sup fun i => index (t i)
  have e (i : I) : index (t i)≤ m := le_sup (f:=fun i => index (t i)) (mem_univ i)
  obtain ⟨h,z,b⟩ := again s r p m
  have v := b.propagate c s g e
  let y := column u (fun n => points τ a q t (τ^[h] n))
  have a₁ : ∀ j,comb y (A j)=seq u (view τ a) (j+h) := by
    intro j
    unfold y
    rw [SigmaHarp.read_comb]
    apply Germ.coe_eq.mpr
    filter_upwards [v j] with n w
    exact w.1.trans (congrArg Nat.cast (add_view τ a n j h))
  have q₁ : ∀ j,comb y (Q j)=seq u (view τ q) (j+h) := by
    intro j
    unfold y
    rw [SigmaHarp.read_comb]
    apply Germ.coe_eq.mpr
    filter_upwards [v j] with n w
    exact w.2.trans (congrArg Nat.cast (add_view τ q n j h))
  have ha := stride s.free z y (fun j => (s.row j).1) a₁
  have hq := stride s.free z y (fun j => (s.row j).2) q₁
  exact SigmaTone.impossible c.tend c.left c.right c.step

end
end SigmaChord

/-! Every proper forward invariant filter contains a minimal one in the filter order. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {F G : Filter ℕ} {τ : ℕ → ℕ}

def Stable (τ : ℕ → ℕ) (F : Filter ℕ) := F.NeBot ∧ map τ F ≤ F

theorem minimal (v : Stable τ F) :
    ∃ G ≤ F,Stable τ G ∧ ∀ H ≤ G,Stable τ H → G ≤ H := by
  have t (c : Set (Filter ℕ)) (e : c ⊆ {G | Stable τ G})
      (w : IsChain (fun x y => y ≤ x) c) :
      ∀ y ∈ c,∃ G ∈ {G | Stable τ G},∀ z ∈ c,G ≤ z := by
    intro _ _
    refine ⟨sInf c,⟨sInf_neBot_of_directed w.directedOn ?_,?_⟩,fun z h => sInf_le h⟩
    · intro k
      exact (e k).1.ne rfl
    refine le_sInf fun z k => (map_mono (sInf_le k)).trans (e k).2
  obtain ⟨G,g,h⟩ := @zorn_le_nonempty₀ (OrderDual (Filter ℕ)) _ {G | Stable τ G} t F v
  exact ⟨G,g,h.1,fun _ l e => h.2 e l⟩

lemma Stable.iterate (s : Stable τ G) (w : F ≤ G) (k : ℕ) :
    map (τ^[k]) F ≤ G := by
  induction k with
  | zero => simpa using w
  | succ k ih =>
    rw [Function.iterate_succ',←Filter.map_map]
    exact (map_mono ih).trans s.2

end
end SigmaChord

/-! Every proper forward invariant filter admits a recurrent ultrafilter refinement. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {F G : Filter ℕ} {τ : ℕ → ℕ}

theorem recurrent (v : Stable τ F) :
    ∃ u : Ultrafilter ℕ,(u : Filter ℕ) ≤ F ∧ Returns u τ := by
  obtain ⟨G,b,s,t⟩ := minimal v
  have gn := s.1
  let u := Ultrafilter.of G
  have g : (u : Filter ℕ) ≤ G := Ultrafilter.of_le G
  let H := ⨆ k : ℕ, Filter.map (τ^[k+1]) (u : Filter ℕ)
  have l (k : ℕ) : Filter.map (τ^[k+1]) (u : Filter ℕ) ≤ H :=
    le_iSup (fun k : ℕ => Filter.map (τ^[k+1]) (u : Filter ℕ)) k
  have a : H ≤ G := iSup_le fun k => s.iterate g (k+1)
  have w : Stable τ H := by
    refine ⟨NeBot.mono inferInstance (l 0),?_⟩
    unfold H
    rw [Filter.map_iSup]
    apply iSup_le
    intro k
    rw [Filter.map_map,←Function.iterate_succ']
    exact l (k+1)
  have y := g.trans (t H a w)
  refine ⟨u,g.trans b,fun P e => ?_⟩
  by_contra z
  have q : ∀ᶠ n in H,¬P n := by
    apply mem_iSup.mpr
    intro k
    apply Ultrafilter.eventually_not.mpr
    exact fun d => z ⟨k+1,Nat.succ_pos _,d⟩
  obtain ⟨n,p,h⟩ := (e.and (q.filter_mono y)).exists
  exact h p

end
end SigmaChord

/-! A recurrent choice of the starting positions of subintervals with unbounded remaining length. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}

def level (n : ℕ) := (Nat.unpair n).1
def pos (n : ℕ) := (Nat.unpair n).2
def advance (n : ℕ) := Nat.pair (level n) (pos n+1)
def remain (n : ℕ) := level n-pos n

lemma locate (n j : ℕ) :
    level (advance^[j] n)=level n ∧ pos (advance^[j] n)=pos n+j := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have e (x : ℕ) : level (advance x)=level x ∧ pos (advance x)=pos x+1 := by
      simp [level,pos,advance]
    rw [(e _).1,(e _).2,ih.1,ih.2,add_assoc]
    exact ⟨rfl,rfl⟩

lemma positions : ∃ u : Ultrafilter ℕ,Returns u advance ∧ ∀ j,∀ᶠ n in u,pos n+j < level n := by
  have h : Stable advance (comap remain atTop) := by
    constructor
    · refine comap_neBot fun Y y => ?_
      obtain ⟨i,z⟩ := Filter.nonempty_of_mem y
      exact ⟨Nat.pair i 0,by simpa [remain,level,pos] using z⟩
    apply tendsto_comap_iff.mpr
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [(tendsto_comap (f:=remain)).eventually (eventually_ge_atTop (k+1))] with n t
    simp only [Function.comp_apply,remain,level,pos,advance,Nat.unpair_pair] at t ⊢
    omega
  obtain ⟨u,l,r⟩ := recurrent h
  have y : Tendsto remain u atTop := tendsto_comap.mono_left l
  refine ⟨u,r,fun j => ?_⟩
  filter_upwards [y.eventually (eventually_gt_atTop j)] with n e
  unfold remain at e
  omega

end
end SigmaChord

/-! A criterion for an obstruction imposed on every subinterval, with no restriction on the alphabet of observations. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}

def shift (a : ℕ → ℕ) (j i : ℕ) := a (j+i)
def sample (f : ℕ → ℕ → ℕ) (n : ℕ) := f (level n) (pos n)

lemma read_sample (f : ℕ → ℕ → ℕ) (n : ℕ) :
    view advance (sample f) n=shift (f (level n)) (pos n) := by
  funext i
  rw [view,sample,(locate n i).1,(locate n i).2]
  rfl

structure Window (P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop)
    (d M L : ℕ) (a q : ℕ → ℕ) : Prop where
  left : PrimeBox d M L a
  right : PrimeBox d M L q
  step : ∀ i< L,Pair a q i
  rem : ∀ i≤ L,q i%3=2
  test : ∀ i j,i+j≤ L → P (shift a i) (shift q i) j

def Rigid (P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop) :=
  ∀ (u : Ultrafilter ℕ) (τ a q : ℕ → ℕ),(∀ j,∀ᶠ n in u,P (view τ a n) (view τ q n) j) →
    FiniteDimensional ℚ (span u τ a q)

lemma Window.cut (w : Window P d M L a q) (e : m≤ L) : Window P d M m a q :=
  ⟨fun i t => w.left i (t.trans e),fun i t => w.right i (t.trans e),
    fun i t => w.step i (t.trans_le e),fun i t => w.rem i (t.trans e),
    fun i j t => w.test i j (t.trans e)⟩

end
end SigmaChord

/-! A condition forcing finite rational dimension on all samplings imposes a uniform length bound. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}

lemma Rigid.threshold (r : Rigid P) (d : ℕ) :
    ∃ L,∀ M≥ L,∀ a q,¬Window P d M L a q := by
  by_contra! h
  choose M z x y w using h
  obtain ⟨u,s,e⟩ := positions
  have t : Tendsto (M ∘ level) u atTop :=
    tendsto_atTop.2 fun j => (e j).mono fun n v =>
      (le_trans (Nat.le_add_left j (pos n)) v.le).trans (z _)
  have c : Chain u (M ∘ level) advance (sample x) (sample y) d := by
    refine ⟨t,fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_⟩
    · filter_upwards [e j] with n k
      rw [read_sample]
      exact (w (level n)).left _ k.le
    · filter_upwards [e j] with n k
      rw [read_sample]
      exact (w (level n)).right _ k.le
    · filter_upwards [e j] with n k
      rw [read_sample,read_sample]
      exact (w (level n)).step _ k
    · filter_upwards [e j] with n k
      rw [read_sample]
      exact (w (level n)).rem _ k.le
  refine c.infinite s (r u advance (sample x) (sample y) fun j => ?_)
  filter_upwards [e j] with n k
  rw [read_sample,read_sample]
  exact (w (level n)).test _ _ k.le

theorem Rigid.bound (r : Rigid P) (d : ℕ) :
    ∃ B,∀ M L a q,Window P d M L a q → L≤ B := by
  obtain ⟨k,s⟩ := r.threshold d
  refine ⟨max k (k^d*(k^d)^2),fun M L a q w => ?_⟩
  rcases le_total M k with y|y
  · have m := Nat.pow_le_pow_left y d
    exact (SigmaTone.short_box w.left w.right w.step).trans
      ((Nat.mul_le_mul m (Nat.pow_le_pow_left m 2)).trans (le_max_right _ _))
  rcases le_total L k with z|z
  · exact z.trans (le_max_left _ _)
  exact (s M y a q (w.cut z)).elim

end
end SigmaChord

/-! A finite list of affine predictions for a new coordinate preserves a fixed span. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}
variable {r : ℕ} {Z : Finset (Option (Fin r × Bool) → ℚ)} {V : Submodule ℚ (R u)}

abbrev Slot (r : ℕ) := Option (Fin r × Bool)

def source (a q : ℕ → ℕ) (i : ℕ) : Slot r → ℕ
  | none => 1
  | some (j,true) => a (i+j.val)
  | some (j,false) => q (i+j.val)

def predict (Z : Finset (Slot r → ℚ)) (a q : ℕ → ℕ) (i x : ℕ) :=
  ∃ c ∈ Z, dot c (fun t => (source a q i t:ℚ))=(x:ℚ)

lemma select {β : Type} {s : Finset β} {P : ℕ → β → Prop}
    (h : ∀ᶠ n in u,∃ b ∈ s,P n b) : ∃ b ∈ s,∀ᶠ n in u,P n b := by
  by_contra! v
  obtain ⟨n,⟨b,z,w⟩,l⟩ := (h.and ((eventually_all_finset s (l:=(u:Filter ℕ))
    (p:=fun b n => ¬P n b)).mpr v)).exists
  exact l b z w

lemma predict_mem (b : (1:R u) ∈ V)
    (e : ∀ j : Fin r,seq u (view τ a) (i+j.val) ∈ V ∧ seq u (view τ q) (i+j.val) ∈ V)
    (h : ∀ᶠ n in u,predict Z (view τ a n) (view τ q n) i (N n)) :
    ofNat u N ∈ V := by
  let z (n : ℕ) (t : Slot r) := (source (view τ a n) (view τ q n) i t:ℚ)
  obtain ⟨c,_,v⟩ := select h
  have w : comb (column u z) c=ofNat u N := by
    rw [SigmaHarp.read_comb]
    exact Germ.coe_eq.mpr v
  rw [←w]
  apply V.sum_mem
  intro t _
  apply V.smul_mem
  rcases t with _|⟨j,_|_⟩
  · change data u τ a q .one ∈ V
    rwa [single]
  · exact (e j).2
  exact (e j).1

end
end SigmaChord

/-! A finite list of switching rules of fixed memory forces finite rational rank on every sampling. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}
variable {r : ℕ} {Z : Finset (Option (Fin r × Bool) → ℚ)} {V : Submodule ℚ (R u)}

def rules (Z : Finset (Slot r → ℚ)) (a q : ℕ → ℕ) (j : ℕ) :=
  ∀ i,i+r=j → predict Z a q i (a j) ∧ predict Z a q i (q j)

theorem rigid (Z : Finset (Slot r → ℚ)) : Rigid (rules Z) := by
  intro u τ a q h
  let f := data u τ a q
  let B := insert (1:R u) (Set.range (fun i : Fin r => f (.left i)) ∪
    Set.range (fun i : Fin r => f (.right i)))
  let V := Submodule.span ℚ B
  have hB : B.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  let : FiniteDimensional ℚ V := Module.Finite.span_of_finite _ hB
  have o : (1:R u)∈V := Submodule.subset_span (Set.mem_insert _ _)
  have w (j : ℕ) : seq u (view τ a) j∈V ∧ seq u (view τ q) j∈V := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases k : j< r
      · exact ⟨Submodule.subset_span (Or.inr (.inl ⟨⟨j,k⟩,rfl⟩)),
          Submodule.subset_span (Or.inr (.inr ⟨⟨j,k⟩,rfl⟩))⟩
      obtain ⟨i,z⟩ := Nat.exists_eq_add_of_le (le_of_not_gt k)
      have y : i+r=j := by omega
      have g (x : Fin r) := ih (i+x.val) (by omega)
      exact ⟨predict_mem o g ((h j).mono fun _ v => (v i y).1),
        predict_mem o g ((h j).mono fun _ v => (v i y).2)⟩
  have t : span u τ a q ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_|j|j,rfl⟩
    · rwa [single]
    · exact (w j).1
    exact (w j).2
  exact Module.Finite.of_injective (Submodule.inclusion t) (Submodule.inclusion_injective t)

end
end SigmaChord

/-! A uniform horizon even for arbitrarily switching affine recursions with a fixed finite list of rules. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}
variable {r : ℕ} {Z : Finset (Option (Fin r × Bool) → ℚ)} {V : Submodule ℚ (R u)}

lemma shift_predict {x : ℕ} (e : predict Z a q (i+j) x) :
    predict Z (shift a i) (shift q i) j x := by
  have t : source (r:=r) (shift a i) (shift q i) j=source a q (i+j) := by
    funext b
    rcases b with _|⟨k,_|_⟩ <;> simp [source,shift,add_assoc]
  unfold predict
  rw [t]
  exact e

theorem switching (d r : ℕ) (Z : Finset (Slot r → ℚ)) :
    ∃ B,∀ (M L : ℕ) (a q : ℕ → ℕ),
      (∀ i≤ L,(a i).Prime ∧ M< a i ∧ a i≤ M^d) →
      (∀ i≤ L,(q i).Prime ∧ M< q i ∧ q i≤ M^d) →
      (∀ i< L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      (∀ i≤ L,q i%3=2) →
      (∀ i,i+r≤ L → predict Z a q i (a (i+r)) ∧ predict Z a q i (q (i+r))) →
      L≤ B := by
  obtain ⟨B,p⟩ := (rigid Z).bound d
  refine ⟨B,fun M L a q x y z e v => p M L a q ⟨x,y,z,e,?_⟩⟩
  intro i j l k t
  subst j
  unfold shift
  rw [←add_assoc]
  have w := v (i+k) (by omega)
  exact ⟨shift_predict w.1,shift_predict w.2⟩

end
end SigmaChord

/-! Infinite dimension supplies arbitrarily many rationally independent coordinate observations. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}
variable {r : ℕ} {C : ℕ → Finset (Fin r → ℚ)}

def read (a q : ℕ → ℕ) : Tag → ℚ
  | .one => 1
  | .left i => a i
  | .right i => q i

lemma initial (a q τ : ℕ → ℕ) (t : Tag) (u : Ultrafilter ℕ) :
    ((fun n => read (view τ a n) (view τ q n) t) : R u)=data u τ a q t := by
  cases t with
  | one => rw [single];rfl
  | left | right => rfl

theorem choose_independent (h : ¬FiniteDimensional ℚ (span u τ a q)) (r : ℕ) :
    ∃ t : Fin r → Tag,LinearIndependent ℚ (data u τ a q ∘ t) := by
  obtain ⟨I,t,_,v,w⟩ := exists_linearIndependent' ℚ (data u τ a q)
  have i : Infinite I := by
    by_contra! e
    apply h
    unfold span
    rw [←v]
    exact Module.Finite.span_of_finite _ (Set.finite_range _)
  let k : Fin r → I := fun i => Infinite.natEmbedding I i.val
  exact ⟨t ∘ k,w.comp k ((Infinite.natEmbedding I).injective.comp Fin.val_injective)⟩

def Escape (C : ℕ → Finset (Fin r → ℚ)) (a q : ℕ → ℕ) (j : ℕ) :=
  ∃ t : Fin r → Tag,(∀ i,index (t i)≤ j) ∧ ∀ c ∈ C j,c≠0 → dot c (read a q ∘ t)≠0

end
end SigmaChord

/-! Failure to escape a finite menu at every prefix forces finite rational dimension. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}
variable {r : ℕ} {C : ℕ → Finset (Fin r → ℚ)}

theorem obstruct (C : ℕ → Finset (Fin r → ℚ)) : Rigid (fun a q j => ¬Escape C a q j) := by
  intro u τ a q h
  by_contra f
  obtain ⟨t,k⟩ := choose_independent f r
  let m := univ.sup fun i => index (t i)
  have e (i : Fin r) : index (t i)≤ m := le_sup (f:=fun i => index (t i)) (mem_univ i)
  let z := fun n => read (view τ a n) (view τ q n) ∘ t
  have v : ∀ᶠ n in u,∃ c ∈ C m,c≠0 ∧ dot c (z n)=0 := by
    filter_upwards [h m] with n w
    by_contra! l
    exact w ⟨t,e,l⟩
  obtain ⟨c,_,g⟩ := select v
  have y : column u z=data u τ a q ∘ t := funext fun i => initial a q τ (t i) u
  have b : comb (data u τ a q ∘ t) c=0 := by
    rw [←y,SigmaHarp.read_comb,←Germ.coe_zero]
    exact Germ.coe_eq.mpr (g.mono fun _ a => a.2)
  obtain ⟨n,d,_⟩ := g.exists
  exact d (funext (Fintype.linearIndependent_iff.mp k c b))

end
end SigmaChord

/-! Every long prime chain has a bounded early window escaping any prescribed finite lists of rational linear relations. -/

namespace SigmaChord
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaHarp (R comb put Clears dot System Whole Relates column)
open SigmaTone (Track Pair ofNat seq hull S)
variable {u : Ultrafilter ℕ} {I : Type} {N τ a q : ℕ → ℕ} {d m h i j : ℕ}
open SigmaTone (PrimeBox)
variable {P : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop} {M L : ℕ}
variable {r : ℕ} {C : ℕ → Finset (Fin r → ℚ)}

theorem escape (d r : ℕ) (C : ℕ → Finset (Fin r → ℚ)) :
    ∃ B,∀ (M L : ℕ) (a q : ℕ → ℕ),B≤ L →
      (∀ i≤ L,(a i).Prime ∧ M< a i ∧ a i≤ M^d) →
      (∀ i≤ L,(q i).Prime ∧ M< q i ∧ q i≤ M^d) →
      (∀ i< L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      (∀ i≤ L,q i%3=2) →
      ∃ i j,i+j≤ B ∧ Escape C (shift a i) (shift q i) j := by
  obtain ⟨B,h⟩ := (obstruct C).bound d
  refine ⟨B+1,fun M L a q l x y z s => ?_⟩
  by_contra! k
  have p := h M (B+1) a q ⟨fun i e => x i (e.trans l),fun i e => y i (e.trans l),
    fun i e => z i (e.trans_le l),fun i e => s i (e.trans l),k⟩
  omega

end
end SigmaChord

#print axioms SigmaHarp.System.denominator
#print axioms SigmaChord.Chain.infinite
#print axioms SigmaChord.switching
#print axioms SigmaChord.escape
