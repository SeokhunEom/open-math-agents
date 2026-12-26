import Mathlib

/-! A common small positive perturbation detects any finite collection
of different connected components of a nonnegative zero locus. -/

namespace SigmaScree
noncomputable section
open Set Filter
open scoped Classical Topology
variable {E J : Type} [TopologicalSpace E] [Fintype J]

lemma marker [T2Space E] [CompactSpace E] (x : J → E) (i : J)
    (d : ∀ j,i≠j → x j∉connectedComponent (x i)) :
    ∃ U : Set E,IsClopen U ∧ x i∈U ∧ ∀ j,i≠j → x j∉U := by
  have v (j : J) : ∃ V : Set E,IsClopen V ∧ x i∈V ∧ (i≠j → x j∉V) := by
    by_cases t : i=j
    · exact ⟨univ,isClopen_univ,mem_univ _,fun e => (e t).elim⟩
    have n := d j t
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at n
    obtain ⟨V,r⟩ := not_forall.mp n
    exact ⟨V.val,V.property.1,V.property.2,fun _ => r⟩
  choose V a b c using v
  exact ⟨⋂ j,V j,isClopen_iInter_of_finite a,mem_iInter.mpr b,
    fun j e z => c j e (mem_iInter.mp z j)⟩

section
variable [T2Space E] [NormalSpace E]

lemma split (Y : Set E) (k : IsCompact Y) (x : J → E) (v : ∀ i,x i∈Y) (i : J)
    (d : ∀ j,i≠j → x j∉connectedComponentIn Y (x i)) :
    ∃ U V : Set E,IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ Y⊆U∪V ∧ x i∈U ∧
      ∀ j,i≠j → x j∈V := by
  let z : J → Y := fun j => ⟨x j,v j⟩
  let : CompactSpace Y := isCompact_iff_compactSpace.mp k
  have a (j : J) (h : i≠j) : z j∉connectedComponent (z i) := by
    intro t
    apply d j h
    rw [connectedComponentIn_eq_image (v i)]
    exact ⟨z j,t,rfl⟩
  obtain ⟨W,b,c,w⟩ := marker z i a
  let f : Y → E := Subtype.val
  have e : Continuous f := continuous_subtype_val
  have g : Disjoint (f '' W) (f '' Wᶜ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,h,rfl⟩ ⟨v,n,g⟩
    exact n ((show v=u from Subtype.ext g).symm ▸ h)
  obtain ⟨U,V,p,q,y,s,t⟩ := normal_separation
    (b.1.isCompact.image e).isClosed (b.2.isClosed_compl.isCompact.image e).isClosed g
  refine ⟨U,V,p,q,t,?_,y ⟨z i,c,rfl⟩,fun j h => s ⟨z j,w j h,rfl⟩⟩
  intro u h
  by_cases a : (⟨u,h⟩ : Y)∈W
  · exact .inl (y ⟨⟨u,h⟩,a,rfl⟩)
  exact .inr (s ⟨⟨u,h⟩,a,rfl⟩)

lemma patches (Y : Set E) (k : IsCompact Y) (x : J → E) (v : ∀ i,x i∈Y)
    (d : ∀ i j,i≠j → x j∉connectedComponentIn Y (x i)) :
    ∃ D : J → Set E,(∀ i,IsOpen (D i) ∧ x i∈D i ∧ Y ∩ closure (D i)⊆ D i) ∧
      ∀ i j,i≠j → Disjoint (D i) (D j) := by
  choose U V p q r h a b using fun i => split Y k x v i (d i)
  let D : J → Set E := fun i => U i ∩ ⋂ j : {j : J // j≠i},V j.val
  have du (i : J) : D i⊆U i := inter_subset_left
  have dv (i j : J) (t : i≠j) : D i⊆V j :=
    fun _ w => mem_iInter.mp w.2 ⟨j,t.symm⟩
  refine ⟨D,fun i => ⟨(p i).inter (isOpen_iInter_of_finite fun j => q j.val),
    ⟨a i,mem_iInter.mpr fun j => b _ _ j.property⟩,?_⟩,?_⟩
  · rintro y ⟨g,z⟩
    refine ⟨(h i g).resolve_right ?_,mem_iInter.mpr fun j => (h j.val g).resolve_left ?_⟩
    · exact fun t => Set.disjoint_left.mp ((r i).closure_left (q i)) (closure_mono (du i) z) t
    exact fun t => Set.disjoint_left.mp ((r j.val).closure_right (p _)) t
      (closure_mono (dv i _ j.property.symm) z)
  exact fun i j t => (r i).mono (du i) (dv j i t.symm)

end

lemma gap {F : E → ℝ} {K : Set E} (k : IsCompact K) (fc : Continuous F)
    (v : ∀ y∈K,0<F y) : ∃ δ : ℝ,0<δ ∧ ∀ y∈K,δ≤F y := by
  by_cases h : K.Nonempty
  · obtain ⟨x,a,b⟩ := k.exists_isMinOn h fc.continuousOn
    exact ⟨F x,v _ a,fun _ e => b e⟩
  exact ⟨1,zero_lt_one,fun _ e => (h ⟨_,e⟩).elim⟩

lemma patch_min {F G : E → ℝ} (fc : Continuous F) (f : ∀ x,0≤F x)
    (gc : Continuous G) (g : ∀ x,0≤G x) {r : ℝ} (k : IsCompact {y|G y≤r})
    {x : E} (z : F x=0) (v : G x<r) {D : Set E} (d : IsOpen D) (a : x∈D)
    (b : ({y|G y≤r} ∩ {y|F y=0}) ∩ closure D ⊆ D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,∃ y∈D,IsLocalMin (fun t => F t+ε*G t) y := by
  let K := {y|G y≤r} ∩ closure D
  have c : IsCompact K := k.inter_right isClosed_closure
  have p (y : E) (h : y∈K ∩ Dᶜ) : 0<F y := by
    apply lt_of_le_of_ne (f y)
    exact fun e => h.2 (b ⟨⟨h.1.1,e.symm⟩,h.1.2⟩)
  obtain ⟨δ,w,q⟩ := gap (c.inter_right d.isClosed_compl) fc p
  have u : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε*G x<δ := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds
      (show 0*G x<δ by rwa [zero_mul])
  filter_upwards [u,eventually_mem_nhdsWithin] with ε h e
  have e₀ : 0<ε := e
  let T := {y|G y<r} ∩ D
  have o : IsOpen T := (isOpen_lt gc continuous_const).inter d
  have s : T ⊆ K := fun y t => ⟨(show G y<r from t.1).le,subset_closure t.2⟩
  have hx : x∈K := ⟨v.le,subset_closure a⟩
  have j (y : E) (m : y∈K \ T) : F x+ε*G x < F y+ε*G y := by
    rw [z,zero_add]
    by_cases t : y∈D
    · have d₀ : r≤G y := le_of_not_gt fun a => m.2 ⟨a,t⟩
      exact (mul_lt_mul_of_pos_left (v.trans_le d₀) e₀).trans_le
        (le_add_of_nonneg_left (f y))
    exact (h.trans_le (q _ ⟨m.1,t⟩)).trans_le
      (le_add_of_nonneg_right (mul_nonneg e₀.le (g y)))
  obtain ⟨y,t,m⟩ := c.exists_isLocalMin_mem_open s
    (fc.add (continuous_const.mul gc)).continuousOn hx j o
  exact ⟨y,t.2,m⟩

theorem separate {I : Type} [Fintype I] {F G : (I → ℝ) → ℝ}
    (fc : Continuous F) (f : ∀ x,0≤F x) (gc : Continuous G) (g : ∀ x,0≤G x)
    (pr : ∀ r : ℝ,IsCompact {x|G x≤r}) (x : J → I → ℝ) (z : ∀ j,F (x j)=0)
    (h : ∀ i j,i≠j → x j∉connectedComponentIn {t|F t=0} (x i)) :
    ∃ (ε : ℝ) (y : J → I → ℝ),0<ε ∧ Function.Injective y ∧
      ∀ j,IsLocalMin (fun t => F t+ε*G t) (y j) := by
  let r := (∑ j,G (x j))+1
  have v (i : J) : G (x i)<r := by
    have a : G (x i)≤∑ j,G (x j) := Finset.single_le_sum
      (f:=fun j => G (x j)) (fun _ _ => g _) (Finset.mem_univ i)
    exact a.trans_lt (lt_add_one _)
  let Y := {y|G y≤r} ∩ {y|F y=0}
  have k : IsCompact Y := (pr r).inter_right (isClosed_eq fc continuous_const)
  have u (i : J) : x i∈Y := ⟨(v i).le,z i⟩
  obtain ⟨D,p,q⟩ := patches Y k x u (fun i j t w =>
    h i j t (connectedComponentIn_mono _ inter_subset_right w))
  have e : ∀ᶠ ε : ℝ in 𝓝[>] 0,∀ i,∃ y∈D i,IsLocalMin (fun t => F t+ε*G t) y :=
    eventually_all.mpr fun i =>
      patch_min fc f gc g (pr r) (z i) (v i) (p i).1 (p i).2.1 (p i).2.2
  obtain ⟨ε,w,d⟩ := (e.and eventually_mem_nhdsWithin).exists
  choose y b a using w
  refine ⟨ε,y,d,?_,a⟩
  intro i j t
  exact by_contra fun c => Set.disjoint_left.mp (q i j c) (b i) (t.symm ▸ b j)

#print axioms marker
#print axioms split
#print axioms patches
#print axioms gap
#print axioms patch_min
#print axioms separate

end
end SigmaScree
