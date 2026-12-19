import SigmaChordPaper

/-! Moving parameters and prime support in finite switching laws for prime chains. -/

/-! A nonarchimedean size taking values in the same ordered field as the coordinates. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev U (u : Ultrafilter ℕ) (K : Type) := Germ (u : Filter ℕ) K

structure Price (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  v : K → K
  zero : v 0=0
  one : v 1=1
  pos : ∀ {x},x≠0 → 0< v x
  neg : ∀ x,v (-x)=v x
  mul : ∀ x y,v (x*y)=v x*v y
  div : ∀ x y,v (x/y)=v x/v y
  add : ∀ x y,v (x+y)≤ max (v x) (v y)

variable (p : Price K)

lemma Price.nn (x : K) : 0 ≤ p.v x := by
  by_cases e : x=0
  · rw [e,p.zero]
  exact (p.pos e).le

lemma Price.sub (x y : K) : p.v (x-y)≤ max (p.v x) (p.v y) := by
  rw [sub_eq_add_neg]
  exact (p.add _ _).trans (by rw [p.neg])

def size (p : Price K) (x : U u K) : U u K := Germ.map p.v x

abbrev std (x : K) : U u K := Germ.const x

lemma size_mk (f : ℕ → K) : size p (f : U u K) = ((fun i => p.v (f i)) : U u K) := rfl

end
end SigmaReed

/-! Multiplicative nonarchimedean sizes on the field of sampled observations. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (p : Price K) {x y z : U u K} {a b c : K} {r s : U u K}

@[simp] lemma size_zero : size p (0 : U u K) = 0 := by
  rw [←Germ.coe_zero,size_mk]
  simp only [Pi.zero_apply,p.zero]
  rfl

@[simp] lemma size_one : size p (1 : U u K) = 1 := by
  rw [←Germ.coe_one,size_mk]
  simp only [Pi.one_apply,p.one]
  rfl

lemma size_pos (h : x≠0) : 0 < size p x := by
  induction x using Germ.inductionOn with | _ a =>
  rw [size_mk,Germ.coe_pos]
  rw [ne_eq,←Germ.coe_zero,Germ.coe_eq] at h
  exact (Ultrafilter.eventually_not.mpr h).mono fun _ w => p.pos w

lemma size_nn (x : U u K) : 0 ≤ size p x := by
  by_cases e : x=0
  · simp [e]
  exact (size_pos p e).le

lemma size_mul (x y : U u K) : size p (x*y)=size p x*size p y := by
  induction x using Germ.inductionOn with | _ a =>
  induction y using Germ.inductionOn with | _ b =>
  simp only [←Germ.coe_mul,size_mk,Pi.mul_apply,p.mul]
  rfl

lemma size_smul (c : K) (x : U u K) : size p (c • x) = std (p.v c) * size p x := by
  induction x using Germ.inductionOn with | _ a =>
  simp only [←Germ.coe_smul,size_mk,Pi.smul_apply,smul_eq_mul,p.mul]
  rfl

lemma size_add (x y : U u K) : size p (x+y) ≤ max (size p x) (size p y) := by
  induction x using Germ.inductionOn with | _ a =>
  induction y using Germ.inductionOn with | _ b =>
  rcases le_total (size p (a : U u K)) (size p (b : U u K)) with h|h
  · rw [max_eq_right h,←Germ.coe_add,size_mk,size_mk]
    rw [size_mk,size_mk] at h
    exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun i t =>
      (p.add (a i) (b i)).trans (max_le t le_rfl))
  rw [max_eq_left h,←Germ.coe_add,size_mk,size_mk]
  rw [size_mk,size_mk] at h
  exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun i t =>
    (p.add (a i) (b i)).trans (max_le le_rfl t))

lemma size_neg (x : U u K) : size p (-x)=size p x := by
  induction x using Germ.inductionOn with | _ a =>
  simp only [←Germ.coe_neg,size_mk,Pi.neg_apply,p.neg]

lemma size_sub (x y : U u K) : size p (x-y)≤ max (size p x) (size p y) := by
  rw [sub_eq_add_neg]
  exact (size_add p _ _).trans (by rw [size_neg])

lemma size_le_zero : size p x ≤ 0 ↔ x=0 := by
  constructor
  · intro h
    by_contra e
    exact (size_pos p e).not_ge h
  rintro rfl
  rw [size_zero]

end
end SigmaReed

/-! Adjoining an exact equation without enlarging any weighted residual on a finite system. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable {L : ℕ → (I → K) →ₗ[K] K} {w : ℕ → K} {F : Finset ℕ}

def Adjust (p : Price K) (L : ℕ → (I → K) →ₗ[K] K) (w : ℕ → K)
    (F : Finset ℕ) (a b : I → K) :=
  ∀ n∈F,p.v (w n-L n b) ≤ p.v (w n-L n a)

def hit (L : ℕ → (I → K) →ₗ[K] K) (w : ℕ → K) (F : Finset ℕ)
    (a : I → K) := F.filter fun n => w n=L n a

lemma adjustment {a b : I → K} (p : Price K)
    (e : ∀ n∈hit L w F a,w n=L n b) (t : ∃ n∈F,L n a≠L n b) :
    ∃ c,Adjust p L w F a c ∧ hit L w F a ⊂ hit L w F c := by
  let s := F.filter fun n => L n a ≠ L n b
  obtain ⟨n,m,g⟩ := t
  have ns : s.Nonempty := ⟨n,mem_filter.mpr ⟨m,g⟩⟩
  obtain ⟨i,y,h⟩ := exists_min_image s (fun j => p.v ((w j-L j a)/L j (b-a))) ns
  have z : L i (b-a)≠0 := by
    rw [map_sub,sub_ne_zero]
    exact (mem_filter.mp y).2.symm
  let r := (w i-L i a)/L i (b-a)
  let c := a + r • (b-a)
  have eq (k : ℕ) : L k c=L k a+r*L k (b-a) := by simp [c,smul_eq_mul]
  have l (k : ℕ) (v : L k a=L k b) : L k c=L k a := by
    rw [eq,map_sub,v,sub_self,mul_zero,add_zero]
  refine ⟨c,fun j d => ?_,?_,?_⟩
  · by_cases k : L j a=L j b
    · rw [l _ k]
    have r₀ := h j (mem_filter.mpr ⟨d,k⟩)
    have f : 0< p.v (L j (b-a)) := p.pos (by rw [map_sub];exact sub_ne_zero.mpr (Ne.symm k))
    rw [eq,←sub_sub]
    apply (p.sub _ _).trans
    rw [p.mul,max_le_iff]
    refine ⟨le_rfl,(le_div_iff₀ f).mp ?_⟩
    rwa [←p.div]
  · intro j d
    have v := mem_filter.mp d
    exact mem_filter.mpr ⟨v.1,(l _ (v.2.symm.trans (e j d))) ▸ v.2⟩
  intro y'
  have f : w i=L i c := by
    rw [eq]
    unfold r
    rw [div_mul_cancel₀ _ z]
    ring
  have v := y' (mem_filter.mpr ⟨(mem_filter.mp y).1,f⟩)
  exact (mem_filter.mp y).2 ((mem_filter.mp v).2.symm.trans (e i v))

end
end SigmaReed

/-! There is a countable dictionary of simultaneous approximants on every finite sample. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable {L : ℕ → (I → K) →ₗ[K] K} {w : ℕ → K} {F : Finset ℕ}

theorem dictionary (p : Price K) (L : ℕ → (I → K) →ₗ[K] K) (w : ℕ → K) :
    ∃ d : Finset ℕ → I → K,∀ (F : Finset ℕ) (a : I → K),
      ∃ H,Adjust p L w F a (d H) := by
  have y (H : Finset ℕ) : ∃ b : I → K,(∃ c,∀ n∈H,w n=L n c) → ∀ n∈H,w n=L n b := by
    by_cases z : ∃ c,∀ n∈H,w n=L n c
    · obtain ⟨c,e⟩ := z
      exact ⟨c,fun _ => e⟩
    exact ⟨0,fun k => (z k).elim⟩
  choose d h using y
  refine ⟨d,fun F a => ?_⟩
  let B := F.powerset.filter fun H => ∃ b,Adjust p L w F a b ∧ hit L w F b=H
  have v (b : I → K) (e : Adjust p L w F a b) : hit L w F b ∈ B :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),b,e,rfl⟩
  obtain ⟨H,m,l⟩ := exists_max_image B card ⟨_,v a fun _ _ => le_rfl⟩
  obtain ⟨b,k,rfl⟩ := (mem_filter.mp m).2
  let T := hit L w F b
  have r := h T ⟨b,fun _ n => (mem_filter.mp n).2⟩
  refine ⟨T,fun j g => ?_⟩
  by_cases e : L j b=L j (d T)
  · rw [←e]
    exact k j g
  obtain ⟨c,t,z⟩ := adjustment p r ⟨j,g,e⟩
  exact ((card_lt_card z).not_ge (l _ (v c fun i f => (t i f).trans (k i f)))).elim

end
end SigmaReed

/-! Two countable compactness conditions and a finite test for detecting one sufficiently large coordinate. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable {L : ℕ → (I → K) →ₗ[K] K} {w : ℕ → K} {F : Finset ℕ}

structure Compact (p : Price K) : Prop where
  strict : ∀ c r : Finset ℕ → K,
    (∀ F : Finset (Finset ℕ),∃ x,∀ n∈F,p.v (x-c n)< r n) →
    ∃ x,∀ n,p.v (x-c n)< r n
  system : ∀ {I : Type} [Fintype I] (L : ℕ → (I → K) →ₗ[K] K) (w : ℕ → K)
    (i : I) (e : K),(∀ F : Finset ℕ,∃ t,t i=e ∧ ∀ n∈F,p.v (L n t) ≤ p.v (w n)) →
    ∃ t,t i=e ∧ ∀ n,p.v (L n t) ≤ p.v (w n)

lemma specialize {a b : I → K} {i : I} {e : K} (t : Adjust p L w F a b)
    (v : p.v (b i-a i) ≥ p.v e) (g : e≠0) :
    ∃ c : I → K,c i=e ∧ ∀ j∈F,p.v (L j c)≤ p.v (w j-L j a) := by
  have f := (p.pos g).trans_le v
  have k : b i-a i≠0 := fun h => by rw [h,p.zero] at f; exact lt_irrefl _ f
  refine ⟨(e/(b i-a i)) • (b-a),?_,fun j y => ?_⟩
  · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_mul_cancel₀ _ k]
  rw [map_smul,smul_eq_mul,map_sub,p.mul,p.div]
  apply (mul_le_of_le_one_left (p.nn _) ((div_le_one f).mpr v)).trans
  have h : L j b-L j a=(w j-L j a)-(w j-L j b) := by ring
  rw [h]
  exact (p.sub _ _).trans (max_le le_rfl (t j y))

end
end SigmaReed

/-! Nested coordinate constraints with a countable supply of arbitrarily close centers have a common solution. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable {B : Type} {c₀ : B → K} {r₀ : B → U u K} {y₀ : U u K}

def dist (p : Price K) (y : U u K) (a b : K) := size p ((a-b) • y)

lemma dist_le (h : 0< size p y) :
    dist p y a b≤ dist p y c b ↔ p.v (a-b)≤ p.v (c-b) := by
  unfold dist
  rw [size_smul,size_smul,mul_le_mul_iff_left₀ h]
  exact ⟨fun k => le_of_not_gt fun t => (Germ.const_lt t).not_ge k,Germ.const_le⟩

lemma dist_across (h : 0< size p y) {a b c d : K} :
    dist p y a b< dist p y c d ↔ p.v (a-b)< p.v (c-d) := by
  unfold dist
  rw [size_smul,size_smul,mul_lt_mul_iff_left₀ h]
  exact ⟨fun k => lt_of_not_ge fun t => k.not_ge (Germ.const_le t),Germ.const_lt⟩

lemma dist_symm (p : Price K) (y : U u K) (a b : K) :
    dist p y a b=dist p y b a := by
  unfold dist
  rw [size_smul,size_smul,←neg_sub b a,p.neg]

lemma tri (p : Price K) (y : U u K) (a b c : K) :
    dist p y a c≤ max (dist p y a b) (dist p y b c) := by
  unfold dist
  rw [←sub_add_sub_cancel a b c,add_smul]
  exact size_add _ _ _

end
end SigmaReed

/-! Countable compactness suffices to meet the entire family of coordinate balls. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable {B : Type} {c₀ : B → K} {r₀ : B → U u K} {y₀ : U u K}

theorem center (g : Compact p) (h : 0< size p y₀)
    (r : ∀ a b,dist p y₀ (c₀ a) (c₀ b) ≤ max (r₀ a) (r₀ b))
    (d : Finset ℕ → K) (v : ∀ (a : B) (x : K),r₀ a < dist p y₀ x (c₀ a) →
      ∃ n,dist p y₀ (d n) (c₀ a) < dist p y₀ x (c₀ a)) :
    ∃ z,∀ a : B,dist p y₀ z (c₀ a)≤ r₀ a := by
  by_contra! w
  choose f t using fun n => w (d n)
  have b (F : Finset (Finset ℕ)) : ∃ x,∀ n∈F,p.v (x-c₀ (f n)) < p.v (d n-c₀ (f n)) := by
    rcases F.eq_empty_or_nonempty with l|l
    · exact ⟨0,by simp [l]⟩
    obtain ⟨i,_,j⟩ := exists_min_image F (fun n => r₀ (f n)) l
    refine ⟨c₀ (f i),fun n k => (dist_across h).mp ?_⟩
    exact (r _ _).trans_lt ((max_le (j n k) le_rfl).trans_lt (t n))
  obtain ⟨x,k⟩ := g.strict _ _ b
  obtain ⟨a,l⟩ := w x
  obtain ⟨n,z⟩ := v a x l
  have o := t n
  have o' := (dist_across h).mpr (k n)
  have s : dist p y₀ (d n) (c₀ (f n)) ≤ max (dist p y₀ (d n) (c₀ a)) (r₀ a) := by
    have s := (tri p y₀ (d n) (c₀ a) (c₀ (f n))).trans (max_le_max le_rfl (r a (f n)))
    rw [←max_assoc] at s
    exact (le_max_iff.mp s).resolve_right o.not_ge
  have e := s.trans_lt (max_lt z l)
  have m := (tri p y₀ x (c₀ (f n)) (c₀ a)).trans
    (max_le_max le_rfl (r (f n) a))
  exact m.not_gt (max_lt (o'.trans e) (max_lt (o.trans e) l))

end
end SigmaReed

/-! A coordinate representation of orthogonal families over the ordered coefficient field. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {f : I → U u K} {i : I} {t : I → K}

def mix (f : I → U u K) (t : I → K) := ∑ i,t i • f i

structure Orth (p : Price K) (f : I → U u K) : Prop where
  nz : ∀ i,f i≠0
  bound : ∀ (t : I → K) (i : I),size p (t i • f i)≤ size p (mix f t)

lemma Orth.independent (h : Orth p f) : LinearIndependent K f := by
  refine Fintype.linearIndependent_iff.mpr fun t k i => ?_
  have b := h.bound t i
  rw [mix,k,size_zero,size_le_zero] at b
  exact (smul_eq_zero.mp b).resolve_right (h.nz _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma mix_sub (a b : I → K) : mix f (a-b)=mix f a-mix f b := by
  simp only [mix,Pi.sub_apply,sub_smul,sum_sub_distrib]

def point (x : U u K) : ℕ → K := Quotient.out x

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma point_mk (x : U u K) : (point x : U u K)=x := Quotient.out_eq x

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma matrix (f : I → U u K) :
    ∃ L : ℕ → (I → K) →ₗ[K] K,∀ t : I → K,((fun n => L n t) : U u K)=mix f t := by
  let L (n : ℕ) : (I → K) →ₗ[K] K := {
    toFun := fun t => ∑ i,t i*point (f i) n
    map_add' := by intros; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; simp [mul_sum,mul_assoc] }
  refine ⟨L,fun t => ?_⟩
  have w : (fun n => L n t)=∑ i,t i • point (f i) := by
    funext n
    simp [L,Finset.sum_apply,smul_eq_mul]
  rw [w,Germ.coe_sum]
  simp only [Germ.coe_smul,point_mk,mix]

end
end SigmaReed

/-! A countable set detects every coordinate where a weighted residual can be improved. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {f : I → U u K} {i : I} {t : I → K}

lemma Orth.near (o : Orth p f) (g : Compact p) (x : U u K) (i : I) :
    ∃ d : Finset ℕ → K,∀ (a : I → K) (c : K),size p (x-mix f a)< dist p (f i) c (a i) →
      ∃ n,dist p (f i) (d n) (a i)< dist p (f i) c (a i) := by
  obtain ⟨L,l⟩ := matrix f
  obtain ⟨d,r⟩ := dictionary p L (point x)
  refine ⟨fun n => d n i,fun a c h => ?_⟩
  have y : c-a i ≠ 0 := by
    intro v
    rw [dist,v,zero_smul,size_zero] at h
    exact h.not_ge (size_nn _ _)
  by_contra! w
  let z (n : ℕ) := point x n-L n a
  have m (F : Finset ℕ) : ∃ t,t i=c-a i ∧ ∀ n∈F,p.v (L n t)≤ p.v (z n) := by
    obtain ⟨H,b⟩ := r F a
    exact specialize b ((dist_le (size_pos p (o.nz i))).mp (w H)) y
  obtain ⟨t,e,k⟩ := g.system L z i (c-a i) m
  have b : size p (mix f t) ≤ size p (x-mix f a) := by
    rw [←l,←l,←point_mk x,←Germ.coe_sub,size_mk,size_mk]
    exact Germ.coe_le.mpr (.of_forall k)
  have v := (o.bound t i).trans b
  rw [e] at v
  exact h.not_ge v

end
end SigmaReed

/-! A finite orthogonal span has a best approximation to every germ. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {f : I → U u K} {i : I} {t : I → K}

lemma size_bound {t : Finset J} {a : J → U u K} (e : 0≤ r)
    (w : ∀ i∈t,size p (a i) ≤ r) : size p (∑ i∈t,a i)≤ r := by
  induction t using Finset.induction_on with
  | empty => simpa using e
  | @insert i t l h =>
    rw [sum_insert l]
    exact (size_add _ _ _).trans (max_le (w i (mem_insert_self _ _))
      (h fun j b => w j (mem_insert_of_mem b)))

lemma Orth.closest (o : Orth p f) (g : Compact p) (x : U u K) :
    ∃ b,∀ a : I → K,size p (x-mix f b)≤ size p (x-mix f a) := by
  have c (i : I) : ∃ v,∀ a : I → K,dist p (f i) v (a i) ≤ size p (x-mix f a) := by
    have k (a b : I → K) : dist p (f i) (a i) (b i) ≤
        max (size p (x-mix f a)) (size p (x-mix f b)) := by
      have v := o.bound (a-b) i
      rw [mix_sub,show mix f a-mix f b=(x-mix f b)-(x-mix f a) by ring] at v
      rw [max_comm]
      exact v.trans (size_sub _ _ _)
    obtain ⟨d,t⟩ := o.near g x i
    exact center g (size_pos p (o.nz i)) k d t
  choose b v using c
  refine ⟨b,fun a => ?_⟩
  have z : x-mix f b=(x-mix f a)-mix f (b-a) := by rw [mix_sub];ring
  rw [z]
  exact (size_sub _ _ _).trans (max_le le_rfl
    (size_bound (size_nn _ _) fun i _ => v i a))

end
end SigmaReed

/-! Extend an orthogonal family by the error of a best approximation. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {f : I → U u K} {i : I} {t : I → K}

lemma component {b : I → K} (v : ∀ t,size p (x-mix f b)≤ size p (x-mix f t))
    (a : K) (t : I → K) :
    size p (a • (x-mix f b)) ≤ size p (a • (x-mix f b) + mix f t) := by
  by_cases h : a=0
  · rw [h,zero_smul,size_zero]
    exact size_nn _ _
  have z : mix f (a⁻¹ • t)=a⁻¹ • mix f t := by
    simp only [mix,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  have e : a • (x-mix f b) + mix f t = a • (x-mix f (b-a⁻¹ • t)) := by
    rw [mix_sub,z,←sub_add,smul_add,smul_inv_smul₀ h]
  rw [e,size_smul,size_smul]
  exact mul_le_mul_of_nonneg_left (v _) (Germ.const_le (p.nn _))

lemma Orth.extend {n : ℕ} {f : Fin n → U u K} {b : Fin n → K} (o : Orth p f)
    (v : ∀ t,size p (x-mix f b)≤ size p (x-mix f t)) (h : x-mix f b≠0) :
    Orth p (Fin.cons (x-mix f b) f) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ k => exact o.nz k
  intro t i
  let r := fun j : Fin n => t j.succ
  have w : mix (Fin.cons (x-mix f b) f) t=t 0 • (x-mix f b)+mix f r := by
    unfold mix
    rw [Fin.sum_univ_succ]
    rfl
  rw [w]
  have a := component v (t 0) r
  cases i using Fin.cases with
  | zero => exact a
  | succ k =>
    apply (o.bound r k).trans
    have t := size_sub p (t 0 • (x-mix f b)+mix f r) (t 0 • (x-mix f b))
    rw [add_sub_cancel_left,max_eq_left a] at t
    exact t

end
end SigmaReed

/-! Orthogonalize any finite-dimensional subspace of the germ field. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}

theorem basis (g : Compact p) (V : Submodule K (U u K)) [FiniteDimensional K V] :
    ∃ (n : ℕ) (f : Fin n → U u K),Orth p f ∧ (∀ i,f i∈V) ∧ ∀ x∈V,∃ b,mix f b=x := by
  by_contra! t
  have h (n : ℕ) : ∃ f : Fin n → U u K,Orth p f ∧ ∀ i,f i∈V := by
    induction n with
    | zero =>
      exact ⟨fun _ => 0,⟨fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨f,o,e⟩ := ih
      obtain ⟨x,m,y⟩ := t n f o e
      obtain ⟨b,w⟩ := o.closest g x
      refine ⟨_,o.extend w (sub_ne_zero.mpr (Ne.symm (y b))),?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact V.sub_mem m (V.sum_mem fun i _ => V.smul_mem _ (e i))
      | succ i => exact e i
  obtain ⟨f,o,e⟩ := h (Module.finrank K V+1)
  let w : Fin (Module.finrank K V+1) → V := fun i => ⟨f i,e i⟩
  have y : LinearIndependent K w := LinearIndependent.of_comp V.subtype o.independent
  have l := y.fintype_card_le_finrank
  rw [Fintype.card_fin] at l
  omega

end
end SigmaReed

/-! Read the coordinates on an orthogonal basis by linear functionals. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}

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

structure Chart (u : Ultrafilter ℕ) (p : Price K) (I : Type) [Fintype I] where
  elem : I → U u K
  loc : U u K →ₗ[K] (I → K)
  ortho : Orth p elem

variable [Fintype I] (D : Chart u p I)

def Chart.part (x : U u K) (i : I) := D.loc x i • D.elem i
def Chart.has (x : U u K) := ∑ i,D.part x i=x

theorem chart (g : Compact p) (V : Submodule K (U u K)) [FiniteDimensional K V] :
    ∃ (I : Type) (_ : Fintype I) (D : Chart u p I),
      (∀ i,D.elem i∈V) ∧ (∀ x∈V,D.has x) := by
  obtain ⟨n,f,o,k,l⟩ := basis g V
  choose L e using project o.independent
  let D : Chart u p (Fin n) := ⟨f,LinearMap.pi L,o⟩
  refine ⟨Fin n,inferInstance,D,k,fun x h => ?_⟩
  obtain ⟨b,rfl⟩ := l x h
  have z : D.loc (mix f b)=b := by
    funext i
    change L i (mix f b)=b i
    simp [mix,map_sum,map_smul,smul_eq_mul,e]
  unfold Chart.has Chart.part
  rw [z]
  rfl

lemma Chart.has.add {D : Chart u p I} (h : D.has x) (k : D.has y) : D.has (x+y) := by
  simp only [has,part,map_add,Pi.add_apply,add_smul,sum_add_distrib]
  exact congrArg₂ (· + ·) h k

lemma Chart.has.smul {D : Chart u p I} (h : D.has x) (c : K) : D.has (c • x) := by
  unfold has part
  rw [map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,mul_smul,←Finset.smul_sum]
  exact congrArg (c • ·) h

end
end SigmaReed

/-! Weighted coordinate norms obtained by specializing the orthogonal basis at one index. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

variable (D : Chart u p I) (n : ℕ)

def Chart.cost (x : U u K) (i : I) := p.v (D.loc x i) * p.v (point (D.elem i) n)
def Chart.mass (x : U u K) := (insert (0:K) (univ.image (D.cost n x))).max' (by simp)

lemma Chart.cost_nn (x : U u K) (i : I) : 0 ≤ D.cost n x i :=
  mul_nonneg (p.nn _) (p.nn _)

lemma Chart.mass_nn (x : U u K) : 0 ≤ D.mass n x :=
  le_max' _ _ (mem_insert_self _ _)

lemma Chart.cost_le (x : U u K) (i : I) : D.cost n x i ≤ D.mass n x :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))

lemma Chart.mass_le {d : K} (h : 0 ≤ d) (e : ∀ i,D.cost n x i ≤ d) : D.mass n x ≤ d := by
  apply max'_le
  intro y b
  rcases mem_insert.mp b with rfl|f
  · exact h
  obtain ⟨i,_,rfl⟩ := mem_image.mp f
  exact e i

lemma Chart.some_cost (t : 0 < D.mass n x) : ∃ i,D.cost n x i=D.mass n x := by
  have m : D.mass n x ∈ insert (0:K) (univ.image (D.cost n x)) := max'_mem _ _
  obtain ⟨i,_,g⟩ := mem_image.mp ((mem_insert.mp m).resolve_left t.ne')
  exact ⟨i,g⟩

lemma Chart.mass_add (x y : U u K) : D.mass n (x+y) ≤ max (D.mass n x) (D.mass n y) := by
  apply D.mass_le n ((D.mass_nn _ _).trans (le_max_left _ _))
  intro i
  apply le_trans _ (max_le_max (D.cost_le n x i) (D.cost_le n y i))
  rw [cost,cost,cost,map_add,Pi.add_apply,←max_mul_of_nonneg _ _ (p.nn _)]
  exact mul_le_mul_of_nonneg_right (p.add _ _) (p.nn _)

end
end SigmaReed

/-! The coordinate norm recovers the original valuation in the germ field. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

lemma Chart.mass_zero (D : Chart u p I) (n : ℕ) : D.mass n 0=0 := by
  apply le_antisymm _ (D.mass_nn _ _)
  exact D.mass_le n le_rfl fun i => by simp [cost,p.zero]

lemma Chart.mass_smul (D : Chart u p I) (n : ℕ) (c : K) (x : U u K) :
    D.mass n (c • x) = p.v c*D.mass n x := by
  have g (i : I) : D.cost n (c • x) i=p.v c*D.cost n x i := by
    simp only [cost,map_smul,Pi.smul_apply,smul_eq_mul,p.mul,mul_assoc]
  have e : D.mass n (c • x) ≤ p.v c*D.mass n x := by
    apply D.mass_le n (mul_nonneg (p.nn _) (D.mass_nn _ _))
    exact fun i => (g i).trans_le (mul_le_mul_of_nonneg_left (D.cost_le _ _ _) (p.nn _))
  refine e.antisymm ?_
  rcases (D.mass_nn n x).eq_or_lt with r|r
  · rw [←r,mul_zero]
    exact D.mass_nn _ _
  obtain ⟨i,w⟩ := D.some_cost n r
  rw [←w,←g]
  exact D.cost_le _ _ _

lemma Chart.cost_size (D : Chart u p I) (x : U u K) (i : I) :
    ((fun n => D.cost n x i) : U u K)=size p (D.part x i) := by
  rw [part,size_smul,←point_mk (D.elem i)]
  rfl

lemma Chart.mass_size (h : D.has x) : ((fun n => D.mass n x) : U u K)=size p x := by
  apply le_antisymm
  · have g : ∀ᶠ n in u,∀ i,D.cost n x i ≤ p.v (point x n) := by
      refine eventually_all.mpr fun i => Germ.coe_le.mp ?_
      rw [cost_size,←size_mk,point_mk]
      exact (D.ortho.bound (D.loc x) i).trans_eq (congrArg (size p) (show mix D.elem (D.loc x)=x from h))
    rw [←point_mk x,size_mk,point_mk]
    exact Germ.coe_le.mpr (g.mono fun n e => D.mass_le n (p.nn _) e)
  have k := size_bound (p:=p)
    (Germ.coe_le.mpr (.of_forall fun n => D.mass_nn n x) :
      (0:U u K) ≤ ((fun n => D.mass n x) : U u K))
    (t:=univ) (a:=D.part x) (fun i _ => (D.cost_size x i).symm.trans_le
      (Germ.coe_le.mpr (.of_forall fun n => D.cost_le n x i)))
  rwa [show ∑ i,D.part x i=x from h] at k

end
end SigmaReed

/-! Specializing a fixed vector never overprices it relative to another vector of the very same size. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

def Chart.Tight (D : Chart u p I) (n : ℕ) (x : U u K) :=
  ∀ y,D.has y → size p x=size p y → D.mass n x ≤ D.mass n y

lemma Chart.Tight.smul (h : D.Tight n x) (a : K) : D.Tight n (a • x) := by
  intro y v z
  by_cases t : a=0
  · rw [D.mass_smul,t,p.zero,zero_mul]
    exact D.mass_nn _ _
  have k : size p x = size p (a⁻¹ • y) := by
    rw [size_smul,←z,←size_smul,inv_smul_smul₀ t]
  have r := mul_le_mul_of_nonneg_left (h _ (v.smul a⁻¹) k) (p.nn a)
  rwa [←D.mass_smul,←D.mass_smul,smul_inv_smul₀ t] at r

lemma Chart.lead (h : D.has x) (e : x≠0) : ∃ i,size p (D.part x i)=size p x := by
  have z : ∃ j,D.part x j ≠ 0 := by
    by_contra! g
    exact e (h.symm.trans (sum_eq_zero fun i _ => g i))
  obtain ⟨j,k⟩ := z
  obtain ⟨i,_,v⟩ := exists_max_image univ (fun i => size p (D.part x i)) ⟨j,mem_univ _⟩
  have y := D.ortho.bound (D.loc x) i
  unfold mix at y
  have w := size_bound (p:=p) (a:=D.part x) (size_nn p _) v
  rw [show ∑ i,D.part x i=x from h] at w
  exact ⟨i,(y.trans_eq (congrArg (size p) h)).antisymm w⟩

lemma weight (e : x ≠ 0) (h : size p (a • x)=size p (b • x)) : p.v a=p.v b := by
  rw [size_smul,size_smul] at h
  have w := mul_right_cancel₀ (size_pos p e).ne' h
  exact le_antisymm (le_of_not_gt fun l => (Germ.const_lt l).ne w.symm)
    (le_of_not_gt fun l => (Germ.const_lt l).ne w)

end
end SigmaReed

/-! Equal values on basis components persist simultaneously under specialization. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

theorem Chart.tight (h : D.has x) : ∀ᶠ n in u,D.Tight n x := by
  by_cases z : x=0
  · subst x
    exact .of_forall fun n y _ _ => (D.mass_zero n).trans_le (D.mass_nn _ _)
  have g : ∀ᶠ n in u,∀ i y,size p (D.part y i)=size p x → D.cost n y i=D.mass n x := by
    refine eventually_all.mpr fun i => ?_
    by_cases k : ∃ y,size p (D.part y i)=size p x
    · obtain ⟨y,v⟩ := k
      have r : ∀ᶠ n in u,D.cost n y i=D.mass n x :=
        Germ.coe_eq.mp ((D.cost_size y i).trans (v.trans (Chart.mass_size h).symm))
      filter_upwards [r] with n w a l
      rw [←w,cost,cost,weight (D.ortho.nz i) (l.trans v.symm)]
    exact .of_forall fun n y e => (k ⟨y,e⟩).elim
  filter_upwards [g] with n r y t w
  have l : y ≠ 0 := by
    intro e
    rw [e,size_zero] at w
    exact (size_pos p z).ne' w
  obtain ⟨i,b⟩ := Chart.lead t l
  exact (r i y (b.trans w.symm)).symm.trans_le (D.cost_le _ _ _)

end
end SigmaReed

/-! Strict bounds on all summands imply the same bound for a finite sum. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

lemma Chart.has.sum {t : Finset J} {m : J → U u K} (g : ∀ i∈t,D.has (m i)) :
    D.has (∑ i∈t,m i) := by
  induction t using Finset.induction_on with
  | empty => simp [Chart.has,Chart.part]
  | @insert j t e ih =>
    rw [sum_insert e]
    exact (g j (mem_insert_self ..)).add (ih fun _ h => g _ (mem_insert_of_mem h))

lemma Chart.mass_part {m : J → U u K} {c : K} {t : Finset J}
    (k : 0 < c) (g : ∀ i∈t,D.mass n (m i) < c) :
    D.mass n (∑ i∈t,m i) < c := by
  induction t using Finset.induction_on with
  | empty => simpa [Chart.mass_zero] using k
  | @insert j t e ih =>
    rw [sum_insert e]
    exact (D.mass_add _ _ _).trans_lt (max_lt (g j (mem_insert_self ..))
      (ih fun _ h => g _ (mem_insert_of_mem h)))

end
end SigmaReed

/-! Simultaneous control on a finite set of basis products. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}

lemma read_size (p : Price K) (x : U u K) :
    ((fun i => p.v (point x i)) : U u K)=size p x := by
  rw [←size_mk,point_mk]

structure Fit (D : Chart u p I) (E : Chart u p J) (n : ℕ) : Prop where
  test : ∀ i j,E.has (D.elem i * D.elem j)
  tight : ∀ i j,E.Tight n (D.elem i * D.elem j)
  scalar : ∀ i j,E.mass n (D.elem i * D.elem j) = p.v (point (D.elem i) n) * p.v (point (D.elem j) n)

lemma fit (h : ∀ i j,E.has (D.elem i * D.elem j)) : ∀ᶠ n in u,Fit D E n := by
  have a : ∀ᶠ n in u,∀ i j,E.Tight n (D.elem i * D.elem j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Chart.tight (h i j)
  have b : ∀ᶠ n in u,∀ i j,E.mass n (D.elem i * D.elem j) =
      p.v (point (D.elem i) n) * p.v (point (D.elem j) n) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => Germ.coe_eq.mp ?_
    rw [Chart.mass_size (h i j),size_mul,←read_size,←read_size]
    rfl
  exact (a.and b).mono fun _ t => ⟨h,t.1,t.2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma multiply (a b : K) (v w : U u K) :
    (a • v)*(b • w)=(a*b) • (v*w) := by
  induction v using Germ.inductionOn with | _ f =>
  induction w using Germ.inductionOn with | _ g =>
  rw [←Germ.coe_smul,←Germ.coe_smul,←Germ.coe_mul,←Germ.coe_mul,←Germ.coe_smul]
  exact Germ.coe_eq.mpr (.of_forall fun i => mul_mul_mul_comm a (f i) b (g i))

variable (D)
def Chart.item (x y : U u K) (a : I × I) := D.part x a.1 * D.part y a.2

lemma Chart.product_sum (h : D.has x) (k : D.has y) :
    ∑ a,D.item x y a = x*y := by
  rw [Fintype.sum_prod_type]
  simp only [item,←Finset.mul_sum,show ∑ i,D.part y i=y from k,←Finset.sum_mul,
    show ∑ i,D.part x i=x from h]

lemma Chart.item_eq (x y : U u K) (a : I × I) :
    D.item x y a = (D.loc x a.1 * D.loc y a.2) • (D.elem a.1 * D.elem a.2) := by
  rw [item,part,part,multiply]
variable {D}

lemma Fit.cost (s : Fit D E n) (x y : U u K) (a : I × I) :
    E.mass n (D.item x y a) = D.cost n x a.1 * D.cost n y a.2 := by
  rw [Chart.item_eq,Chart.mass_smul,s.scalar,p.mul,Chart.cost,Chart.cost]
  ring

end
end SigmaReed

/-! Orthogonality prevents cancellation among tied terms in the same factor. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

def Chart.head (D : Chart u p I) (n : ℕ) (x : U u K) :=
  univ.filter (fun i => D.cost n x i=D.mass n x)

lemma Chart.first (h : 0< D.mass n x) :
    ∃ i∈D.head n x,size p (∑ j∈D.head n x,D.part x j)=size p (D.part x i) := by
  obtain ⟨i,v⟩ := D.some_cost n h
  have e : (D.head n x).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  obtain ⟨j,k,t⟩ := exists_max_image (D.head n x) (fun a => size p (D.part x a)) e
  refine ⟨j,k,le_antisymm (size_bound (size_nn p _) t) ?_⟩
  let c : I → K := fun i => if i∈D.head n x then D.loc x i else 0
  have w : mix D.elem c=∑ l∈D.head n x,D.part x l := by
    have e : univ.filter (fun i => i∈D.head n x)=D.head n x := by ext; simp
    simp only [mix,c,ite_smul,zero_smul,←sum_filter,e,part]
  have z := D.ortho.bound c j
  rwa [w,show c j=D.loc x j by simp [c,k]] at z

lemma factor {x y a b : K} (v : x≤ a) (w : y≤ b) (t : 0≤ y) (r : 0< a) (s : 0< b)
    (e : x*y=a*b) : x=a ∧ y=b := by
  by_cases k : x=a
  · exact ⟨k,mul_left_cancel₀ r.ne' (by rwa [k] at e)⟩
  have f := mul_le_mul_of_nonneg_right v t
  rcases w.eq_or_lt with l|l
  · rw [l] at e
    exact (k (mul_right_cancel₀ s.ne' e)).elim
  exact ((f.trans_lt (mul_lt_mul_of_pos_left l r)).ne e).elim

end
end SigmaReed

/-! The tied top product carries full weight, strictly more than all remaining terms. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}

theorem Fit.major (s : Fit D E n) (a : 0< D.mass n x) (b : 0< D.mass n y) :
    D.mass n x * D.mass n y ≤ E.mass n
      (∑ j∈D.head n x ×ˢ D.head n y,D.item x y j) := by
  obtain ⟨i,c,f⟩ := Chart.first a
  obtain ⟨j,d,g⟩ := Chart.first b
  have e : size p (D.item x y (i,j))=
      size p (∑ j∈D.head n x ×ˢ D.head n y,D.item x y j) := by
    rw [sum_product]
    simp only [Chart.item,←Finset.mul_sum,←Finset.sum_mul,size_mul,f,g]
  have r : E.Tight n (D.item x y (i,j)) := by
    rw [Chart.item_eq]
    exact (s.tight _ _).smul _
  have v : E.mass n (D.item x y (i,j))=D.mass n x*D.mass n y := by
    rw [s.cost]
    exact congrArg₂ (· * ·) (mem_filter.mp c).2 (mem_filter.mp d).2
  rw [←v]
  apply r _ (Chart.has.sum ?_) e
  intro l _
  rw [Chart.item_eq]
  exact (s.test _ _).smul _

theorem Fit.minor (s : Fit D E n) (a : 0< D.mass n x) (b : 0< D.mass n y) :
    E.mass n (∑ j∈univ \ (D.head n x ×ˢ D.head n y),D.item x y j) <
      D.mass n x * D.mass n y := by
  apply Chart.mass_part (mul_pos a b)
  intro j h
  rw [s.cost]
  have w := D.cost_le n x j.1
  have v := D.cost_le n y j.2
  have t := D.cost_nn n y j.2
  apply lt_of_le_of_ne (mul_le_mul w v t a.le)
  intro k
  have l := factor w v t a b k
  exact (mem_sdiff.mp h).2 (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,l.1⟩,
    mem_filter.mpr ⟨mem_univ _,l.2⟩⟩)

end
end SigmaReed

/-! The specialized norms agree on the two spaces and are multiplicative for all pairs. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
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
  have e := s.major a b
  have f := s.minor a b
  let S := D.head n x ×ˢ D.head n y
  have r : ∑ j∈S,D.item x y j=x*y + (-1:K) • ∑ j∈univ \ S,D.item x y j := by
    rw [neg_smul,one_smul,←sub_eq_add_neg,eq_sub_iff_add_eq,add_comm,
      sum_sdiff (subset_univ S),D.product_sum h g]
  rw [r] at e
  have t := e.trans (E.mass_add _ _ _)
  rw [E.mass_smul,p.neg,p.one,one_mul] at t
  exact (le_max_iff.mp t).resolve_right f.not_ge

lemma Fit.equal (s : Fit D E n) (o : D.has 1) (r : D.mass n 1=1) (h : D.has x) :
    E.mass n x=D.mass n x := by
  simpa only [r,mul_one] using s.mul h o

lemma Fit.self (s : Fit D E n) (o : D.has 1) (r : D.mass n 1=1)
    (h : D.has x) (g : D.has y) (z : D.has (x*y)) :
    D.mass n (x*y)=D.mass n x * D.mass n y :=
  (s.equal o r z).symm.trans (s.mul h g)

end
end SigmaReed

/-! Choose coordinate charts on the quadratic and quartic spans. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}

lemma product_space (G : Chart u p I) :
    ∃ W : Submodule K (U u K),FiniteDimensional K W ∧
      ∀ x y,G.has x → G.has y → x*y∈W := by
  let g : I × I → U u K := fun q => G.elem q.1 * G.elem q.2
  let W := Submodule.span K (Set.range g)
  refine ⟨W,Module.Finite.span_of_finite _ (Set.finite_range g),?_⟩
  intro x y h z
  rw [←G.product_sum h z]
  exact W.sum_mem fun q _ => by
    rw [Chart.item_eq]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self q))

lemma enlarge (g₀ : Compact p) (V : Submodule K (U u K)) [FiniteDimensional K V] (o : 1∈V) :
    ∃ (I : Type) (_ : Fintype I) (D : Chart u p I),
      (∀ x∈V,D.has x) ∧ ∀ x∈V,D.has (x^2) := by
  obtain ⟨L,l,G,_,v⟩ := chart g₀ V
  obtain ⟨W,m,w⟩ := product_space G
  obtain ⟨T,t,D,_,z⟩ := chart g₀ W
  refine ⟨T,t,D,fun x h => z x ?_,fun x h => z (x^2) ?_⟩
  · simpa only [mul_one] using w _ _ (v x h) (v _ o)
  rw [sq]
  exact w _ _ (v x h) (v x h)

lemma extend (g₀ : Compact p) (D : Chart u p I) :
    ∃ (J : Type) (_ : Fintype J) (E : Chart u p J),∀ᶠ n in u,Fit D E n := by
  let g : I × I → U u K := fun q => D.elem q.1 * D.elem q.2
  let W := Submodule.span K (Set.range g)
  let : FiniteDimensional K W := Module.Finite.span_of_finite _ (Set.finite_range g)
  obtain ⟨T,t,E,_,w⟩ := chart g₀ W
  exact ⟨T,t,E,fit fun i j => w _ (Submodule.subset_span (Set.mem_range_self (i,j)))⟩

end
end SigmaReed

/-! Integral inputs force an integral output product in the specialized norm. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable [Fintype J] {E : Chart u p J} {k l : I}

lemma Fit.step {a q b r : U u K} (s : Fit D E n)
    (o : D.has 1) (w : D.mass n 1=1)
    (ha : D.has a) (hq : D.has q) (h₂ : D.has (q^2)) (hb : D.has b) (hr : D.has r)
    (h₃ : D.has (r^2))
    (h : b*r^2+1=(a+1)*(q^2+q+1))
    (i : D.mass n a=1) (j : D.mass n q=1) :
    D.mass n b*(D.mass n r)^2 ≤ 1 := by
  have k (x : U u K) (g : D.has x) (m : D.has (x^2)) :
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
  rw [show -(1:U u K)=(-1:K) • (1:U u K) by simp,E.mass_smul,
    p.neg,p.one,one_mul,s.equal o w o,w]

lemma force {x y : K} (g : 1 ≤ x) (h : 1 ≤ y) (v : x*y^2 ≤ 1) :
    x=1 ∧ y=1 := by
  have z := one_le_pow₀ h (n:=2)
  have a := (le_mul_of_one_le_right (zero_le_one.trans g) z).trans v
  have b := (le_mul_of_one_le_left (zero_le_one.trans z) g).trans v
  exact ⟨a.antisymm g,(le_of_sq_le_sq (by simpa using b) zero_le_one).antisymm h⟩

end
end SigmaReed

/-! One large set simultaneously controls all rows in a prime chain. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable [Fintype I] {D : Chart u p I} {n : ℕ} {i j : I}
variable {A Q : ℕ → U u K}

lemma Chart.one (h : D.has x) (s : size p x=1) : ∀ᶠ n in u,D.mass n x=1 :=
  Germ.coe_eq.mp ((Chart.mass_size h).trans s)

def Law (p : Price K) (A Q : ℕ → U u K) :=
  (∀ i,size p (A i)=1 ∧ size p (Q i)=1) ∧
  ∀ i,A (i+1)*Q (i+1)^2+1=(A i+1)*(Q i^2+Q i+1)

theorem uniform (g₀ : Compact p) (v : Law p A Q) (o : D.has 1)
    (s : ∀ i,D.has (A i) ∧ D.has (Q i) ∧ D.has (Q i^2)) :
    ∀ᶠ n in u,∀ i,D.mass n (A i)=1 ∧ D.mass n (Q i)=1 := by
  obtain ⟨J,j,E,h⟩ := extend g₀ D
  have g := h.and ((Chart.one o (size_one p)).and
    ((Chart.tight o).and ((Chart.one (s 0).1 (v.1 0).1).and
      (Chart.one (s 0).2.1 (v.1 0).2))))
  filter_upwards [g] with n r i
  obtain ⟨f,w,t,a,b⟩ := r
  induction i with
  | zero => exact ⟨a,b⟩
  | succ i ih =>
    have y := f.step o w (s i).1 (s i).2.1 (s i).2.2 (s _).1 (s _).2.1
      (s _).2.2 (v.2 i) ih.1 ih.2
    exact force (w.symm.trans_le (t _ (s _).1 ((size_one p).trans (v.1 _).1.symm)))
      (w.symm.trans_le (t _ (s _).2.1 ((size_one p).trans (v.1 _).2.symm))) y

end
end SigmaReed

/-! Read all specialized coordinates with one evaluation map. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}

def quotient (u : Ultrafilter ℕ) : (ℕ → K) →ₗ[K] U u K where
  toFun x := (x : U u K)
  map_add' a b := Germ.coe_add a b
  map_smul' c a := Germ.coe_smul c a

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lift (u : Ultrafilter ℕ) :
    ∃ L : ℕ → U u K →ₗ[K] K,∀ x : U u K,((fun n => L n x) : U u K)=x := by
  have q : Function.Surjective (quotient (K:=K) u) := by
    intro x
    induction x using Germ.inductionOn with | _ a =>
    exact ⟨a,rfl⟩
  obtain ⟨g,h⟩ := (quotient (K:=K) u).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr q)
  exact ⟨fun n => (LinearMap.proj n).comp g,fun x => LinearMap.congr_fun h x⟩

lemma apply_sum (p : Price K) {t : Finset I} {f : I → K} {v : K} (e : 0≤ v)
    (g : ∀ i∈t,p.v (f i)≤ v) : p.v (∑ i∈t,f i)≤ v := by
  induction t using Finset.induction_on with
  | empty => simpa [p.zero] using e
  | @insert i t a h =>
    rw [sum_insert a]
    exact (p.add _ _).trans (max_le (g i (mem_insert_self ..))
      (h fun _ k => g _ (mem_insert_of_mem k)))

lemma Chart.evaluate [Fintype I] (D : Chart u p I) (L : ℕ → U u K →ₗ[K] K)
    (h : ∀ x : U u K,((fun n => L n x) : U u K)=x) :
    ∀ᶠ n in u,∀ y,D.has y → p.v (L n y) ≤ D.mass n y := by
  have b : ∀ᶠ n in u,∀ i,L n (D.elem i)=point (D.elem i) n :=
    eventually_all.mpr fun i => Germ.coe_eq.mp ((h _).trans (point_mk _).symm)
  filter_upwards [b] with n z y t
  conv_lhs => rw [←show ∑ i,D.part y i=y from t,map_sum]
  apply apply_sum _ (D.mass_nn _ _)
  intro i _
  rw [part,map_smul,smul_eq_mul,p.mul,z]
  exact D.cost_le _ _ _

end
end SigmaReed

/-! A single large set of specializations is integral in every coordinate at every time. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma simultaneous (V : Submodule K (ℕ → K)) [FiniteDimensional K V]
    (L : ℕ → U u K →ₗ[K] K) (h : ∀ x : U u K,((fun n => L n x) : U u K)=x) :
    ∀ᶠ n in u,∀ x∈V,L n (x:U u K)=x n := by
  let b := Module.finBasis K V
  have w : ∀ᶠ n in u,∀ i,L n (b i : ℕ → K)=(b i).val n :=
    eventually_all.mpr fun i => Germ.coe_eq.mp (h (b i : ℕ → K))
  filter_upwards [w] with n r x t
  let y : V := ⟨x,t⟩
  have e : x=∑ i,b.equivFun y i • (b i:ℕ → K) := by
    simpa only [map_sum,map_smul] using! congrArg V.subtype (b.sum_equivFun y).symm
  rw [e,Germ.coe_sum,map_sum]
  simp only [Germ.coe_smul,map_smul,r,Finset.sum_apply,Pi.smul_apply]

theorem integral (g : Compact p) (V : Submodule K (ℕ → K)) [FiniteDimensional K V]
    (A Q : ℕ → ℕ → K) (w : (1:ℕ → K)∈V) (t : ∀ i,A i∈V ∧ Q i∈V)
    (h : Law p (fun i => (A i:U u K)) (fun i => (Q i:U u K))) :
    ∀ᶠ n in u,∀ i,p.v (A i n)≤1 ∧ p.v (Q i n)≤1 := by
  let W := V.map (quotient u)
  have m (x : ℕ → K) (e : x∈V) : (x:U u K)∈W := ⟨x,e,rfl⟩
  have o : 1∈W := m _ w
  obtain ⟨I,c,D,y,z⟩ := enlarge g W o
  have v := uniform g h (y _ o) fun i =>
    ⟨y _ (m _ (t i).1),y _ (m _ (t i).2),z _ (m _ (t i).2)⟩
  obtain ⟨L,l⟩ := lift (K:=K) u
  filter_upwards [v,D.evaluate L l,simultaneous V L l] with n d r f i
  rw [←f _ (t i).1,←f _ (t i).2]
  exact ⟨(r _ (y _ (m _ (t i).1))).trans_eq (d i).1,
    (r _ (y _ (m _ (t i).2))).trans_eq (d i).2⟩

end
end SigmaReed

/-! Countable systems of internal conditions can be solved by diagonal selection. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u v : Ultrafilter ℕ} {I J : Type} {P N : ℕ → ℕ}

lemma diagonalAt {H : Type} {T : ℕ → Type} {bound : ℕ → ℕ} [Countable H] [∀ n,Nonempty (T n)] (l : Tendsto bound u atTop)
    (P : ∀ n, T n → H → Prop)
    (h : ∀ s : Finset H, ∀ᶠ n in u, ∃ x : T n,∀ i ∈ s, P n x i) :
    ∃ f : ∀ n,T n,∀ i,∀ᶠ n in u,P n (f n) i := by
  let := Encodable.ofCountable H
  let W (k : ℕ) := (range k).preimage (@Encodable.encode H _) Encodable.encode_injective.injOn
  let R (n k : ℕ) := ∃ x : T n, ∀ i ∈ W k,P n x i
  let d (n : ℕ) := Nat.findGreatest (R n) (bound n)
  have e (n) : R n (d n) := by
    apply Nat.findGreatest_spec (Nat.zero_le (bound n))
    exact ⟨Classical.arbitrary _,by simp [W]⟩
  choose f hf using e
  refine ⟨f,fun i => ?_⟩
  let k := Encodable.encode i + 1
  filter_upwards [h (W k),l.eventually (eventually_ge_atTop k)] with n b t
  have g : k ≤ d n := Nat.le_findGreatest (show k ≤ bound n from t) (show R n k from b)
  exact hf n i (mem_preimage.mpr (mem_range.mpr g))
theorem saturated {A B H : Type} [Nonempty A] [Countable H] (l : Tendsto N u atTop)
    (F : (ℕ → A) → B) (s : Function.Surjective F) (P : ℕ → A → H → Prop) (Q : B → H → Prop)
    (e : ∀ f h,Q (F f) h ↔ ∀ᶠ n in u,P n (f n) h)
    (k : ∀ t : Finset H,∃ b,∀ i∈t,Q b i) : ∃ b,∀ i,Q b i := by
  have z (t : Finset H) : ∀ᶠ n in u,∃ b,∀ i∈t,P n b i := by
    obtain ⟨b,d⟩ := k t
    obtain ⟨f,rfl⟩ := s b
    have w := (eventually_all_finset t (l:=(u:Filter ℕ)) (p:=fun i n => P n (f n) i)).mpr
      (fun i v => (e f i).mp (d i v))
    exact w.mono fun n q => ⟨f n,q⟩
  obtain ⟨f,d⟩ := diagonalAt (T:=fun _ => A) l P z
  exact ⟨F f,fun i => (e f i).mpr (d i)⟩

end
end SigmaReed

/-! A valuation at a moving prime in a rational ultrapower. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u v : Ultrafilter ℕ} {I J : Type} {P N : ℕ → ℕ}

abbrev R (u : Ultrafilter ℕ) := U u ℚ

def gauge (P : ℕ → ℕ) (x : R u) : R u := Germ.map₂ padicNorm (P : U u ℕ) x

lemma gauge_coe (P : ℕ → ℕ) (a : ℕ → ℚ) :
    gauge P (a : R u)=((fun i => padicNorm (P i) (a i)) : R u) := rfl

def place (u : Ultrafilter ℕ) (h : ∀ᶠ i in u,(P i).Prime) : Price (R u) where
  v := gauge P
  zero := by
    rw [←Germ.coe_zero,gauge_coe]
    simp only [Pi.zero_apply,padicNorm.zero]
    rfl
  one := by
    rw [←Germ.coe_one,gauge_coe]
    simp only [Pi.one_apply,padicNorm.one]
    rfl
  pos := by
    intro x t
    induction x using Germ.inductionOn with | _ a =>
    rw [gauge_coe,Germ.coe_pos]
    rw [ne_eq,←Germ.coe_zero,Germ.coe_eq] at t
    filter_upwards [h,Ultrafilter.eventually_not.mpr t] with i b e
    have : Fact (P i).Prime := ⟨b⟩
    exact lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero e))
  neg := by
    intro x
    induction x using Germ.inductionOn with | _ a =>
    simp only [←Germ.coe_neg,gauge_coe,Pi.neg_apply,padicNorm.neg]
  mul := by
    intro x y
    induction x using Germ.inductionOn with | _ a =>
    induction y using Germ.inductionOn with | _ b =>
    simp only [←Germ.coe_mul,gauge_coe]
    apply Germ.coe_eq.mpr
    filter_upwards [h] with i g
    have : Fact (P i).Prime := ⟨g⟩
    exact padicNorm.mul (a i) (b i)
  div := by
    intro x y
    induction x using Germ.inductionOn with | _ a =>
    induction y using Germ.inductionOn with | _ b =>
    simp only [←Germ.coe_div,gauge_coe]
    apply Germ.coe_eq.mpr
    filter_upwards [h] with i g
    have : Fact (P i).Prime := ⟨g⟩
    exact padicNorm.div (a i) (b i)
  add := by
    intro x y
    induction x using Germ.inductionOn with | _ a =>
    induction y using Germ.inductionOn with | _ b =>
    rw [←Germ.coe_add,gauge_coe,gauge_coe,gauge_coe]
    rcases le_total (gauge P (a:R u)) (gauge P (b:R u)) with t|t
    · rw [gauge_coe,gauge_coe] at t
      rw [max_eq_right t]
      apply Germ.coe_le.mpr
      filter_upwards [h,Germ.coe_le.mp t] with i g d
      have : Fact (P i).Prime := ⟨g⟩
      exact padicNorm.nonarchimedean.trans (max_le d le_rfl)
    rw [gauge_coe,gauge_coe] at t
    rw [max_eq_left t]
    apply Germ.coe_le.mpr
    filter_upwards [h,Germ.coe_le.mp t] with i g d
    have : Fact (P i).Prime := ⟨g⟩
    exact padicNorm.nonarchimedean.trans (max_le le_rfl d)

lemma place_coe (h : ∀ᶠ i in u,(P i).Prime) (a : ℕ → ℚ) :
    (place u h).v (a:R u)=((fun n => padicNorm (P n) (a n)) : R u) := rfl

end
end SigmaReed

/-! The moving prime satisfies countable compactness for strict balls. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u v : Ultrafilter ℕ} {I J : Type} {P N : ℕ → ℕ}

lemma strict (l : Tendsto N u atTop) (h : ∀ᶠ i in u,(P i).Prime) (c r : Finset ℕ → R u)
    (t : ∀ F : Finset (Finset ℕ),∃ x,∀ n∈F,(place u h).v (x-c n)< r n) :
    ∃ x,∀ n,(place u h).v (x-c n)< r n := by
  let G (m : ℕ) (y : ℚ) (n : Finset ℕ) :=
    padicNorm (P m) (y-point (c n) m)< point (r n) m
  refine saturated l (fun a : ℕ → ℚ => (a:R u)) (fun x => ⟨point x,point_mk x⟩)
    G (fun x n => (place u h).v (x-c n)< r n) ?_ t
  intro a n
  conv_lhs => rw [←point_mk (c n),←Germ.coe_sub,place_coe,←point_mk (r n)]
  exact Germ.coe_lt

def cols (u : Ultrafilter ℕ) (x : ℕ → I → ℚ) (j : I) : R u :=
  ((fun n => x n j) : R u)

lemma cols_surj (u : Ultrafilter ℕ) : Function.Surjective (cols (I:=I) u) :=
  fun y => ⟨fun n i => point (y i) n,funext fun i => point_mk (y i)⟩

end
end SigmaReed

/-! Rational representatives for each linear form over the primary ultrapower. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u v : Ultrafilter ℕ} {I J : Type} {P N : ℕ → ℕ}

variable [Fintype I]

lemma represent (L : (I → R u) →ₗ[R u] R u) :
    ∃ f : ℕ → (I → ℚ) → ℚ,∀ t : ℕ → I → ℚ,L (cols u t)=((fun n => f n (t n)) : R u) := by
  let c i := point (L (Pi.single i 1))
  refine ⟨fun n x => ∑ i,x i*c i n,fun t => ?_⟩
  have e : cols u t=∑ i,cols u t i • (Pi.single i (1:R u) : I → R u) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have y : (fun n => ∑ i,t n i*c i n)=∑ i,(fun n => t n i*c i n) := by
    funext n
    rw [Finset.sum_apply]
  rw [e,map_sum,y,Germ.coe_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  have k : L (Pi.single i 1)=(c i:R u) := (point_mk _).symm
  rw [k]
  rfl

end
end SigmaReed

/-! The valuation at every moving prime in a rational ultrapower has the two compactness properties. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u v : Ultrafilter ℕ} {I J : Type} {P N : ℕ → ℕ}

theorem compact (l : Tendsto N u atTop) (h : ∀ᶠ i in u,(P i).Prime) :
    Compact (place u h) := by
  refine ⟨strict l h,?_⟩
  intro I b L w i e t
  choose f g using fun n => represent (L n)
  let T := fun n (x : I → ℚ) (m : ℕ) =>
    x i=point e n ∧ padicNorm (P n) (f m n x) ≤ padicNorm (P n) (point (w m) n)
  let S := fun (x : I → R u) (m : ℕ) => x i=e ∧ (place u h).v (L m x)≤(place u h).v (w m)
  have r (x : ℕ → I → ℚ) (m : ℕ) : S (cols u x) m ↔ ∀ᶠ n in u,T n (x n) m := by
    unfold S
    rw [g]
    conv_lhs => rw [←point_mk e,←point_mk (w m),place_coe,place_coe,cols,Germ.coe_eq,Germ.coe_le]
    exact eventually_and.symm
  obtain ⟨x,d⟩ := saturated l (cols u) (cols_surj u) T S r (by
    intro F
    obtain ⟨y,z,v⟩ := t F
    exact ⟨y,fun j a => ⟨z,v j a⟩⟩)
  exact ⟨x,(d 0).1,fun j => (d j).2⟩

end
end SigmaReed

/-! A triangular matrix of nonarchimedean units is nonsingular if the entries below the diagonal are small. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable {f : ℕ → ℕ → K} {V : Submodule K (ℕ → K)}

lemma strict_sum {t : Finset I} {x : I → K} {z : K} (l : 0< z)
    (h : ∀ i∈t,p.v (x i)< z) : p.v (∑ i∈t,x i)< z := by
  induction t using Finset.induction_on with
  | empty => simpa [p.zero] using l
  | @insert i t v ih =>
    rw [sum_insert v]
    exact (p.add _ _).trans_lt
      (max_lt (h _ (mem_insert_self ..)) (ih fun _ k => h _ (mem_insert_of_mem k)))

lemma triangle {n : ℕ} {g : Fin n → ℕ → K} {m : Fin n → ℕ}
    (b : ∀ i j,p.v (g j (m i))≤1) (e : ∀ i,p.v (g i (m i))=1)
    (t : ∀ i j,j< i → p.v (g j (m i))<1) : LinearIndependent K g := by
  refine Fintype.linearIndependent_iff.mpr fun c z a => ?_
  by_contra h
  obtain ⟨k,_,w⟩ := exists_max_image univ (fun j => p.v (c j)) ⟨a,mem_univ _⟩
  let T := univ.filter fun j => p.v (c j)=p.v (c k)
  obtain ⟨i,y,u⟩ := exists_max_image T id ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have k₀ := (p.pos h).trans_le (w a (mem_univ _))
  have l : 0< p.v (c i) := k₀.trans_eq (mem_filter.mp y).2.symm
  let r := fun j => c j*g j (m i)
  have g₀ : ∑ j,r j=0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,r] using congrFun z (m i)
  have v : p.v (∑ j∈univ.erase i,r j)< p.v (c i) := by
    apply strict_sum l
    intro j h
    rw [show r j=c j*g j (m i) from rfl,p.mul]
    have h' := w j (mem_univ _)
    rcases h'.eq_or_lt with d|d
    · have a : j< i := lt_of_le_of_ne (u j (mem_filter.mpr ⟨mem_univ _,d⟩)) (mem_erase.mp h).1
      rw [d,←(mem_filter.mp y).2]
      exact mul_lt_of_lt_one_right l (t i j a)
    exact (mul_le_of_le_one_right (p.nn _) (b i j)).trans_lt
      (d.trans_eq (mem_filter.mp y).2.symm)
  rw [sum_erase_eq_sub (mem_univ _),g₀,zero_sub,p.neg] at v
  simp [r,p.mul,e] at v

end
end SigmaReed

/-! In finite dimension, uniform integrality turns coordinatewise strict smallness into simultaneous strict smallness. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable {f : ℕ → ℕ → K} {V : Submodule K (ℕ → K)}

theorem residual [FiniteDimensional K V] (k : ∀ i,f i∈V)
    (h : ∀ i,∀ᶠ n in u,p.v (f i n)<1) (g : ∀ᶠ n in u,∀ i,p.v (f i n)≤1) :
    ∀ᶠ n in u,∀ i,p.v (f i n)<1 := by
  by_contra! b
  let P := fun a : ℕ × ℕ => (∀ i,p.v (f i a.1)≤1) ∧ p.v (f a.2 a.1)=1
  let R := fun a y : ℕ × ℕ => p.v (f a.2 y.1)<1
  have w (F : Finset (ℕ × ℕ)) (_ : ∀ a∈F,P a) : ∃ y,P y ∧ ∀ a∈F,R a y := by
    have r := (eventually_all_finset F (l:=(u:Filter ℕ))
      (p:=fun a n => p.v (f a.2 n)<1)).mpr fun a _ => h a.2
    obtain ⟨n,⟨s,t⟩,j,e⟩ := ((g.and r).and b).exists
    exact ⟨(n,j),⟨s,(s j).antisymm e⟩,t⟩
  obtain ⟨s,t,r⟩ := exists_seq_of_forall_finset_exists P R w
  let v : ℕ → V := fun i => ⟨f (s i).2,k _⟩
  let d := Module.finrank K V+1
  have a : LinearIndependent K (fun i : Fin d => v i) := by
    apply LinearIndependent.of_comp V.subtype
    exact triangle (p:=p) (m:=fun i : Fin d => (s i).1)
      (fun i j => (t i).1 (s j).2) (fun i => (t i).2) (fun i j l => r j i l)
  have y := a.fintype_card_le_finrank
  rw [Fintype.card_fin] at y
  exact (Nat.not_succ_le_self _) y

end
end SigmaReed

/-! Simultaneous bounds in a fixed residue class for the square factors. -/

namespace SigmaReed
noncomputable section
open Filter Finset Module
open scoped Classical
variable {u : Ultrafilter ℕ} {I J : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Price K} {x y z : U u K} {a b c : K} {r s : U u K}
variable {f : ℕ → ℕ → K} {V : Submodule K (ℕ → K)}

theorem uniform_class (g : Compact p) (V : Submodule K (ℕ → K)) [FiniteDimensional K V]
    (A Q : ℕ → ℕ → K) (w : (1:ℕ → K)∈V) (t : ∀ i,A i∈V ∧ Q i∈V)
    (h : Law p (fun i => (A i:U u K)) (fun i => (Q i:U u K)))
    (e : ∀ i,∀ᶠ n in u,p.v (Q i n+1)<1) :
    ∀ᶠ n in u,∀ i,p.v (A i n)≤1 ∧ p.v (Q i n)≤1 ∧ p.v (Q i n+1)<1 := by
  have b := integral g V A Q w t h
  have a : ∀ᶠ n in u,∀ i,p.v (Q i n+1)≤1 :=
    b.mono fun _ d i => (p.add _ _).trans (max_le (d i).2 p.one.le)
  have r := residual (V:=V) (f:=fun j => Q j+1) (fun i => V.add_mem (t i).2 w) e a
  exact (b.and r).mono fun _ v i => ⟨(v.1 i).1,(v.1 i).2,v.2 i⟩

end
end SigmaReed

/-! Infinitely many shifts in a finite-dimensional subspace suffice for a linear recurrence. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}

theorem shifts (x : ℕ → K) (V : Submodule K (ℕ → K)) [FiniteDimensional K V]
    (w : ∀ i,∃ j,i< j ∧ (S K ^ j) x∈V) : FiniteDimensional K (hull x) := by
  choose l h g using w
  let f (i : ℕ) := (S K ^ l i) x
  obtain ⟨I,t,_,s,b⟩ := exists_linearIndependent' K f
  let y : I → V := fun i => ⟨f (t i),g _⟩
  have z : LinearIndependent K y := LinearIndependent.of_comp V.subtype b
  let : Fintype I := @Fintype.ofFinite I z.finite
  let n := univ.sup fun i => l (t i)
  let a := fun j : Fin (l n) => (S K ^ j.val) x
  have l' : Submodule.span K (Set.range (f ∘ t)) ≤ Submodule.span K (Set.range a) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    have e : l (t i)≤ n := le_sup (f:=fun j => l (t j)) (mem_univ i)
    exact ⟨⟨_,e.trans_lt (h n)⟩,rfl⟩
  rw [s] at l'
  have p : (S K ^ l n) x ∈ Submodule.span K (Set.range a) :=
    l' (Submodule.subset_span (Set.mem_range_self n))
  obtain ⟨c,r⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp p
  refine SigmaTone.Recur.span (a:=c) fun i => ?_
  have e := congrFun r.symm i
  simpa only [a,SigmaTone.jump_pow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e

end
end SigmaPipe

/-! Uniform agreement with translates in a space of bounded column rank forces recurrence. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}

theorem sampled {z : ℕ → ℕ → K} (V : Submodule K (ℕ → K)) [FiniteDimensional K V]
    (x : ℕ → K) (h : ℕ → ℕ) (t : Tendsto h u atTop)
    (g : ∀ j,z j ∈ V) (s : ∀ᶠ m in u,∀ j,z j m=x (j+h m)) : FiniteDimensional K (hull x) := by
  let b := Module.finBasis K V
  let w (j : ℕ) : V := ⟨z j,g j⟩
  let f (i : Fin (finrank K V)) (j : ℕ) := b.equivFun (w j) i
  let W := Submodule.span K (Set.range f)
  have : FiniteDimensional K W := Module.Finite.span_of_finite _ (Set.finite_range _)
  apply shifts x W
  intro i
  obtain ⟨m,r,p⟩ := (s.and (t.eventually (eventually_gt_atTop i))).exists
  refine ⟨_,p,?_⟩
  have a : (S K ^ h m) x = ∑ i,(b i).val m • f i := by
    ext j
    rw [SigmaTone.jump_pow,←r j]
    have e : z j=∑ i,b.equivFun (w j) i • (b i:ℕ → K) := by
      simpa only [map_sum,map_smul] using! congrArg V.subtype (b.sum_equivFun (w j)).symm
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,mul_comm] using congrFun e m
  rw [a]
  exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))

end
end SigmaPipe

/-! All the cubic identities transfer at once by finite-dimensionality. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}

def Cubic {M : Type} [CommRing M] (A Q : ℕ → M) :=
  ∀ i,A (i+1)*Q (i+1)^2+1=(A i+1)*(Q i^2+Q i+1)

theorem cubic (V : Submodule K (ℕ → K)) [FiniteDimensional K V]
    (A Q : ℕ → ℕ → K) (w : (1:ℕ → K)∈V) (t : ∀ i,A i∈V ∧ Q i∈V)
    (g : Cubic (fun i => (A i:U u K)) (fun i => (Q i:U u K))) :
    ∀ᶠ n in u,Cubic (fun i => A i n) (fun i => Q i n) := by
  let W := V*(V*V)
  have b : V.FG := Module.Finite.iff_fg.mp inferInstance
  have : FiniteDimensional K W := Module.Finite.iff_fg.mpr (b.mul (b.mul b))
  have inc (x : ℕ → K) (hx : x∈V) : x∈V*V := by
    simpa only [mul_one] using Submodule.mul_mem_mul hx w
  have sq (i : ℕ) : Q i^2∈V*V := by
    rw [sq]
    exact Submodule.mul_mem_mul (t i).2 (t i).2
  have o : (1:ℕ → K)∈W := by
    simpa only [one_mul] using Submodule.mul_mem_mul w (inc _ w)
  obtain ⟨L,l⟩ := SigmaReed.lift (K:=K) u
  filter_upwards [SigmaReed.simultaneous W L l] with n f i
  have e : A (i+1)*Q (i+1)^2+1∈W := W.add_mem
    (Submodule.mul_mem_mul (t _).1 (sq _)) o
  have d : (A i+1)*(Q i^2+Q i+1)∈W := Submodule.mul_mem_mul (V.add_mem (t _).1 w)
    ((V*V).add_mem ((V*V).add_mem (sq _) (inc _ (t _).2)) (inc _ w))
  change (A (i+1)*Q (i+1)^2+1 : ℕ → K) n=((A i+1)*(Q i^2+Q i+1) : ℕ → K) n
  rw [←f _ e,←f _ d]
  exact congrArg (L n) (g i)

end
end SigmaPipe

/-! Predictions are linear on a frame extended by one constant coordinate. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {M B : Type} [AddCommGroup M] [Module K M] [One M]
variable [AddCommGroup B] [Module K B] [One B]
variable {A Q : ℕ → M} {c b : ℕ → Slot r → K}

def input (A Q : ℕ → M) (i : ℕ) : Slot r → M
  | none => 1
  | some (j,true) => A (i+j.val)
  | some (j,false) => Q (i+j.val)

def row (c : Slot r → K) (A Q : ℕ → M) (i : ℕ) : M :=
  ∑ j,c j • input A Q i j

def Follows (c b : ℕ → Slot r → K) (A Q : ℕ → M) :=
  ∀ i,A (i+r)=row (c i) A Q i ∧ Q (i+r)=row (b i) A Q i

lemma read_row (L : M →ₗ[K] B) (e : L 1=1) (d : Slot r → K) (i : ℕ) :
    L (row d A Q i)=row d (L ∘ A) (L ∘ Q) i := by
  rw [row,map_sum,row]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rcases j with _|⟨j,_|_⟩
  · simp only [input,e]
  · rfl
  · rfl

lemma Follows.map (g : Follows c b A Q) (L : M →ₗ[K] B) (e : L 1=1) :
    Follows c b (L ∘ A) (L ∘ Q) := by
  intro i
  simp only [Function.comp_apply,(g i).1,(g i).2,read_row L e,and_self]

end
end SigmaPipe

/-! Fixed memory suffices for a rank bound even with arbitrary coefficients at every time. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {M B : Type} [AddCommGroup M] [Module K M] [One M]
variable [AddCommGroup B] [Module K B] [One B]
variable {A Q : ℕ → M} {c b : ℕ → Slot r → K}

theorem Follows.finite (g : Follows c b A Q) :
    ∃ V : Submodule K M, FiniteDimensional K V ∧ 1∈V ∧ ∀ i,A i∈V ∧ Q i∈V := by
  let X := insert (1:M) (Set.range (fun j : Fin r => A j.val) ∪
    Set.range (fun j : Fin r => Q j.val))
  let V := Submodule.span K X
  have e : X.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  have o : (1:M)∈V := Submodule.subset_span (Set.mem_insert _ _)
  refine ⟨V, Module.Finite.span_of_finite _ e,o,?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases t : j< r
    · exact ⟨Submodule.subset_span (Or.inr (.inl ⟨⟨j,t⟩,rfl⟩)),
        Submodule.subset_span (Or.inr (.inr ⟨⟨j,t⟩,rfl⟩))⟩
    obtain ⟨i,z⟩ := Nat.exists_eq_add_of_le (le_of_not_gt t)
    have s (d : Slot r → K) : row d A Q i∈V := by
      apply V.sum_mem
      intro x _
      apply V.smul_mem
      rcases x with _|⟨f,_|_⟩
      · exact o
      · exact (ih (i+f.val) (by omega)).2
      exact (ih (i+f.val) (by omega)).1
    rw [show j=i+r by omega,(g i).1,(g i).2]
    exact ⟨s _,s _⟩

end
end SigmaPipe

/-! Every affine system has finite rank representatives satisfying its equations everywhere. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {A Q : ℕ → K} {c b : ℕ → Slot r → K}

lemma units (u : Ultrafilter ℕ) (K : Type) [Field K] :
    ∃ L : ℕ → U u K →ₗ[K] K,(∀ n,L n 1=1) ∧ ∀ x : U u K,((fun n => L n x) : U u K)=x := by
  obtain ⟨L,l⟩ := SigmaReed.lift (K:=K) u
  have e : ∀ᶠ n in u,L n 1=1 := Germ.coe_eq.mp (l 1)
  obtain ⟨i,g⟩ := e.exists
  refine ⟨fun n => if L n 1=1 then L n else L i, fun n => ?_,fun x => ?_⟩
  · by_cases d : L n 1=1
    · simp [d]
    · simp [d,g]
  · conv_rhs => rw [←l x]
    apply Germ.coe_eq.mpr
    filter_upwards [e] with m a
    simp [a]

theorem represent {A Q : ℕ → U u K} (w : Follows c b A Q) :
    ∃ (V : Submodule K (ℕ → K)) (F G : ℕ → ℕ → K),
      FiniteDimensional K V ∧ 1∈V ∧ (∀ i,F i∈V ∧ G i∈V) ∧
      (∀ i,(F i:U u K)=A i ∧ (G i:U u K)=Q i) ∧
      ∀ n,Follows c b (fun i => F i n) (fun i => G i n) := by
  obtain ⟨L,o,h⟩ := units u K
  obtain ⟨W,g,e,d⟩ := w.finite
  let T := LinearMap.pi L
  refine ⟨W.map T,T ∘ A,T ∘ Q,inferInstance,⟨1,e,funext o⟩,fun i =>
    ⟨⟨_,(d i).1,rfl⟩,⟨_,(d i).2,rfl⟩⟩,fun i => ⟨h _,h _⟩,fun n => w.map (L n) (o n)⟩

end
end SigmaPipe

/-! Repeating finite words of instructions produces an exact affine rule on germs. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {A Q : ℕ → K} {c b : ℕ → Slot r → K}

def tail (A : ℕ → K) (h : ℕ) (j : ℕ) := A (j+h)

def germ (u : Ultrafilter ℕ) (A : ℕ → K) (h : ℕ → ℕ) (i : ℕ) : U u K :=
  ((fun m => tail A (h m) i) : U u K)

lemma row_germ (u : Ultrafilter ℕ) (c : Slot r → K) (i : ℕ) :
    row c (germ u A h) (germ u Q h) i=
      ((fun m => row c (tail A (h m)) (tail Q (h m)) i) : U u K) := by
  have e (x : Slot r) : input (germ u A h) (germ u Q h) i x=
      ((fun m => input (tail A (h m)) (tail Q (h m)) i x) : U u K) := by
    rcases x with _|⟨j,_|_⟩ <;> rfl
  have d : (fun m => row c (tail A (h m)) (tail Q (h m)) i)=
      ∑ x,c x • (fun m => input (tail A (h m)) (tail Q (h m)) i x) := by
    funext m
    simp only [row,Finset.sum_apply,Pi.smul_apply]
  rw [d,Germ.coe_sum]
  simp only [row,e,Germ.coe_smul]

def Echo (h : ℕ → ℕ) (c b : ℕ → Slot r → K) (A Q : ℕ → K) :=
  ∀ m,∀ i≤ m,tail A (h m) (i+r)=row (c i) (tail A (h m)) (tail Q (h m)) i ∧
    tail Q (h m) (i+r)=row (b i) (tail A (h m)) (tail Q (h m)) i

lemma Echo.follows (g : Echo h c b A Q) (t : Tendsto (fun n : ℕ => n) u atTop) :
    Follows c b (germ u A h) (germ u Q h) := by
  intro i
  rw [row_germ,row_germ]
  have w := t.eventually (eventually_ge_atTop i)
  exact ⟨Germ.coe_eq.mpr (w.mono fun m v => (g m i v).1),
    Germ.coe_eq.mpr (w.mono fun m v => (g m i v).2)⟩

end
end SigmaPipe

/-! Transfer the recurrence and its fixed finite prefix to a family of exact predictions. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {A Q : ℕ → K} {c b : ℕ → Slot r → K}
variable {F G : ℕ → ℕ → K} {V : Submodule K (ℕ → K)}

structure Slice (u : Ultrafilter ℕ) (h : ℕ → ℕ) (c b : ℕ → Slot r → K)
    (A Q : ℕ → K) (V : Submodule K (ℕ → K)) (F G : ℕ → ℕ → K) : Prop where
  one : 1∈V
  span : ∀ i,F i∈V ∧ G i∈V
  matchAt : ∀ i,∀ᶠ n in u,F i n=tail A (h n) i ∧ G i n=tail Q (h n) i
  rule : ∀ n,Follows c b (fun i => F i n) (fun i => G i n)

theorem slice (g : Echo h c b A Q) (t : Tendsto (fun n : ℕ => n) u atTop) :
    ∃ (W : Submodule K (ℕ → K)) (F G : ℕ → ℕ → K),
      FiniteDimensional K W ∧ Slice u h c b A Q W F G := by
  obtain ⟨W,F,G,z,o,w,v,s⟩ := represent (g.follows t)
  exact ⟨W,F,G,z,o,w,fun i =>
    (Germ.coe_eq.mp (v i).1).and (Germ.coe_eq.mp (v i).2),s⟩

lemma Cubic.tail (g : Cubic A Q) (m : ℕ) : Cubic (tail A m) (tail Q m) := by
  intro i
  simp only [SigmaPipe.tail,add_right_comm i 1 m]
  exact g (i+m)

lemma Slice.cubes (s : Slice u h c b A Q V F G) (w : Cubic A Q) :
    Cubic (fun i => (F i:U u K)) (fun i => (G i:U u K)) := by
  intro i
  change (↑(F (i+1)*G (i+1)^2+1 : ℕ → K) : U u K)=
    (↑((F i+1)*(G i^2+G i+1) : ℕ → K) : U u K)
  apply Germ.coe_eq.mpr
  filter_upwards [s.matchAt i,s.matchAt (i+1)] with n x y
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.one_apply,x.1,x.2,y.1,y.2]
  exact w.tail (h n) i

end
end SigmaPipe

/-! Every finite set of valuations and a chosen residue class can be tested uniformly. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable [LinearOrder K] [IsStrictOrderedRing K]
variable {A Q : ℕ → K} {c b : ℕ → Slot r → K}
variable {F G : ℕ → ℕ → K} {V : Submodule K (ℕ → K)}
variable {p : Price K} [FiniteDimensional K V]

def UnitsAt (p : Price K) (A Q : ℕ → K) :=
  ∀ i,p.v (A i)=1 ∧ p.v (Q i)=1

omit [FiniteDimensional K V] in
lemma Slice.law (s : Slice u h c b A Q V F G) (w : Cubic A Q) (z : UnitsAt p A Q) :
    Law p (fun i => (F i:U u K)) (fun i => (G i:U u K)) := by
  refine ⟨fun i => ?_,s.cubes w⟩
  constructor
  · rw [SigmaReed.size_mk,←Germ.coe_one]
    apply Germ.coe_eq.mpr
    filter_upwards [s.matchAt i] with n e
    rw [e.1]
    exact (z (i+h n)).1
  · rw [SigmaReed.size_mk,←Germ.coe_one]
    apply Germ.coe_eq.mpr
    filter_upwards [s.matchAt i] with n e
    rw [e.2]
    exact (z (i+h n)).2

lemma Slice.places [Finite I] (s : Slice u h c b A Q V F G) (w : Cubic A Q)
    (p : I → Price K) (g : ∀ j,SigmaReed.Compact (p j)) (z : ∀ j,UnitsAt (p j) A Q) :
    ∀ᶠ n in u,∀ j,∀ i,(p j).v (F i n)≤1 ∧ (p j).v (G i n)≤1 :=
  eventually_all.mpr fun j => SigmaReed.integral (g j) V F G s.one s.span (s.law w (z j))

lemma Slice.residue (s : Slice u h c b A Q V F G) (w : Cubic A Q)
    (g : SigmaReed.Compact p) (z : UnitsAt p A Q) (e : ∀ i,p.v (Q i+1)<1) :
    ∀ᶠ n in u,∀ i,p.v (G i n+1)<1 := by
  have t (i : ℕ) : ∀ᶠ n in u,p.v (G i n+1)<1 := by
    filter_upwards [s.matchAt i] with n d
    rw [d.2]
    exact e _
  exact (SigmaReed.uniform_class g V F G s.one s.span (s.law w z) t).mono
    fun _ a i => (a i).2.2

end
end SigmaPipe

/-! Integrality at the primes of the denominator suffices for an affine prediction. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaHarp (dot)
open SigmaChord (source)
variable {p M X : ℕ} {D : Fin k → ℕ}

def Supported (D : Fin k → ℕ) (c : I → ℚ) :=
  ∀ p : ℕ,p.Prime → p∉Set.range D → ∀ j,padicNorm p (c j) ≤ 1

lemma Supported.integer [Fintype I] {c : I → ℚ} (s : Supported D c) (w : I → ℕ)
    (e : ∀ j,padicNorm (D j) (dot c (fun i => (w i:ℚ))) ≤ 1) :
    ∃ z : ℤ,(z:ℚ)=dot c (fun i => (w i:ℚ)) := by
  apply SigmaHarp.integer
  intro p hp
  rw [Padic.eq_padicNorm]
  have h : padicNorm p (dot c (fun i => (w i:ℚ))) ≤ 1 := by
    by_cases t : p∈Set.range D
    · obtain ⟨j,rfl⟩ := t
      exact e j
    refine padicNorm.sum_le' (fun i _ => ?_) zero_le_one
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (s p hp.out t i)).trans
      (padicNorm.of_nat _)
  exact_mod_cast h

lemma cutoff [Fintype I] {c : I → ℚ} (h : ∑ i,|c i| < (M:ℚ)) (x : 0< X)
    (w : I → ℕ) (e : ∀ i,M*w i ≤ X) : |dot c (fun i => (w i:ℚ))| < (X:ℚ) := by
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg M)
  calc
    (M:ℚ)*|dot c (fun i => (w i:ℚ))| ≤ (M:ℚ)*∑ i,|c i*(w i:ℚ)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ (∑ i,|c i|)*X := by
      rw [mul_sum,sum_mul]
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ ↑(w i) from Nat.cast_nonneg _),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast e i) (abs_nonneg _)
    _ < (M:ℚ)*X := mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr x)

end
end SigmaPipe

/-! The cofactor alone needs a size bound. There is no size restriction on the square-root rule. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaHarp (dot)
open SigmaChord (source)
variable {p M X : ℕ} {D : Fin k → ℕ}

def value [Fintype I] (c : I → ℚ) (w : I → ℕ) := dot c (fun i => (w i:ℚ))

lemma restore [Fintype I] {c b : I → ℚ} {l y : ℕ}
    (s : Supported D c) (t : Supported D b)
    (w : I → ℕ) (z : ∀ i,M*w i ≤ l*y^2) (a : ∑ i,|c i| < (M:ℚ))
    (pl : l.Prime) (py : y.Prime) (r : y%3=2)
    (e : value c w*(value b w)^2=(l:ℚ)*y^2)
    (g : ∀ j,padicNorm (D j) (value c w)≤1 ∧ padicNorm (D j) (value b w)≤1)
    (h : padicNorm 3 (value b w+1)<1) :
    value c w=(l:ℚ) ∧ value b w=(y:ℚ) := by
  obtain ⟨f,hf⟩ := s.integer w fun j => (g j).1
  obtain ⟨m,hm⟩ := t.integer w fun j => (g j).2
  change (f:ℚ)=value c w at hf
  change (m:ℚ)=value b w at hm
  have v : |value c w| < (l:ℚ)*y^2 := by
    simpa only [value,Nat.cast_mul,Nat.cast_pow] using cutoff a (mul_pos pl.pos (pow_pos py.pos 2)) w z
  rw [←hf,←hm] at e ⊢
  rw [←hf] at v
  rw [←hm,show (m:ℚ)+1=((m+1:ℤ):ℚ) by push_cast;rfl] at h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have j := (padicNorm.int_lt_one_iff (p:=3) _).mp h
  have f' : m%3=2 := by norm_num at j;omega
  obtain ⟨x,u⟩ := SigmaChord.recover pl py r e f' v
  exact ⟨by exact_mod_cast x,by exact_mod_cast u⟩

end
end SigmaPipe

/-! The state dominates every earlier coordinate by the square of the scale. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaHarp (dot)
open SigmaChord (source X)
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → Slot r → ℚ}

lemma margin (w : Chain v N τ a q d) (z : i≤ j) :
    ∀ᶠ n in v,N n^2*view τ a n i ≤ X τ a q n j ∧
      N n^2*view τ q n i ≤ X τ a q n j ∧ N n^2*1 ≤ X τ a q n j := by
  filter_upwards [w.left i,w.right i,w.monotone z] with n e t y
  have u : N n^2*view τ a n i ≤ X τ a q n i := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t.2.1.le _)
  refine ⟨u.trans y,le_trans ?_ y,(Nat.mul_le_mul_left _ e.1.pos).trans (u.trans y)⟩
  unfold X
  rw [sq,sq,mul_assoc]
  exact Nat.mul_le_mul e.2.1.le (Nat.mul_le_mul_right _ t.2.1.le)

lemma frame_margin (w : Chain v N τ a q d) (i r : ℕ) :
    ∀ᶠ n in v,∀ x : Slot r,N n^2 * source (view τ a n) (view τ q n) i x ≤ X τ a q n (i+r) := by
  apply eventually_all.mpr
  rintro (_|⟨j,_|_⟩)
  · exact (margin w (le_refl (i+r))).mono fun _ e => e.2.2
  · exact (margin w (Nat.add_le_add_left j.isLt.le i)).mono fun _ e => e.2.1
  exact (margin w (Nat.add_le_add_left j.isLt.le i)).mono fun _ e => e.1

end
end SigmaPipe

/-! The moving rational coefficients and inputs give the pointwise rational prediction. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaHarp (dot)
open SigmaChord (source X)
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → Slot r → ℚ}

def coeff (v : Ultrafilter ℕ) (c : ℕ → Slot r → ℚ) (x : Slot r) : R v :=
  ((fun n => c n x) : R v)

def read (τ a q : ℕ → ℕ) (c : ℕ → Slot r → ℚ) (i n : ℕ) :=
  value (c n) (source (view τ a n) (view τ q n) i)

lemma row_read (v : Ultrafilter ℕ) (τ a q : ℕ → ℕ) (c : ℕ → Slot r → ℚ) (i : ℕ) :
    row (coeff v c) (seq v (view τ a)) (seq v (view τ q)) i =
      (read τ a q c i : R v) := by
  let z (x : Slot r) (n : ℕ) := (source (view τ a n) (view τ q n) i x : ℚ)
  have e (x : Slot r) : input (seq v (view τ a)) (seq v (view τ q)) i x=(z x:R v) := by
    rcases x with _|⟨j,_|_⟩
    · change (1:R v)=(↑(fun _ : ℕ => ((1:ℕ):ℚ)) : R v)
      simp only [Nat.cast_one]
      rfl
    · rfl
    · rfl
  have s : read τ a q c i=∑ x,(fun n => c n x)*z x := by
    funext n
    simp only [read,value,dot,z,Finset.sum_apply,Pi.mul_apply]
  rw [s,Germ.coe_sum]
  simp only [row,e,smul_eq_mul,Germ.coe_mul,coeff]

end
end SigmaPipe

/-! An integral prediction with the right residue and cubic product determines the actual primes. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaHarp (dot)
open SigmaChord (source X)
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → Slot r → ℚ}

open SigmaReed (gauge)

def Good (D : Fin k → ℕ) (M : ℕ) (c b : Slot r → ℚ) :=
  Supported D c ∧ Supported D b ∧ ∑ x,|c x| < ((M^2:ℕ):ℚ)

def Sound (v : Ultrafilter ℕ) (N : ℕ → ℕ) (D : Fin k → ℕ → ℕ)
    (c b : ℕ → Slot r → ℚ) :=
  ∀ᶠ n in v,Good (fun j => D j n) (N n) (c n) (b n)

def Tested (D : Fin k → ℕ → ℕ) (x y : R v) :=
  (∀ j,gauge (D j) x ≤ 1 ∧ gauge (D j) y ≤ 1) ∧ gauge (fun _ => 3) (y+1)<1

lemma tested {f g : ℕ → ℚ} (t : Tested D (f:R v) (g:R v)) :
    ∀ᶠ n in v,(∀ j,padicNorm (D j n) (f n)≤1 ∧ padicNorm (D j n) (g n)≤1) ∧
      padicNorm 3 (g n+1)<1 := by
  exact (eventually_all.mpr fun j =>
    ((Germ.coe_le (f:=fun n => padicNorm (D j n) (f n)) (g:=fun _ => 1)).mp (t.1 j).1).and
    ((Germ.coe_le (f:=fun n => padicNorm (D j n) (g n)) (g:=fun _ => 1)).mp (t.1 j).2)).and
    ((Germ.coe_lt (f:=fun n => padicNorm 3 (g n+1)) (g:=fun _ => 1)).mp t.2)

lemma identify (w : Chain v N τ a q d) (s : Sound v N D c b) {x y : R v}
    (e : x=row (coeff v c) (seq v (view τ a)) (seq v (view τ q)) i)
    (f : y=row (coeff v b) (seq v (view τ a)) (seq v (view τ q)) i)
    (p : x*y^2=seq v (view τ a) (i+r)*seq v (view τ q) (i+r)^2) (t : Tested D x y) :
    x=seq v (view τ a) (i+r) ∧ y=seq v (view τ q) (i+r) := by
  rw [row_read] at e f
  subst x y
  have l := (Germ.coe_eq (f:=fun n => read τ a q c i n * read τ a q b i n ^ 2)
    (g:=fun n => (view τ a n (i+r):ℚ) * (view τ q n (i+r):ℚ)^2)).mp p
  have u : ∀ᶠ n in v, read τ a q c i n=(view τ a n (i+r):ℚ) ∧
      read τ a q b i n=(view τ q n (i+r):ℚ) := by
    filter_upwards [s,l,tested t,frame_margin w i r,w.left (i+r),
      w.right (i+r),w.rem (i+r)] with n o h z j a' q' r'
    exact restore o.1 o.2.1 (source (view τ a n) (view τ q n) i) j o.2.2 a'.1 q'.1 r' h z.1 z.2
  exact ⟨Germ.coe_eq.mpr (u.mono fun _ e => e.1),Germ.coe_eq.mpr (u.mono fun _ e => e.2)⟩

end
end SigmaPipe

/-! Agreement through the previous step identifies both candidate rows and their product. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {A Q : ℕ → K} {c b : ℕ → Slot r → K}

lemma row_shift {F G : ℕ → K} (i m : ℕ) (c : Slot r → K)
    (s : ∀ j< i+r,F j=A (j+m) ∧ G j=Q (j+m)) :
    row c F G i=row c A Q (i+m) := by
  apply sum_congr rfl
  rintro (_|⟨j,_|_⟩) _
  · rfl
  · rw [input,input,(s _ (Nat.add_lt_add_left j.isLt i)).2,add_right_comm]
  rw [input,input,(s _ (Nat.add_lt_add_left j.isLt i)).1,add_right_comm]

lemma product {F G : ℕ → K} (e : Cubic A Q) (w : Cubic F G)
    (t : 0< i) (s : ∀ j< i,F j=A (j+m) ∧ G j=Q (j+m)) :
    F i*G i^2=A (i+m)*Q (i+m)^2 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  have g := s l (Nat.lt_succ_self _)
  apply add_right_cancel (b:=(1:K))
  rw [w l,g.1,g.2,add_right_comm l 1 m,e (l+m)]

end
end SigmaPipe

/-! One initial frame and the simultaneous valuation tests recover an entire shifted chain. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

local notation "leftSeq" => seq v (view τ a)
local notation "rightSeq" => seq v (view τ q)

theorem exact_rows (w : Chain v N τ a q d) (s : ∀ i,Sound v N D (c i) (b i))
    {F G : ℕ → R v} (e : Cubic F G) (g : Follows (coeff v ∘ c) (coeff v ∘ b) F G)
    (l : ∀ i≤ r,F i=leftSeq (i+m) ∧ G i=rightSeq (i+m)) (z : ∀ j,Tested D (F j) (G j)) :
    ∀ j,F j=leftSeq (j+m) ∧ G j=rightSeq (j+m) := by
  have u : Cubic leftSeq rightSeq := SigmaTone.link w.step
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases t : j≤ r
    · exact l _ t
    obtain ⟨i,f⟩ := Nat.exists_eq_add_of_le (le_of_not_ge t)
    rw [add_comm r i] at f
    subst j
    have x := product u e (show 0< i+r by omega) ih
    rw [add_right_comm i r m] at x ⊢
    exact identify w (s i)
      ((g i).1.trans (row_shift i m _ ih)) ((g i).2.trans (row_shift i m _ ih)) x (z _)

end
end SigmaPipe

/-! The actual prime coordinates are units at every place below the scale. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

local notation "leftSeq" => seq v (view τ a)
local notation "rightSeq" => seq v (view τ q)

def Below (v : Ultrafilter ℕ) (N P : ℕ → ℕ) :=
  ∀ᶠ n in v,(P n).Prime ∧ P n ≤ N n

lemma unit (e : ∀ᶠ n in v,(P n).Prime) (g : Below v N P)
    {f : ℕ → ℕ → ℕ} (t : SigmaTone.Track v N d f) (i : ℕ) :
    (place v e).v (seq v f i) = 1 := by
  apply (Germ.coe_eq (f:=fun n => padicNorm (P n) (f n i)) (g:=fun _ => 1)).mpr
  filter_upwards [g,t i] with n h w
  have : Fact (P n).Prime := ⟨h.1⟩
  have : Fact (f n i).Prime := ⟨w.1⟩
  exact padicNorm.padicNorm_of_prime_of_ne (h.2.trans_lt w.2.1).ne

lemma at_place (w : Chain v N τ a q d) (t : Below v N P) (g : ∀ᶠ n in v,(P n).Prime) :
    UnitsAt (place v g) leftSeq rightSeq :=
  fun i => ⟨unit g t w.left i,unit g t w.right i⟩

lemma three (w : Chain v N τ a q d) :
    Below v N (fun _ => 3) ∧ ∀ i,SigmaReed.gauge (fun _ => 3) (rightSeq i+1)<1 := by
  have t : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨(w.tend.eventually (eventually_ge_atTop 3)).mono fun _ b => ⟨t.out,b⟩,fun i => ?_⟩
  apply (Germ.coe_lt (f:=fun n => padicNorm 3 ((view τ q n i:ℚ)+1)) (g:=fun _ => 1)).mpr
  filter_upwards [w.rem i] with n z
  rw [←Nat.cast_succ]
  exact (padicNorm.nat_lt_one_iff _).mpr (by omega)

end
end SigmaPipe

/-! The predictions agree with every translated observation on one large set. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

local notation "leftSeq" => seq v (view τ a)
local notation "rightSeq" => seq v (view τ q)
variable {F G : ℕ → ℕ → R v} {V : Submodule (R v) (ℕ → R v)} [FiniteDimensional (R v) V]

lemma Slice.pass (s : Slice u h (coeff v ∘ c) (coeff v ∘ b) leftSeq rightSeq V F G)
    (w : Chain v N τ a q d) (t : ∀ j,Below v N (D j)) :
    ∀ᶠ n in u,∀ i,Tested D (F i n) (G i n) := by
  have l : Cubic leftSeq rightSeq := SigmaTone.link w.step
  have g (j) : ∀ᶠ n in v,(D j n).Prime := (t j).mono fun _ e => e.1
  have e := s.places l (fun j => place v (g j)) (fun j => SigmaReed.compact w.tend (g j))
    fun j => at_place w (t j) (g j)
  have p : ∀ᶠ _ in (v : Filter ℕ),Nat.Prime 3 := .of_forall fun _ => by decide
  have r := s.residue l (SigmaReed.compact (P:=fun _ => 3) w.tend p)
    (at_place w (three w).1 p) (three w).2
  filter_upwards [e,r] with n a' b' i
  exact ⟨fun j => a' j i,b' i⟩

theorem Slice.realize (s : Slice u h (coeff v ∘ c) (coeff v ∘ b) leftSeq rightSeq V F G)
    (w : Chain v N τ a q d) (t : ∀ j,Below v N (D j)) (o : ∀ i,Sound v N D (c i) (b i)) :
    ∀ᶠ n in u,∀ i,F i n=leftSeq (i+h n) ∧ G i n=rightSeq (i+h n) := by
  have l : Cubic leftSeq rightSeq := SigmaTone.link w.step
  have a' := cubic V F G s.one s.span (s.cubes l)
  have d' : ∀ᶠ n in u,∀ i : Fin (r+1),F i.val n=leftSeq (i.val+h n) ∧ G i.val n=rightSeq (i.val+h n) :=
    eventually_all.mpr fun i => s.matchAt i.val
  filter_upwards [s.pass w t,a',d'] with n z g y
  exact exact_rows w o g (s.rule n) (fun i l => y ⟨i,Nat.lt_succ_of_le l⟩) z

end
end SigmaPipe

/-! Repeated affine instructions with arbitrary long matches would contradict the recurrence obstruction. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

local notation "leftSeq" => seq v (view τ a)
local notation "rightSeq" => seq v (view τ q)

theorem no_echo (w : Chain v N τ a q d) (t : ∀ j,Below v N (D j))
    (o : ∀ i,Sound v N D (c i) (b i)) (y : ∀ m,m< h m)
    (g : Echo h (coeff v ∘ c) (coeff v ∘ b) leftSeq rightSeq) : False := by
  let u := hyperfilter ℕ
  have m : Tendsto (fun n : ℕ => n) u atTop := tendsto_id.mono_left Nat.hyperfilter_le_atTop
  have l : Tendsto h u atTop := tendsto_atTop.2 fun j =>
    (m.eventually (eventually_ge_atTop j)).mono fun n e => le_trans e (y n).le
  obtain ⟨V,F,G,v',s⟩ := slice g m
  have e := s.realize w t o
  have : FiniteDimensional (R v) (hull leftSeq) :=
    sampled V _ h l (fun i => (s.span i).1) (e.mono fun _ z i => (z i).1)
  have : FiniteDimensional (R v) (hull rightSeq) :=
    sampled V _ h l (fun i => (s.span i).2) (e.mono fun _ z i => (z i).2)
  exact SigmaTone.impossible w.tend w.left w.right w.step

end
end SigmaPipe

/-! A recurrent ultrafilter has arbitrarily large returns on every member. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (Returns source add_view)
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

lemma far (g : Returns v τ) (p : ℕ → Prop) (t : ∀ᶠ n in v,p n) (m : ℕ) :
    ∃ h : ℕ,m< h ∧ ∀ᶠ n in v,p (τ^[h] n) := by
  induction m with
  | zero => exact g p t
  | succ m ih =>
    obtain ⟨l,d,e⟩ := ih
    obtain ⟨s,u,f⟩ := g (fun n => p (τ^[l] n)) e
    exact ⟨l+s,by omega,by simpa only [Function.iterate_add_apply] using f⟩

lemma move_row (A Q : ℕ → K) (c : Slot r → K) (i m : ℕ) :
    row c (tail A m) (tail Q m) i=row c A Q (i+m) :=
  row_shift i m c fun _ _ => ⟨rfl,rfl⟩

lemma read_shift {z : ℕ → Slot r → ℚ} (l : ∀ n,z (τ n)=z n) (n i m : ℕ) :
    read τ a q z i (τ^[m] n)=read τ a q z (i+m) n := by
  have e : z (τ^[m] n)=z n := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',l,ih]
  unfold read
  rw [e]
  congr 1
  funext x
  rcases x with _|⟨j,_|_⟩
  · rfl
  · rw [source,source,add_view,add_right_comm]
  rw [source,source,add_view,add_right_comm]

end
end SigmaPipe

/-! Repeated finite prefixes of a correct prediction yield exact equations on a translated frame. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (Returns source add_view)
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}

def Hit (a q : ℕ → ℕ) (c b : Slot r → ℚ) (i : ℕ) :=
  (a (i+r):ℚ)=value c (source a q i) ∧ (q (i+r):ℚ)=value b (source a q i)

lemma repeats (g : Returns v τ)
    (l : ∀ i n,c i (τ n)=c i n ∧ b i (τ n)=b i n)
    (w : ∀ i,∀ᶠ n in v, Hit (view τ a n) (view τ q n) (c i n) (b i n) i) :
    ∃ h : ℕ → ℕ,(∀ m,m< h m) ∧ Echo h (coeff v ∘ c) (coeff v ∘ b)
      (seq v (view τ a)) (seq v (view τ q)) := by
  let B (m n : ℕ) := ∀ i : Fin (m+1),
    Hit (view τ a n) (view τ q n) (c i.val n) (b i.val n) i.val
  choose h e z using fun m => far g (B m) (eventually_all.mpr fun i => w i.val) m
  refine ⟨h,e,fun m i t => ?_⟩
  have y : ∀ᶠ n in v,
      (view τ a n (i+h m+r):ℚ)=read τ a q (c i) (i+h m) n ∧
      (view τ q n (i+h m+r):ℚ)=read τ a q (b i) (i+h m) n := by
    filter_upwards [z m] with n o
    rw [←read_shift (fun n => (l i n).1),←read_shift (fun n => (l i n).2),
      add_right_comm i (h m) r,←add_view τ a n (i+r) (h m),←add_view τ q n (i+r) (h m)]
    exact o ⟨i,Nat.lt_succ_of_le t⟩
  rw [move_row,move_row,tail,tail,add_right_comm i r (h m),Function.comp_apply,
    Function.comp_apply,row_read,row_read]
  exact ⟨Germ.coe_eq.mpr (y.mono fun _ v => v.1),Germ.coe_eq.mpr (y.mono fun _ v => v.2)⟩

end
end SigmaPipe

/-! Finite choices of rules that stay fixed within each individual chain are impossible on a recurrent sample. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (Returns source add_view)
variable {D : Fin k → ℕ → ℕ} {c b : ℕ → ℕ → Slot r → ℚ}
variable {Z Y : Fin j → ℕ → Slot r → ℚ}

theorem obstruct (w : Chain v N τ a q d) (g : Returns v τ)
    (t : ∀ i,Below v N (D i)) (s : ∀ i,Sound v N D (Z i) (Y i))
    (l : ∀ i n,Z i (τ n)=Z i n ∧ Y i (τ n)=Y i n)
    (e : ∀ i,∀ᶠ n in v,∃ z : Fin j,
      Hit (view τ a n) (view τ q n) (Z z n) (Y z n) i) : False := by
  have r (i : ℕ) : ∃ z : Fin j,∀ᶠ n in v,
      Hit (view τ a n) (view τ q n) (Z z n) (Y z n) i := by
    obtain ⟨z,_,h⟩ := SigmaChord.select (s:=univ)
      (P:=fun n z => Hit (view τ a n) (view τ q n) (Z z n) (Y z n) i)
      (by simpa only [mem_univ,true_and] using e i)
    exact ⟨z,h⟩
  choose z h using r
  obtain ⟨f,y,o⟩ := repeats (c:=Z ∘ z) (b:=Y ∘ z) g (fun i => l (z i)) h
  exact no_echo (c:=Z ∘ z) (b:=Y ∘ z) w t (fun i => s (z i)) y o

end
end SigmaPipe

/-! Specifications on finite prime chains are inherited on subintervals. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (source shift sample advance level pos read_sample)
variable {M L : ℕ} {D : Fin k → ℕ} {Z Y : Fin j → Slot r → ℚ}

structure Fits (d M L : ℕ) (a q : ℕ → ℕ) (D : Fin k → ℕ) (Z Y : Fin j → Slot r → ℚ) : Prop where
  left : SigmaTone.PrimeBox d M L a
  right : SigmaTone.PrimeBox d M L q
  step : ∀ i< L,SigmaTone.Pair a q i
  rem : ∀ i≤ L,q i%3=2
  primes : ∀ t,(D t).Prime ∧ D t≤ M
  rules : ∀ z,Good D M (Z z) (Y z)
  apply : ∀ i,i+r≤ L → ∃ z,Hit a q (Z z) (Y z) i

lemma Fits.cut (w : Fits d M L a q D Z Y) (e : m≤ L) : Fits d M m a q D Z Y :=
  ⟨fun _ t => w.left _ (t.trans e),fun _ t => w.right _ (t.trans e),
   fun _ t => w.step _ (t.trans_le e),fun _ t => w.rem _ (t.trans e),
   w.primes,w.rules,fun _ t => w.apply _ (t.trans e)⟩

lemma Fits.shifted (w : Fits d M L a q D Z Y) (e : m+i+r≤ L) :
    ∃ z,Hit (shift a m) (shift q m) (Z z) (Y z) i := by
  obtain ⟨z,h⟩ := w.apply _ e
  have s : (source (shift a m) (shift q m) i : Slot r → ℕ)=source a q (m+i) := by
    funext x
    rcases x with _|⟨t,_|_⟩ <;> simp only [source,shift,add_assoc]
  refine ⟨z,?_⟩
  rw [Hit,s]
  simpa only [Hit,shift,add_assoc] using h

end
end SigmaPipe

/-! Unbounded lengths would give recurrent samples with unchanged menus and prime supports. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (source shift sample advance level pos read_sample)
variable {M L : ℕ} {D : Fin k → ℕ} {Z Y : Fin j → Slot r → ℚ}

def Cover (d r j k M L : ℕ) :=
  ∃ (a q : ℕ → ℕ) (D : Fin k → ℕ) (Z Y : Fin j → Slot r → ℚ),Fits d M L a q D Z Y

lemma threshold (d r j k : ℕ) : ∃ L,∀ M≥ L,¬ Cover d r j k M L := by
  by_contra! h
  unfold Cover at h
  choose M z x y D Z Y w using h
  obtain ⟨u,s,e⟩ := SigmaChord.positions
  have t : Tendsto (M ∘ level) u atTop :=
    tendsto_atTop.2 fun l => (e l).mono fun n v =>
      (le_trans (Nat.le_add_left l (pos n)) v.le).trans (z _)
  have c : Chain u (M ∘ level) advance (sample x) (sample y) d := by
    refine ⟨t,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).left _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).right _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample,read_sample]
      exact (w (level n)).step _ l
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).rem _ l.le
  refine obstruct (D:=fun i n => D (level n) i) (Z:=fun i n => Z (level n) i)
    (Y:=fun i n => Y (level n) i) c s (fun i => .of_forall fun n => (w (level n)).primes i)
    (fun i => .of_forall fun n => (w (level n)).rules i) (fun i n => ?_) (fun i => ?_)
  · simp only [advance,level,Nat.unpair_pair,and_self]
  filter_upwards [e (i+r)] with n l
  rw [read_sample,read_sample]
  exact (w (level n)).shifted (by omega)

end
end SigmaPipe

/-! Uniform finite length for affine rules and denominator primes adapted to every chain. -/

namespace SigmaPipe
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaTone (S hull seq)
open SigmaReed (R U Price Law place)
open SigmaChord (view Chain Slot)
variable {K : Type} [Field K] {I J : Type} {u v : Ultrafilter ℕ} {r d i j k m : ℕ}
variable {N τ a q h P : ℕ → ℕ}
open SigmaChord (source shift sample advance level pos read_sample)
variable {M L : ℕ} {D : Fin k → ℕ} {Z Y : Fin j → Slot r → ℚ}

theorem switching (d r j k : ℕ) :
    ∃ B,∀ M L,Cover d r j k M L → L ≤ B := by
  obtain ⟨t,s⟩ := threshold d r j k
  refine ⟨max t (t^d*(t^d)^2),fun M L h => ?_⟩
  obtain ⟨a,q,D,Z,Y,w⟩ := h
  rcases le_total M t with y|y
  · have m := Nat.pow_le_pow_left y d
    exact (SigmaTone.short_box w.left w.right w.step).trans
      ((Nat.mul_le_mul m (Nat.pow_le_pow_left m 2)).trans (le_max_right _ _))
  rcases le_total L t with z|z
  · exact z.trans (le_max_left _ _)
  exact (s M y ⟨a,q,D,Z,Y,w.cut z⟩).elim

end
end SigmaPipe

#print axioms SigmaReed.integral
#print axioms SigmaReed.compact
#print axioms SigmaReed.uniform_class
#print axioms SigmaPipe.no_echo
#print axioms SigmaPipe.switching
