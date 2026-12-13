import Mathlib

/-! Functions acting by multiplication on a space containing one can distinguish at most its dimension in points. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}

def Acts (W : Submodule ℚ (E → ℚ)) (d : E → ℚ) := ∀ f∈W,d*f∈W

def Separates (W : Submodule ℚ (E → ℚ)) :=
  ∀ i j : E,i≠j → ∃ d,Acts W d ∧ d i≠d j

lemma isolated (one : (1 : E → ℚ)∈W) (s : Separates W)
    (i : E) (T : Finset E) : ∃ f∈W,f i=1 ∧ ∀ j∈T,j≠i → f j=0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one,rfl,by simp⟩
  | @insert j T _ ih =>
    obtain ⟨f,m,h,v⟩ := ih
    by_cases e : i=j
    · refine ⟨f,m,h,?_⟩
      intro k l u
      exact v k ((mem_insert.mp l).resolve_left (fun h => u (h.trans e.symm))) u
    obtain ⟨d,t,ne⟩ := s i j e
    refine ⟨(d i-d j)⁻¹ • (d*f-d j • f),W.smul_mem _
      (W.sub_mem (t f m) (W.smul_mem _ m)),?_,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,h,mul_one]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr ne)
    intro k l u
    rcases mem_insert.mp l with rfl|v'
    · simp
    · simp [v k v' u]

theorem separates_bound [Fintype E] (one : (1 : E → ℚ)∈W) (s : Separates W) :
    Fintype.card E≤ Module.finrank ℚ W := by
  choose f m h v using fun i => isolated one s i univ
  let u : E → W := fun i => ⟨f i,m i⟩
  have li : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]
    intro c z i
    have w := congrArg (fun x : W => x.val i) z
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,u,Submodule.coe_zero,Pi.zero_apply] at w
    rw [sum_eq_single i] at w
    · simpa only [h,mul_one] using w
    · intro j _ e
      rw [v j i (mem_univ _) (Ne.symm e),mul_zero]
    · simp
  exact li.fintype_card_le_finrank

#print axioms isolated
#print axioms separates_bound
end
end SigmaPencil

/-! Restricting a polynomial identity to common solutions makes each certified coordinate act on the chosen space. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}

def Drops (W H : Submodule ℚ (E → ℚ)) (d : E → ℚ) :=
  ∀ f∈W,d*f∈W⊔H

abbrev pull (x : J → E) : (E → ℚ) →ₗ[ℚ] (J → ℚ) := LinearMap.funLeft ℚ ℚ x

lemma Drops.gives {x : J → E} (v : H.map (pull x) ≤ W.map (pull x))
    {d : E → ℚ} (g : Drops W H d) : Acts (W.map (pull x)) (pull x d) := by
  intro f m
  obtain ⟨t,e,rfl⟩ := Submodule.mem_map.mp m
  have w := Submodule.mem_map_of_mem (f:=pull x) (g t e)
  rw [Submodule.map_sup,sup_eq_left.mpr v] at w
  exact w

lemma bound_samples [Fintype J] [Module.Finite ℚ W]
    (one : (1 : E → ℚ)∈W) {x : J → E} (v : H.map (pull x) ≤ W.map (pull x))
    {a b : E → ℚ} (ha : Drops W H a) (hb : Drops W H b)
    (g : Function.Injective fun j => (a (x j),b (x j))) :
    Fintype.card J≤ Module.finrank ℚ W := by
  have u : (1 : J → ℚ)∈W.map (pull x) :=
    Submodule.mem_map_of_mem (f:=pull x) one
  refine (separates_bound u ?_).trans (Submodule.finrank_map_le _ _)
  intro i j h
  by_cases e : a (x i)=a (x j)
  · exact ⟨pull x b,hb.gives v,fun f => h (g (Prod.ext e f))⟩
  exact ⟨pull x a,ha.gives v,e⟩

lemma bound_range {A : Type} (P : E → Prop) (f : E → A)
    (g : ∀ (J : Type) [Fintype J] (x : J → E), (∀ j,P (x j)) →
        Function.Injective (fun j => f (x j)) → Fintype.card J≤ k) :
    ∃ S : Finset A,S.card≤ k ∧ ∀ x,P x → f x∈S := by
  let T := f '' {x | P x}
  have h (U : Finset A) (s : ↑U⊆T) : U.card≤ k := by
    have e (i : U) : ∃ x,P x ∧ f x=i.val := s i.property
    choose x p q using e
    have u := g U x p (by
      intro i j z
      exact Subtype.ext ((q i).symm.trans (z.trans (q j))))
    simpa using u
  have fin : T.Finite := by
    by_contra z
    obtain ⟨U,t,e⟩ := Set.Infinite.exists_subset_card_eq z (k+1)
    have := h U t
    omega
  refine ⟨fin.toFinset,h _ (by rw [fin.coe_toFinset]),fun x p => ?_⟩
  exact fin.mem_toFinset.mpr ⟨x,p,rfl⟩

lemma span_size {I : Type} [Fintype I] (c : I → E → ℚ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range c))≤ Fintype.card I := by
  refine (finrank_span_le_card (Set.range c)).trans ?_
  rw [Set.toFinset_range]
  simpa using card_image_le (f:=c) (s:=univ)

#print axioms Drops.gives
#print axioms bound_samples
#print axioms bound_range
#print axioms span_size
end
end SigmaPencil

/-! The top degree part of each prime-chain transition becomes a quadratic function on solutions. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {Q A : ℕ → E → ℚ}

def lead (Q A : ℕ → E → ℚ) (i : ℕ) :=
  A (i+1)*Q (i+1)^2-A i*Q i^2

def gain (Q A : ℕ → E → ℚ) (i : ℕ) := (Q i+1)*(Q i+A i)

def cubics (Q A : ℕ → E → ℚ) (k : ℕ) :=
  Submodule.span ℚ (Set.range (fun i : Fin k => lead Q A i))

def Sol (Q A : ℕ → E → ℚ) (k : ℕ) (x : E) := ∀ i< k,
  A (i+1) x*Q (i+1) x^2+1=(A i x+1)*(Q i x^2+Q i x+1)

lemma Sol.gain_eq {x : E} (s : Sol Q A k x) {i : ℕ} (hi : i< k) :
    lead Q A i x=gain Q A i x := by
  simp only [lead,gain,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.one_apply]
  linarith only [s i hi]

lemma fold_cubics {x : J → E} (g : ∀ i< k,gain Q A i∈W)
    (s : ∀ j,Sol Q A k (x j)) : (cubics Q A k).map (pull x)≤ W.map (pull x) := by
  rw [cubics,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  have l : pull x (lead Q A i)=pull x (gain Q A i) := by
    funext j
    exact (s j).gain_eq i.isLt
  rw [l]
  exact Submodule.mem_map_of_mem (g i.val i.isLt)

theorem finite_answers [Module.Finite ℚ W] (one : (1 : E → ℚ)∈W)
    (g : ∀ i< k,gain Q A i∈W)
    {a b : E → ℚ} (ha : Drops W (cubics Q A k) a) (hb : Drops W (cubics Q A k) b) :
    ∃ S : Finset (ℚ × ℚ),S.card≤ Module.finrank ℚ W ∧
      ∀ x,Sol Q A k x → (a x,b x)∈S := by
  refine bound_range (Sol Q A k) (fun x => (a x,b x)) ?_
  intro J _ x s v
  exact bound_samples one (fold_cubics g s) ha hb v

lemma drops_span {I : Type} (p : I → E → ℚ) {d : E → ℚ}
    (h : ∀ i,d*p i∈Submodule.span ℚ (Set.range p)⊔H) :
    Drops (Submodule.span ℚ (Set.range p)) H d := by
  let L := LinearMap.mulLeft ℚ d
  have e : Submodule.span ℚ (Set.range p) ≤
      (Submodule.span ℚ (Set.range p)⊔H).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  intro f m
  exact e m

lemma drops_zero : Drops W H 0 := by
  intro f _
  rw [zero_mul]
  exact Submodule.zero_mem _

#print axioms Sol.gain_eq
#print axioms fold_cubics
#print axioms finite_answers
#print axioms drops_span
end
end SigmaPencil

/-! Certifying a product of linear coordinates by a span of cubic functions. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {B C : Type} {D : B → E → ℚ} {L : C → E → ℚ}

def extra (D : B → E → ℚ) : Option B → E → ℚ
  | none => 1
  | some i => D i

def tensor (D : B → E → ℚ) (L : C → E → ℚ) (p : Option B × Option C) :=
  extra D p.1*extra L p.2

def quad (D : B → E → ℚ) (L : C → E → ℚ) :=
  Submodule.span ℚ (Set.range (tensor D L))

lemma quad_mem (i : Option B) (j : Option C) :
    extra D i*extra L j∈quad D L :=
  Submodule.subset_span ⟨(i,j),rfl⟩

lemma quad_one : (1 : E → ℚ)∈quad D L := by
  simpa only [extra,one_mul] using quad_mem (D:=D) (L:=L) none none

lemma quad_left (i : B) : D i∈quad D L := by
  simpa only [extra,mul_one] using quad_mem (D:=D) (L:=L) (some i) none

lemma quad_right (i : C) : L i∈quad D L := by
  simpa only [extra,one_mul] using quad_mem (D:=D) (L:=L) none (some i)

lemma quad_both (i : B) (j : C) : D i*L j∈quad D L :=
  quad_mem (some i) (some j)

lemma quad_gain {p a : E → ℚ} (h : ∃ i,D i=p) (g : ∃ j,L j=p) (z : ∃ j,L j=a) :
    (p+1)*(p+a)∈quad D L := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,t⟩ := g
  obtain ⟨l,rfl⟩ := z
  rw [add_mul,mul_add,one_mul]
  have u := quad_both (D:=D) (L:=L) i j
  rw [t] at u
  exact (quad D L).add_mem ((quad D L).add_mem u (quad_both i l))
    ((quad D L).add_mem (quad_left i) (quad_right l))

lemma quad_drop {d : E → ℚ} (h : ∃ i,D i=d) (g : ∃ j,L j=d)
    (c : ∀ i j,d*D i*L j∈H) : Drops (quad D L) H d := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,t⟩ := g
  apply drops_span
  rintro ⟨_|u,_|v⟩
  · simp only [tensor,extra,mul_one]
    exact Submodule.mem_sup_left (quad_left i)
  · simp only [tensor,extra,one_mul]
    exact Submodule.mem_sup_left (quad_both i v)
  · simp only [tensor,extra,mul_one]
    have m := quad_both (D:=D) (L:=L) u j
    rw [t,mul_comm] at m
    exact Submodule.mem_sup_left m
  · simp only [tensor,extra,←mul_assoc]
    exact Submodule.mem_sup_right (c u v)

lemma quad_bound [Fintype B] [Fintype C] :
    Module.finrank ℚ (quad D L)≤(Fintype.card B+1)*(Fintype.card C+1) := by
  have t := span_size (tensor D L)
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_option] at t
  exact t

#print axioms quad_gain
#print axioms quad_drop
#print axioms quad_bound
end
end SigmaPencil

/-! A test involving only the linear coordinates and homogeneous cubic identities. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {B C : Type} {D : B → E → ℚ} {L : C → E → ℚ}
variable {Q A : ℕ → E → ℚ}

def Test (D : B → E → ℚ) (L : C → E → ℚ)
    (Q A : ℕ → E → ℚ) (k : ℕ) (d : E → ℚ) : Prop :=
  (∃ i,D i=d) ∧ (∃ j,L j=d) ∧ ∀ i j,d*D i*L j∈cubics Q A k

def Includes (D : B → E → ℚ) (L : C → E → ℚ)
    (Q A : ℕ → E → ℚ) (k : ℕ) : Prop :=
  ∀ i< k,(∃ j,D j=Q i) ∧ (∃ j,L j=Q i) ∧ (∃ j,L j=A i)

theorem screen [Fintype B] [Fintype C] (w : Includes D L Q A k)
    {a b : E → ℚ} (s : Test D L Q A k a) (t : Test D L Q A k b) :
    ∃ S : Finset (ℚ × ℚ),S.card≤(Fintype.card B+1)*(Fintype.card C+1) ∧
      ∀ x,Sol Q A k x → (a x,b x)∈S := by
  let _ : Module.Finite ℚ (quad D L) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (tensor D L))
  have g (i : ℕ) (p : i< k) : gain Q A i ∈ quad D L := by
    obtain ⟨e,f,z⟩ := w i p
    exact quad_gain e f z
  obtain ⟨S,h,u⟩ := finite_answers quad_one g (quad_drop s.1 s.2.1 s.2.2)
    (quad_drop t.1 t.2.1 t.2.2)
  exact ⟨S,h.trans quad_bound,u⟩

abbrev Plane (k : ℕ) := Submodule ℚ (Fin k × Bool → ℚ)

def diff (k : ℕ) (q a : ℕ → ℚ) : Fin k × Bool → ℚ := fun j =>
  if j.2 then a (j.1.val+1)-a j.1 else q (j.1.val+1)-q j.1

abbrev Input (V : Plane k) :=
  {x : (ℕ → ℚ) × (ℕ → ℚ) // diff k x.1 x.2∈V}

def base (V : Plane k) (i : ℕ) (x : Input V) := x.val.1 i
def cofactor (V : Plane k) (i : ℕ) (x : Input V) := x.val.2 i
def gap (V : Plane k) (i : Fin k × Bool) (x : Input V) := diff k x.val.1 x.val.2 i

abbrev First (k : ℕ) := Fin k ⊕ (Fin k × Bool)
abbrev Second (k : ℕ) := Fin k ⊕ First k

def first (V : Plane k) : First k → Input V → ℚ
  | .inl i => base V i
  | .inr j => gap V j

def second (V : Plane k) : Second k → Input V → ℚ
  | .inl i => cofactor V i
  | .inr j => first V j

lemma covers (V : Plane k) : Includes (first V) (second V) (base V) (cofactor V) k := by
  intro i hi
  exact ⟨⟨.inl ⟨i,hi⟩,rfl⟩,⟨.inr (.inl ⟨i,hi⟩),rfl⟩,⟨.inl ⟨i,hi⟩,rfl⟩⟩

#print axioms screen
#print axioms covers
end
end SigmaPencil

/-! A constant-size set of signed gap pairs for every dimension satisfying the cubic test. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {V : Plane k} {p : Fin k}

def Pass (V : Plane k) (p : Fin k) :=
  ∀ (b : Bool) (i : First k) (j : Second k),
    gap V (p,b)*first V i*second V j ∈ cubics (base V) (cofactor V) k

lemma Pass.test (h : Pass V p) (b : Bool) :
    Test (first V) (second V) (base V) (cofactor V) k (gap V (p,b)) :=
  ⟨⟨.inr (p,b),rfl⟩,⟨.inr (.inr (p,b)),rfl⟩,h b⟩

def budget (k : ℕ) := (3*k+1)*(4*k+1)

theorem Pass.rational (h : Pass V p) :
    ∃ S : Finset (ℚ × ℚ),S.card≤ budget k ∧
      ∀ q a : ℕ → ℚ,
        (∀ i< k,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
        diff k q a∈V → (q (p.val+1)-q p.val,a (p.val+1)-a p.val)∈S := by
  obtain ⟨S,z,w⟩ := screen (covers V) (h.test false) (h.test true)
  refine ⟨S,?_,?_⟩
  · apply z.trans
    simp only [First,Second,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,budget]
    exact le_of_eq (by ring)
  intro q a t m
  exact w ⟨(q,a),m⟩ t

def delta (k : ℕ) (q a : ℕ → ℕ) : Fin k × Bool → ℚ := fun j =>
  ((if j.2 then (a (j.1.val+1):ℤ)-a j.1 else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)

def step (q a : ℕ → ℕ) (i : ℕ) := ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)

lemma diff_delta (k : ℕ) (q a : ℕ → ℕ) :
    diff k (fun i => (q i:ℚ)) (fun i => (a i:ℚ))=delta k q a := by
  funext i
  rcases i with ⟨i,_|_⟩ <;> simp [diff,delta]

theorem Pass.integer (h : Pass V p) :
    ∃ S : Finset (ℤ × ℤ),S.card≤ budget k ∧
      ∀ q a : ℕ → ℕ,
        (∀ i< k,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
        delta k q a∈V → step q a p.val∈S := by
  obtain ⟨S,z,w⟩ := h.rational
  let f : ℚ × ℚ → ℤ × ℤ := fun x => (⌊x.1⌋,⌊x.2⌋)
  refine ⟨S.image f,card_image_le.trans z,?_⟩
  intro q a t m
  rw [←diff_delta] at m
  have u := w _ _ (fun i hi => by exact_mod_cast t i hi) m
  refine mem_image.mpr ⟨_,u,?_⟩
  simp only [f,step,←Int.cast_natCast (R:=ℚ),←Int.cast_sub,Int.floor_intCast]

theorem Pass.hit (h : Pass V p) {d : ℕ} (dp : 0< d) (hn : budget k^(d+1)≤ n) :
    ∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ n^d ∧
      ∀ q a : ℕ → ℕ,
      (∀ i< k+1,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      delta k q a∈V → ∃ i< k, step q a i∈S := by
  obtain ⟨S,t,g⟩ := h.integer
  exact ⟨S,(Nat.pow_le_pow_left t _).trans (hn.trans (Nat.le_self_pow dp.ne' _)),
    fun q a u m => ⟨p,p.isLt,g q a (fun i h' => u i (by omega)) m⟩⟩

#print axioms Pass.rational
#print axioms Pass.integer
#print axioms Pass.hit
end
end SigmaPencil

/-! One-dimensional signed difference vectors are governed by five functions of the cumulative changes. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {Q A : ℕ → E → ℚ} {u v : ℕ → ℚ} {t : E → ℚ}

def Full (k : ℕ) (u v : ℕ → ℚ) :=
  ∀ a b c d e : ℚ,
  (∀ i≤ k,a*u i+b*v i+c*u i^2+d*u i*v i+e*u i^2*v i=0) →
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0

structure Param (k : ℕ) (Q A : ℕ → E → ℚ) (u v : ℕ → ℚ) (t : E → ℚ) : Prop where
  q : ∀ i≤ k,Q i=Q 0+u i • t
  a : ∀ i≤ k,A i=A 0+v i • t

lemma telescope {i : ℕ} (hi : i≤ k) :
    A i*Q i^2-A 0*Q 0^2 ∈ cubics Q A k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : lead Q A i∈cubics Q A k :=
      Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    have r := (cubics Q A k).add_mem h (ih (by omega))
    rwa [lead,sub_add_sub_cancel] at r

lemma Param.expand (w : Param k Q A u v t) {i : ℕ} (hi : i≤ k) :
    A i*Q i^2-A 0*Q 0^2 =
      (2*u i) • (A 0*Q 0*t)+v i • (Q 0^2*t)+u i^2 • (A 0*t^2)+
        (2*u i*v i) • (Q 0*t^2)+(u i^2*v i) • t^3 := by
  rw [w.q i hi,w.a i hi]
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,Pi.pow_apply]
  ring

lemma Param.kill (w : Param k Q A u v t) (p : Full k u v)
    (f : (E → ℚ) →ₗ[ℚ] ℚ) (z : cubics Q A k≤ f.ker) :
    f (A 0*Q 0*t)=0 ∧ f (Q 0^2*t)=0 ∧ f (A 0*t^2)=0 ∧
      f (Q 0*t^2)=0 ∧ f (t^3)=0 := by
  have h := p (2*f (A 0*Q 0*t)) (f (Q 0^2*t)) (f (A 0*t^2))
    (2*f (Q 0*t^2)) (f (t^3)) (by
      intro i hi
      have h := LinearMap.mem_ker.mp (z (telescope hi))
      rw [w.expand hi] at h
      simp only [map_add,map_smul,smul_eq_mul] at h
      linarith only [h])
  simpa using h

lemma Param.spans (w : Param k Q A u v t) (p : Full k u v) :
    A 0*Q 0*t∈cubics Q A k ∧ Q 0^2*t∈cubics Q A k ∧
    A 0*t^2∈cubics Q A k ∧ Q 0*t^2∈cubics Q A k ∧ t^3∈cubics Q A k := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    by_contra h
    obtain ⟨f,n,z⟩ := Submodule.exists_le_ker_of_notMem h
    have m := w.kill p f z
    tauto

#print axioms telescope
#print axioms Param.expand
#print axioms Param.kill
#print axioms Param.spans
end
end SigmaPencil

/-! A nine-element list for the scalar parameter of a line with independent time profiles. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {Q A : ℕ → E → ℚ} {u v : ℕ → ℚ} {t : E → ℚ}

def terms (x y t : E → ℚ) : Fin 9 → E → ℚ :=
  ![1,t,x,y,t^2,x*t,y*t,x^2,y*x]

def small (x y t : E → ℚ) := Submodule.span ℚ (Set.range (terms x y t))

lemma inside (x y t : E → ℚ) (i : Fin 9) : terms x y t i ∈ small x y t :=
  Submodule.subset_span (Set.mem_range_self _)

lemma Param.reduce (w : Param k Q A u v t) (p : Full k u v) :
    Drops (small (Q 0) (A 0) t) (cubics Q A k) t := by
  obtain ⟨m,n,s,r,h⟩ := w.spans p
  apply drops_span
  have j := inside (Q 0) (A 0) t
  intro i
  fin_cases i
  · change t*1∈_
    rw [mul_one]
    exact Submodule.mem_sup_left (j 1)
  · change t*t∈_
    rw [←sq]
    exact Submodule.mem_sup_left (j 4)
  · change t*Q 0∈_
    rw [mul_comm]
    exact Submodule.mem_sup_left (j 5)
  · change t*A 0∈_
    rw [mul_comm]
    exact Submodule.mem_sup_left (j 6)
  · change t*t^2∈_
    rw [mul_comm,←pow_succ]
    exact Submodule.mem_sup_right h
  · change t*(Q 0*t)∈_
    rw [mul_left_comm,←sq]
    exact Submodule.mem_sup_right r
  · change t*(A 0*t)∈_
    rw [mul_left_comm,←sq]
    exact Submodule.mem_sup_right s
  · change t*Q 0^2∈_
    rw [mul_comm]
    exact Submodule.mem_sup_right n
  · change t*(A 0*Q 0)∈_
    rw [mul_comm]
    exact Submodule.mem_sup_right m

lemma Param.gains (w : Param k Q A u v t) (i : ℕ) (p : i< k) :
    gain Q A i∈small (Q 0) (A 0) t := by
  let x := Q 0
  let y := A 0
  let W := small x y t
  have e : gain Q A i=x^2+y*x+(2*u i+v i) • (x*t)+u i • (y*t)+
      (u i*(u i+v i)) • t^2+x+y+(u i+v i) • t := by
    rw [gain,w.q i p.le,w.a i p.le]
    funext j
    simp only [x,y,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    ring
  rw [e]
  have m := inside x y t
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
    (m 7) (m 8)) (W.smul_mem _ (m 5))) (W.smul_mem _ (m 6))) (W.smul_mem _ (m 4)))
    (m 2)) (m 3)) (W.smul_mem _ (m 1))

theorem Param.nine (w : Param k Q A u v t) (p : Full k u v) :
    ∃ S : Finset ℚ, S.card≤9 ∧ ∀ x,Sol Q A k x → t x∈S := by
  let _ : Module.Finite ℚ (small (Q 0) (A 0) t) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (terms (Q 0) (A 0) t))
  have one : (1 : E → ℚ)∈small (Q 0) (A 0) t := inside (Q 0) (A 0) t 0
  obtain ⟨S,d,v⟩ := finite_answers one w.gains (w.reduce p) (w.reduce p)
  have b := span_size (terms (Q 0) (A 0) t)
  rw [Fintype.card_fin] at b
  exact ⟨S.image Prod.fst,card_image_le.trans (d.trans b),
    fun x h => mem_image.mpr ⟨_,v x h,rfl⟩⟩

#print axioms Param.reduce
#print axioms Param.gains
#print axioms Param.nine
end
end SigmaPencil

/-! Application to a fixed line of gap vectors with no constraints on the two initial values. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {Q A : ℕ → E → ℚ} {u v : ℕ → ℚ} {t : E → ℚ}

abbrev Point := ℚ × ℚ × ℚ

def left (u : ℕ → ℚ) (i : ℕ) (x : Point) := x.2.1 + u i*x.1
def right (v : ℕ → ℚ) (i : ℕ) (x : Point) := x.2.2 + v i*x.1

def Fits (k : ℕ) (u v : ℕ → ℚ) (w : ℚ) :=
  ∃ q a : ℕ → ℚ, (∀ i≤ k,q i=q 0+u i*w ∧ a i=a 0+v i*w) ∧
    (∀ i< k,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))

theorem nine (h : Full k u v) (zu : u 0=0) (zv : v 0=0) :
    ∃ S : Finset ℚ,S.card≤9 ∧ ∀ w,Fits k u v w → w∈S := by
  have m : Param k (left u) (right v) u v Prod.fst := by
    constructor
    · intro i _
      funext x
      simp [left,zu]
    · intro i _
      funext x
      simp [right,zv]
  obtain ⟨S,p,r⟩ := m.nine h
  refine ⟨S,p,?_⟩
  rintro w ⟨q,a,f,g⟩
  refine r (w,q 0,a 0) ?_
  intro i z
  change (a 0+v (i+1)*w)*(q 0+u (i+1)*w)^2+1=
    (a 0+v i*w+1)*((q 0+u i*w)^2+(q 0+u i*w)+1)
  rw [←(f (i+1) z).1,←(f (i+1) z).2,←(f i z.le).1,←(f i z.le).2]
  exact g i z

lemma rank_defect {J : Type} [Fintype J] (m : 9< Fintype.card J)
    (w : J → ℚ) (d : Function.Injective w) (zu : u 0=0) (zv : v 0=0)
    (h : ∀ j,Fits k u v (w j)) :
    ∃ a b c d e : ℚ, (∀ i≤ k,a*u i+b*v i+c*u i^2+d*u i*v i+e*u i^2*v i=0) ∧
      ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) := by
  have t : ¬Full k u v := by
    intro z
    obtain ⟨S,p,g⟩ := nine z zu zv
    have l : univ.image w⊆S := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact g _ (h j)
    have sz := (card_le_card l).trans p
    rw [card_image_of_injective _ d,card_univ] at sz
    exact m.not_ge sz
  unfold Full at t
  simp only [not_forall] at t
  obtain ⟨a,b,c,p,e,j,l⟩ := t
  exact ⟨a,b,c,p,e,j,l⟩

#print axioms nine
#print axioms rank_defect
end
end SigmaPencil
