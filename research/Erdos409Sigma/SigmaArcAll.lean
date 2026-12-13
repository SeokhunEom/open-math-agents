import Mathlib

/-! Reduce each column by the monic product of its evaluation points, even when some points repeat. The Vandermonde determinant records all common prime factors. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
def weight (n : ℕ) := n*(n-1)/2

lemma reduce (hn : 0< n) (t : Fin n → ℤ) (F : ℤ[X]) :
    ∃ G : ℤ[X],G.natDegree< n ∧ ∀ i, G.eval (t i)=F.eval (t i) := by
  let H := ∏ i, (X-C (t i))
  have m : H.Monic := monic_prod_X_sub_C _ _
  have d : H.degree=n := by
    rw [degree_eq_natDegree m.ne_zero]
    unfold H
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  refine ⟨F %ₘ H,?_,fun i => ?_⟩
  · have b := degree_modByMonic_lt F m
    rw [d] at b
    by_cases z : F %ₘ H=0
    · simpa [z] using hn
    exact (natDegree_lt_iff_degree_lt z).mpr b
  have z : H.eval (t i)=0 := by
    unfold H
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have e := congrArg (eval (t i)) (modByMonic_add_div F H)
  simpa [z] using e

lemma van (t : Fin n → ℤ) (h : ∀ i,(p:ℤ)∣t i) :
    (p:ℤ)^(weight n)∣(vandermonde t).det := by
  choose u e using h
  have k : vandermonde t=Matrix.of
      (fun i j : Fin n => (p:ℤ)^j.val * vandermonde u i j) := by
    ext i j
    simp [vandermonde_apply,e,mul_pow]
  rw [k,det_mul_row,Finset.prod_pow_eq_pow_sum]
  have z : (∑ i : Fin n,i.val)=weight n :=
    (Fin.sum_univ_eq_sum_range id n).trans (sum_range_id n)
  rw [z]
  exact dvd_mul_right _ _

lemma evaluation (hn : 0< n) (t : Fin n → ℤ) (h : ∀ i,(p:ℤ)∣t i) (F : Fin n → ℤ[X]) :
    (p:ℤ)^(weight n)∣(Matrix.of fun i j => (F j).eval (t i)).det := by
  choose G d e using fun j => reduce hn t (F j)
  let A := Matrix.of fun i j : Fin n => (G j).coeff i.val
  have k : (Matrix.of fun i j => (F j).eval (t i))=vandermonde t*A := by
    ext i j
    rw [of_apply,←e j i,eval_eq_sum_range' (d j),←Fin.sum_univ_eq_sum_range,mul_apply]
    apply sum_congr rfl
    intro l _
    simp [A,vandermonde_apply,mul_comm]
  rw [k,det_mul]
  exact dvd_mul_of_dvd_left (van t h) _

#print axioms reduce
#print axioms van
#print axioms evaluation
end
end SigmaArc

/-! A single residue class on a polynomial graph gives a large prime power in every evaluation determinant, even if the graph is only known modulo that power. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
lemma transfer {d : ℕ} {A B : Matrix ι ι ℤ}
    (e : ∀ i j,(d:ℤ)∣A i j-B i j) (w : (d:ℤ)∣B.det) : (d:ℤ)∣A.det := by
  let f := Int.castRingHom (ZMod d)
  have m : f.mapMatrix A=f.mapMatrix B := by
    ext i j
    change (A i j : ZMod d)=B i j
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (e i j)
    rwa [Int.cast_sub,sub_eq_zero] at q
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change f A.det=0
  rw [f.map_det,m,←f.map_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w

theorem local_det (hn : 0< Fintype.card ι) (M : Matrix ι ι ℤ)
    (t : ι → ℤ) (r : ℤ) (F : ι → ℤ[X]) (h : ∀ i,(p:ℤ)∣t i-r)
    (e : ∀ i j,(p:ℤ)^(weight (Fintype.card ι))∣M i j-(F j).eval (t i)) :
    (p:ℤ)^(weight (Fintype.card ι))∣M.det := by
  let A : Matrix ι ι ℤ := Matrix.of fun i j => (F j).eval (t i)
  have w : (p:ℤ)^(weight (Fintype.card ι))∣A.det := by
    let f := (Fintype.equivFin ι).symm
    have z := evaluation hn (fun i => t (f i)-r) (fun i => h (f i))
      (fun j => (F (f j)).comp (X+C r))
    have y : (Matrix.of fun i j =>
        ((F (f j)).comp (X+C r)).eval (t (f i)-r))=A.submatrix f f := by
      ext i j
      simp [A,eval_comp]
    rw [y,det_submatrix_equiv_self] at z
    exact z
  rw [←Nat.cast_pow] at e w ⊢
  exact transfer e w

#print axioms transfer
#print axioms local_det
end
end SigmaArc

/-! The real absolute value of a determinant is controlled by the product of individual column bounds, with the factorial accounting for permutations. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

lemma compare_products {α R : Type} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {s : Finset α} {f g : α → R}
    (u : ∀ i∈s,0≤ f i) (v : ∀ i∈s,f i≤ g i) :
    ∏ i∈s,f i≤ ∏ i∈s,g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h e =>
    rw [prod_insert h,prod_insert h]
    have a := u i (mem_insert_self ..)
    have b := v i (mem_insert_self ..)
    have k : ∀ j∈s,0≤ f j := fun _ t => u _ (mem_insert_of_mem t)
    exact mul_le_mul b (e k (fun _ t => v _ (mem_insert_of_mem t)))
      (Finset.prod_nonneg k) (a.trans b)

#print axioms compare_products

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
lemma arch {B : ℕ} (M : Matrix ι ι ℤ) (w : ι → ℕ)
    (h : ∀ i j, |M i j|≤(B:ℤ)^w j) :
    |M.det|≤((Fintype.card ι).factorial:ℤ)*(B:ℤ)^(∑ j,w j) := by
  have z (s : Equiv.Perm ι) : |((s.sign:ℤˣ):ℤ)|=1 := by
    rcases Int.units_eq_one_or s.sign with e|e <;> simp [e]
  rw [det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  have m : ∑ _s : Equiv.Perm ι, (B:ℤ)^(∑ j,w j) =
      ((Fintype.card ι).factorial:ℤ)*(B:ℤ)^(∑ j,w j) := by simp [Fintype.card_perm]
  rw [←m]
  apply sum_le_sum
  intro s _
  rw [abs_mul,Int.cast_id,z,one_mul,abs_prod,←Finset.prod_pow_eq_pow_sum]
  exact compare_products (fun _ _ => abs_nonneg _) (fun j _ => h (s j) j)

theorem force {B : ℕ} (M : Matrix ι ι ℤ) (w : ι → ℕ)
    (h : ∀ i j, |M i j|≤(B:ℤ)^w j) (hb : 1< B)
    (c : (Fintype.card ι).factorial< B) (s : B^22≤ p)
    (v : (∑ j,w j)<22*weight (Fintype.card ι))
    (e : (p:ℤ)^(weight (Fintype.card ι))∣M.det) : M.det=0 := by
  by_contra n
  have b : 1<(B:ℤ) := by omega
  have q : |M.det|<(p:ℤ)^(weight (Fintype.card ι)) := by
    calc
      _ ≤ _ := arch M w h
      _ < (B:ℤ)*(B:ℤ)^(∑ j,w j) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast c) (by positivity)
      _ = (B:ℤ)^((∑ j,w j)+1) := (pow_succ' _ _).symm
      _ ≤ (B:ℤ)^(22*weight (Fintype.card ι)) := pow_le_pow_right₀ b.le v
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast s) _
  have d := Int.le_of_dvd (abs_pos.mpr n) ((dvd_abs _ _).mpr e)
  exact q.not_ge d

#print axioms arch
#print axioms force
end
end SigmaArc

/-! A coordinate on a common residue class is tracked to arbitrary fixed precision by a polynomial in the local parameter. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
def Trace (p : ℕ) (t x : α → ℤ) : Prop :=
  ∀ n : ℕ, ∃ F : ℤ[X],∀ i,(F.eval (t i)) ≡ x i [ZMOD (p:ℤ)^n]

namespace Trace

lemma param (p : ℕ) (t : α → ℤ) : Trace p t t :=
  fun _ => ⟨X,by intro;rw [eval_X]⟩

lemma const (p : ℕ) (t : α → ℤ) (c : ℤ) : Trace p t (fun _ => c) :=
  fun _ => ⟨C c,by intro;rw [eval_C]⟩

lemma add (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i+y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F+G,fun i => by rw [eval_add];exact (h i).add (k i)⟩

lemma sub (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i-y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F-G,fun i => by rw [eval_sub];exact (h i).sub (k i)⟩

lemma mul (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i*y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F*G,fun i => by rw [eval_mul];exact (h i).mul (k i)⟩

lemma power (a : Trace p t x) (m : ℕ) : Trace p t (fun i => x i^m) := by
  intro n
  obtain ⟨F,h⟩ := a n
  exact ⟨F^m,fun i => by rw [eval_pow];exact (h i).pow m⟩

lemma pull {β : Type} (a : Trace p t x) (f : β → α) :
    Trace p (t ∘ f) (x ∘ f) := by
  intro n
  obtain ⟨F,h⟩ := a n
  exact ⟨F,fun i => h (f i)⟩

end Trace

#print axioms Trace.param
#print axioms Trace.const
#print axioms Trace.add
#print axioms Trace.sub
#print axioms Trace.mul
#print axioms Trace.power
#print axioms Trace.pull
end
end SigmaArc

/-! Rectangular monomial sets, with their exact weight and the divisibility of every square minor. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
abbrev Slots (n m : ℕ) := Fin n × Fin m

def cost (u v : ℕ) (j : Slots n m) : ℕ := u*j.1.val+v*j.2.val

lemma cost_sum (u v n m : ℕ) :
    (∑ j : Slots n m,cost u v j)=u*m*weight n+v*n*weight m := by
  have w (k : ℕ) : (∑ i : Fin k,i.val)=weight k :=
    (Fin.sum_univ_eq_sum_range id k).trans (sum_range_id k)
  rw [Fintype.sum_prod_type]
  simp only [cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,←Finset.mul_sum,w]
  ring

def sample (x y : α → ℤ) (f : Slots n m → α) : Matrix (Slots n m) (Slots n m) ℤ :=
  Matrix.of fun i j => x (f i)^j.1.val*y (f i)^j.2.val

lemma sample_dvd {r : ℤ} (a : Trace p t x) (b : Trace p t y)
    (c : ∀ i,(p:ℤ)∣t i-r) (h : 0< n*m) (f : Slots n m → α) :
    (p:ℤ)^(weight (Fintype.card (Slots n m)))∣(sample x y f).det := by
  let l := weight (Fintype.card (Slots n m))
  have g (j : Slots n m) := ((a.power j.1.val).mul (b.power j.2.val)) l
  choose F w using g
  refine local_det (by simpa [Slots] using h) _ (t ∘ f) r F (fun i => c (f i)) ?_
  exact fun i j => (w j (f i)).dvd

lemma sample_le {u v : ℕ} (a : ∀ i,|x i|≤(B:ℤ)^u)
    (b : ∀ i,|y i|≤(B:ℤ)^v) (f : Slots n m → α) (i j : Slots n m) :
    |sample x y f i j|≤(B:ℤ)^(cost u v j) := by
  unfold sample cost
  rw [of_apply,abs_mul,abs_pow,abs_pow,pow_add,pow_mul,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (a (f i)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (b (f i)) _) (by positivity) (by positivity)

#print axioms cost_sum
#print axioms sample_dvd
#print axioms sample_le
end
end SigmaArc

/-! Two column widths for the quintic box. The hypotheses permit parameters of cubic height and the inequalities have slack after the factorial cost. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
def Vanish (n m : ℕ) (x y : α → ℤ) : Prop :=
  ∀ f : Slots n m → α,(sample x y f).det=0

structure Patch (B p : ℕ) (t : α → ℤ) : Prop where
  large : 1< B
  fact : Nat.factorial 120< B
  size : B^22≤ p
  same : ∃ r : ℤ,∀ i,(p:ℤ)∣t i-r

lemma Patch.test (s : Patch B p t) (a : Trace p t x) (b : Trace p t y)
    {u v : ℕ} (w : ∀ i,|x i|≤(B:ℤ)^u) (z : ∀ i,|y i|≤(B:ℤ)^v)
    (pos : 0< n*m) (lim : n*m≤120) (coeff : u*m*weight n+v*n*weight m<22*weight (n*m)) :
    Vanish n m x y := by
  intro f
  obtain ⟨_,k⟩ := s.same
  have d : Fintype.card (Slots n m)=n*m := by simp [Slots]
  refine force _ _ (sample_le w z f) s.large ?_ s.size ?_ (sample_dvd a b k pos f)
  · rw [d]
    exact (Nat.factorial_le lim).trans_lt s.fact
  rw [d,cost_sum]
  exact coeff

theorem Patch.small (s : Patch B p t) (a : Trace p t x) (b : Trace p t y)
    (w : ∀ i,|x i|≤(B:ℤ)^42) (z : ∀ i,|y i|≤(B:ℤ)^75) :
    Vanish 40 2 x y :=
  s.test a b w z (by decide) (by decide) (by decide)

theorem Patch.base (s : Patch B p t) (a : Trace p t x) (b : Trace p t y)
    (w : ∀ i,|x i|≤(B:ℤ)^50) (z : ∀ i,|y i|≤(B:ℤ)^75) :
    Vanish 40 3 x y :=
  s.test a b w z (by decide) (by decide) (by decide)

#print axioms Patch.test
#print axioms Patch.small
#print axioms Patch.base
end
end SigmaArc

/-! Choose at most one row per column to span the entire row space. Padding allows a square determinant even at smaller rank. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [Field E]
omit [DecidableEq ι] in
lemma rows [Fintype α] [Nonempty α] (M : α → ι → E) :
    ∃ f : ι → α, ∀ a : α, ∃ c : ι → E, ∀ j, ∑ i,c i*M (f i) j=M a j := by
  obtain ⟨κ,g,inj,h,lin⟩ := exists_linearIndependent' E M
  let _ := Fintype.ofInjective g inj
  have b : Fintype.card κ≤ Fintype.card ι := by
    simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le b
  let f := Function.extend u g (fun _ => Classical.arbitrary α)
  refine ⟨f,fun a => ?_⟩
  have e : M a∈Submodule.span E (Set.range (M ∘ f)) := by
    have sub : Set.range (M ∘ g)⊆Set.range (M ∘ f) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨u i,by simp [f,u.injective.extend_apply]⟩
    apply Submodule.span_mono sub
    rw [h]
    exact Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨c,k⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp e
  exact ⟨c,fun j => by simpa [Finset.sum_apply] using congrFun k j⟩

theorem descend (K : Subfield E) (M : Matrix ι ι E)
    (m : ∀ i j,M i j∈K) (d : M.det=0) (w c : ι → E)
    (e : ∀ j,∑ i,c i*M i j=w j) :
    ∃ v : ι → K,v≠0 ∧ ∑ j,w j*(v j:E)=0 := by
  let L : Matrix ι ι K := Matrix.of fun i j => ⟨M i j,m i j⟩
  have z : L.det=0 := by
    apply K.subtype.injective
    rw [map_zero,RingHom.map_det]
    exact d
  obtain ⟨v,h,p⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  refine ⟨v,h,?_⟩
  simp_rw [←e,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro i _
  rw [←Finset.mul_sum]
  have y : ∑ j,L i j*v j=0 := congrFun p i
  have r := congrArg K.subtype y
  rw [map_sum,map_zero] at r
  exact mul_eq_zero_of_right _ r

#print axioms rows
#print axioms descend
end
end SigmaArc

/-! A field of constants in a domain where every factor of a nonzero constant is constant. Algebraic coordinates in the domain must already be constants. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {E : Type} [Field E] {K : Subfield E} {J : Subring E} {x y z : E}
structure Closed (K : Subfield E) (J : Subring E) : Prop where
  inc : ∀ {x : E}, x∈K → x∈J
  factor : ∀ {x y : E}, x∈J → y∈J → x*y≠0 → x*y∈K → x∈K

lemma Closed.eval (s : Closed K J) (u : x∈J) (P : K[X]) : aeval x P∈J := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact s.inc a.property
  | add p q i j =>
    rw [map_add]
    exact J.add_mem i j
  | monomial n a _ =>
    rw [map_mul,aeval_C,map_pow,aeval_X]
    exact J.mul_mem (s.inc a.property) (J.pow_mem u _)

lemma Closed.trans (s : Closed K J) (u : x∈J) (n : x∉K) : Transcendental K x := by
  intro h
  have nz : x≠0 := by intro e;exact n (e.symm ▸ K.zero_mem)
  let P := minpoly K x
  have nc : P.coeff 0≠0 := minpoly.coeff_zero_ne_zero h.isIntegral nz
  have e : x*aeval x P.divX= -((P.coeff 0):E) := by
    have p := congrArg (aeval x) P.X_mul_divX_add
    rw [map_add,map_mul,aeval_X,aeval_C,
      show aeval x P=0 from minpoly.aeval K x] at p
    exact eq_neg_of_add_eq_zero_left p
  apply n (s.factor u (s.eval u P.divX) _ _)
  · rw [e,neg_ne_zero]
    exact Subtype.coe_ne_coe.mpr nc
  rw [e]
  exact K.neg_mem (P.coeff 0).property

#print axioms Closed.eval
#print axioms Closed.trans
end
end SigmaArc

/-! A rational function of a nonconstant integral coordinate with integral value is polynomial. The coprime numerator and denominator make the denominator a unit. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] {K : Subfield E} {J : Subring E} {x y z : E}
def Graph (K : Subfield E) (x y : E) : Prop := ∃ P : K[X],aeval x P=y

lemma Closed.polynomial (s : Closed K J) (u : x∈J) (n : x∉K) (v : y∈J)
    (e : y∈K⟮x⟯) : Graph K x y := by
  have t := s.trans u n
  obtain ⟨f,hf⟩ := (RatFunc.algEquivOfTranscendental x t).surjective ⟨y,e⟩
  have r : aeval x f.num/aeval x f.denom=y :=
    (RatFunc.algEquivOfTranscendental_apply x t f).symm.trans (congrArg Subtype.val hf)
  have z : aeval x f.denom≠0 := fun g =>
    f.denom_ne_zero (transcendental_iff.mp t f.denom g)
  have hz := (div_eq_iff z).mp r
  obtain ⟨a,b,h⟩ := f.isCoprime_num_denom
  have k : aeval x f.denom*(aeval x a*y+aeval x b)=1 := by
    have q := congrArg (aeval x) h
    rw [map_add,map_mul,map_mul,map_one,hz] at q
    linear_combination q
  have m : aeval x f.denom∈K := s.factor (s.eval u f.denom)
    (J.add_mem (J.mul_mem (s.eval u a) v) (s.eval u b))
    (by rw [k];exact one_ne_zero) (by rw [k];exact K.one_mem)
  let d : K := ⟨_,m⟩
  refine ⟨f.num*C (d⁻¹),?_⟩
  rw [map_mul,aeval_C,map_inv₀]
  exact (div_eq_mul_inv _ _).symm.trans r

lemma Closed.linear (s : Closed K J) (u : x∈J) (n : x∉K) (v : y∈J)
    {P Q : K[X]} (h : aeval x P+aeval x Q*y=0) (ne : P≠0 ∨ Q≠0) :
    Graph K x y := by
  have z : aeval x Q≠0 := by
    intro q
    rw [q,zero_mul,add_zero] at h
    have t := transcendental_iff.mp (s.trans u n)
    exact ne.elim (fun a => a (t P h)) (fun b => b (t Q q))
  apply s.polynomial u n v
  rw [show y= -(aeval x P)/aeval x Q by
    apply (eq_div_iff z).mpr
    linear_combination h]
  exact (K⟮x⟯).div_mem ((K⟮x⟯).neg_mem
    (IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ (p:=P) x)))
    (IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ (p:=Q) x))

#print axioms Closed.polynomial
#print axioms Closed.linear
end
end SigmaArc

/-! Collect a nonzero dependence in rectangular monomials as a polynomial in the second variable of controlled degree. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] {K : Subfield E} {J : Subring E} {x y z : E}
variable {n m : ℕ}
def Band (K : Subfield E) (m : ℕ) (x y : E) : Prop :=
  ∃ F : Fin m → K[X], F≠0 ∧ ∑ j,aeval x (F j)*y^j.val=0

def rowPoly (v : Slots n m → K) (j : Fin m) : K[X] :=
  ∑ i : Fin n, C (v (i,j))*X^i.val

lemma read_row (v : Slots n m → K) (i : Fin n) (j : Fin m) :
    (rowPoly v j).coeff i.val=v (i,j) := by
  unfold rowPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Fin.val_inj]
  simp

lemma band_of_kernel (v : Slots n m → K) (ne : v≠0)
    (e : ∑ j,x^j.1.val*y^j.2.val*(v j:E)=0) : Band K m x y := by
  refine ⟨rowPoly v,?_,?_⟩
  · intro h
    apply ne
    funext j
    obtain ⟨i,k⟩ := j
    rw [←read_row v i k,h]
    simp
  rw [←e,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro j _
  unfold rowPoly
  rw [map_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [map_mul,aeval_C,map_pow,aeval_X]
  change (v (i,j):E)*x^i.val*y^j.val=x^i.val*y^j.val*(v (i,j):E)
  ring

lemma Band.linear (p : Band K 2 x y) (s : Closed K J) (u : x∈J) (n : x∉K)
    (v : y∈J) : Graph K x y := by
  obtain ⟨F,h,e⟩ := p
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] at e
  apply s.linear u n v e
  by_contra! q
  apply h
  funext j
  fin_cases j
  · exact q.1
  exact q.2

#print axioms read_row
#print axioms band_of_kernel
#print axioms Band.linear
end
end SigmaArc

/-! After substituting a polynomial of degree at least m, the m possible degree classes are disjoint. This makes a dependence impossible. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] {K : Subfield E} {J : Subring E} {x y z : E}
variable {n m : ℕ}
lemma disjoint_degrees {k : Type} [Field k] (P : k[X]) (F : Fin m → k[X])
    (ne : F≠0) (b : m≤ P.natDegree) :
    (∑ j,(F j).comp P*X^j.val)≠0 := by
  let f (j : Fin m) := (F j).comp P*X^j.val
  have mod (j : Fin m) (n : f j≠0) : (f j).natDegree%P.natDegree=j.val := by
    have a : (F j).comp P≠0 := left_ne_zero_of_mul n
    rw [show f j=(F j).comp P*X^j.val from rfl,natDegree_mul a
      (pow_ne_zero _ X_ne_zero),natDegree_comp,natDegree_X_pow,
      mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (j.isLt.trans_le b)]
  have h : {i | i ∈ (univ : Finset (Fin m)) ∧ f i≠0}.Pairwise
      (Function.onFun Ne (degree ∘ f)) := by
    intro i hi j hj n e
    have eq : (f i).degree=(f j).degree := e
    have a : (f i).natDegree=(f j).natDegree := by
      rw [degree_eq_natDegree hi.2,degree_eq_natDegree hj.2] at eq
      exact_mod_cast eq
    exact n (Fin.ext (by rw [←mod i hi.2,←mod j hj.2,a]))
  intro z
  have d := degree_sum_eq_of_disjoint f univ h
  rw [show ∑ i,f i=0 from z,degree_zero] at d
  have v := (Finset.sup_eq_bot_iff _ _).mp d.symm
  apply ne
  funext i
  have q := degree_eq_bot.mp (v i (mem_univ i))
  have g := (mul_eq_zero.mp (show (F i).comp P*X^i.val=0 from q)).resolve_right
    (pow_ne_zero _ X_ne_zero)
  rcases comp_eq_zero_iff.mp g with e|⟨_,e⟩
  · exact e
  have y : P.natDegree=0 := natDegree_eq_zero.mpr ⟨_,e.symm⟩
  exact ((i.isLt.trans_le b).not_ge (by omega)).elim

lemma Band.degree (b : Band K m y x) (t : Transcendental K x)
    (P : K[X]) (e : aeval x P=y) : P.natDegree< m := by
  obtain ⟨F,h,u⟩ := b
  by_contra! g
  apply disjoint_degrees P F h g
  apply transcendental_iff.mp t
  simp only [map_sum,map_mul,aeval_comp,e,map_pow,aeval_X]
  exact u

#print axioms disjoint_degrees
#print axioms Band.degree
end
end SigmaArc

/-! Polynomials of degree one may be used as affine coordinates. A nonconstant affine expression preserves the degree of the coordinate. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] {x y a b t : E[X]} {u v z : E}
def LinearIn (x t : E[X]) : Prop := ∃ u v : E,x=C u*t+C v

lemma LinearIn.alt (e : LinearIn x t) : x.natDegree=0 ∨ x.natDegree=t.natDegree := by
  obtain ⟨u,v,h⟩ := e
  rw [h,natDegree_add_C]
  by_cases n : u=0
  · left
    simp [n]
  right
  exact natDegree_C_mul n

lemma LinearIn.le (e : LinearIn x t) : x.natDegree≤ t.natDegree := by
  rcases e.alt with h|h <;> omega

lemma affine_zero (hx : 0< x.natDegree) (e : C u*x+C v=0) : u=0 ∧ v=0 := by
  have a : u=0 := by
    by_contra z
    have f := congrArg natDegree e
    rw [natDegree_zero,natDegree_add_C,natDegree_C_mul z] at f
    omega
  exact ⟨a,by simpa [a] using e⟩

lemma slope_ne (h : x.natDegree=1) : x.coeff 1≠0 := by
  intro e
  have z := eq_X_add_C_of_natDegree_le_one h.le
  rw [e,map_zero,zero_mul,zero_add] at z
  have b : x.natDegree=0 := natDegree_eq_zero.mpr ⟨_,z.symm⟩
  omega

lemma affine_of_deg (h : x.natDegree≤1) (s : t.natDegree=1) : LinearIn x t := by
  let c := x.coeff 1/t.coeff 1
  have e : c*t.coeff 1=x.coeff 1 := div_mul_cancel₀ _ (slope_ne s)
  refine ⟨c,x.coeff 0-c*t.coeff 0,?_⟩
  calc
    _ = _ := eq_X_add_C_of_natDegree_le_one h
    _ = _ := by
      have p := eq_X_add_C_of_natDegree_le_one s.le
      rw [map_sub,map_mul]
      have a := congrArg (C (R:=E)) e
      rw [map_mul] at a
      linear_combination -C c*p-X*a

lemma linear_root (h : x.natDegree=1) : ∃ c : E,x.eval c=0 := by
  refine ⟨-x.coeff 0/x.coeff 1,?_⟩
  have e := congrArg (eval (-x.coeff 0/x.coeff 1)) (eq_X_add_C_of_natDegree_le_one h.le)
  rw [eval_add,eval_mul,eval_X,eval_C,eval_C,mul_div_cancel₀ _ (slope_ne h),neg_add_cancel] at e
  exact e

#print axioms LinearIn.alt
#print axioms LinearIn.le
#print axioms affine_zero
#print axioms slope_ne
#print axioms affine_of_deg
#print axioms linear_root
end
end SigmaArc

/-! The degree of the product of a cofactor and a squared base is preserved in each polynomial transition. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] {x y a b t : E[X]} {u v z : E}
def form (x : E[X]) := x^2+x+1
def Bond (x y a b : E[X]) := b*y^2+1=(a+1)*form x

lemma add_one_degree (x : E[X]) : (x+1).natDegree=x.natDegree := by
  rw [←map_one (C : E →+* E[X]),natDegree_add_C]

lemma form_degree (h : 0< x.natDegree) : (form x).natDegree=2*x.natDegree := by
  rw [form,add_one_degree,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow]
  rw [natDegree_pow]
  omega

lemma form_ne (h : 0< x.natDegree) : form x≠0 := by
  intro e
  have w := form_degree h
  rw [e,natDegree_zero] at w
  omega

lemma Bond.degrees (p : Bond x y a b) (hx : 0< x.natDegree) (hy : 0< y.natDegree)
    (n : a+1≠0) (m : b≠0) :
    b.natDegree+2*y.natDegree=a.natDegree+2*x.natDegree := by
  have u : y≠0 := by intro e; simp [e] at hy
  have e := congrArg natDegree (show b*y^2+1=(a+1)*form x from p)
  rw [add_one_degree,natDegree_mul m (pow_ne_zero 2 u),natDegree_pow,
    natDegree_mul n (form_ne hx),add_one_degree,form_degree hx] at e
  exact e

lemma Bond.up (p : Bond x y a b) (hx : x.natDegree=1) (hy : y.natDegree=2)
    (n : a+1≠0) (m : b≠0) (v : b.natDegree≤1)
    (f : LinearIn (y-x) t) (g : LinearIn (b-a) t) : b.natDegree=0 := by
  have k : (y-x).natDegree=2 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by omega : x.natDegree< y.natDegree)).trans hy
  have t2 : t.natDegree=2 := by rcases f.alt with h|h <;> omega
  have s := g.le
  have u : a.natDegree≤2 := by
    have w := natDegree_sub_le b (b-a)
    rw [sub_sub_cancel] at w
    omega
  have e := p.degrees (by omega) (by omega) n m
  omega

#print axioms add_one_degree
#print axioms form_degree
#print axioms form_ne
#print axioms Bond.degrees
#print axioms Bond.up
end
end SigmaArc

/-! Reducing the next squared base modulo the order-three cyclotomic polynomial detects a forbidden rational square class. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] {x y a b t : E[X]} {u v z : E}
lemma remainder_linear (s : x.natDegree=1) {d : E} (p : Bond x y a (C d)) :
    ∃ u v : E, d*(2*u*v-u^2)=0 ∧ 1+d*(v^2-u^2)=0 := by
  have f : (form x).natDegree=2 := (form_degree (by omega)).trans (by omega)
  have m := natDegree_mod_lt y (show (form x).natDegree≠0 by omega)
  obtain ⟨u,v,r⟩ := affine_of_deg (by omega : (y % form x).natDegree≤1) s
  let w := y / form x
  have e : C u*x+C v+form x*w=y := by
    rw [←r]
    exact EuclideanDomain.mod_add_div _ _
  let R := C (d*(2*u*v-u^2))*x+C (1+d*(v^2-u^2))
  have q : form x∣R := by
    refine ⟨a+1-C d*(w*(y+(C u*x+C v))+C u^2),?_⟩
    unfold R
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one]
    unfold Bond form at p
    unfold form at *
    linear_combination p+C d*(y+(C u*x+C v))*e
  have l : R.natDegree≤1 := by
    unfold R
    rw [natDegree_add_C]
    exact natDegree_mul_le.trans (by rw [natDegree_C,s])
  have n : R=0 := by
    by_contra b
    have u := natDegree_le_of_dvd q b
    omega
  exact ⟨u,v,affine_zero (by omega : 0< x.natDegree) n⟩

lemma no_rise [LinearOrder E] [IsStrictOrderedRing E]
    (s : x.natDegree=1) {d : E} (p : Bond x y a (C d)) (g : 1< d)
    (bad : ∀ w : E,3*d*w^2≠4) : False := by
  obtain ⟨u,v,e,f⟩ := remainder_linear s p
  have n : u≠0 := by
    intro z
    rw [z] at f
    nlinarith [mul_nonneg (by linarith : 0≤ d) (sq_nonneg v)]
  have h : 2*v=u := by
    apply mul_left_cancel₀ (mul_ne_zero (by linarith : d≠0) n)
    linear_combination e
  apply bad u
  rw [←h] at f ⊢
  linear_combination -4*f

#print axioms remainder_linear
#print axioms no_rise
end
end SigmaArc

/-! With two constant positive cofactors differentiation forces a squared-base factor into a derivative of strictly lower degree. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {x y a b t : E[X]} {u v z : E}
lemma no_conic (p : Bond x y (C u) (C v)) (h : 1< u) (g : 1< v)
    (s : 0< x.natDegree) : False := by
  have n : C u+1≠0 := by
    rw [←map_one (C (R:=E)),←map_add]
    exact C_ne_zero.mpr (by linarith)
  have m : C v≠0 := C_ne_zero.mpr (by linarith)
  have r : x.natDegree≤ y.natDegree := by
    unfold Bond at p
    have b := natDegree_C_mul_le v (y^2)
    rw [natDegree_pow] at b
    have a := congrArg natDegree p
    rw [add_one_degree,natDegree_mul n (form_ne s),add_one_degree,
      natDegree_C,form_degree s] at a
    omega
  unfold Bond form at p
  have d := congrArg derivative p
  simp only [derivative_add,derivative_mul,derivative_pow,derivative_one,derivative_C,
    zero_mul,zero_add,add_zero,Nat.cast_ofNat,map_ofNat,pow_one,show 2-1=1 from rfl] at d
  have dvd : y∣C (3*u-1)*derivative x := by
    refine ⟨4*C v*y*derivative x-2*C v*(2*x+1)*derivative y,?_⟩
    rw [map_sub,map_mul,map_ofNat,map_one]
    linear_combination -4*derivative x*p+(2*x+1)*d
  have w : 3*u-1≠0 := by linarith
  have e := natDegree_le_of_dvd dvd
    (mul_ne_zero (C_ne_zero.mpr w) (mt derivative_eq_zero.mp s.ne'))
  rw [natDegree_C_mul w] at e
  exact (natDegree_derivative_lt s.ne').not_ge (r.trans e)

#print axioms no_conic
end
end SigmaArc

/-! When two bases have degree two, a difference of affine cofactors must be constant. Evaluating at two roots then forbids every nonzero integral difference. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {x y a b t : E[X]} {u v z : E}
omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Bond.flat (p : Bond x y a b) (h : x.natDegree=2) (l : y.natDegree=2)
    (r : a.natDegree≤1) (s : b.natDegree≤1) (f : LinearIn (y-x) t)
    (g : LinearIn (b-a) t) : (b-a).natDegree=0 := by
  by_contra n
  have d := natDegree_sub_le b a
  have v : (b-a).natDegree=1 := by omega
  have u : (y-x).natDegree≤1 := f.le.trans ((g.alt.resolve_left n).symm.le.trans v.le)
  have z : ((b-a)*y^2).natDegree≤4 := by
    rw [show (b-a)*y^2=(x+1)*(x+a)-a*(y-x)*(y+x) by
      unfold Bond form at p;linear_combination p]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · apply natDegree_mul_le.trans
      rw [add_one_degree]
      have w := natDegree_add_le x a
      omega
    apply natDegree_mul_le.trans
    have w := natDegree_add_le y x
    have i : (a*(y-x)).natDegree≤ a.natDegree+(y-x).natDegree := natDegree_mul_le
    omega
  have k : b-a≠0 := by intro e; simp [e] at v
  have m : y≠0 := by intro e; simp [e] at l
  rw [natDegree_mul k (pow_ne_zero 2 m),natDegree_pow,l,v] at z
  omega

lemma no_shift (p : Bond x y a b) (h : a.natDegree=1)
    (f : b-a=C u) (k : 1≤|u|) : False := by
  have h₁ : (a+1).natDegree=1 := by rw [add_one_degree,h]
  have h₂ : b.natDegree=1 := by rw [sub_eq_iff_eq_add.mp f,natDegree_C_add,h]
  obtain ⟨r,z⟩ := linear_root h₁
  obtain ⟨s,w⟩ := linear_root h₂
  unfold Bond form at p
  have y₁ := congrArg (eval r) p
  have y₂ := congrArg (eval s) p
  rw [eval_add,eval_mul,eval_mul,z,zero_mul,eval_pow,eval_one] at y₁
  rw [eval_add,eval_mul,w,zero_mul,zero_add,eval_one,eval_mul] at y₂
  have p₁ := congrArg (eval r) f
  have p₂ := congrArg (eval s) f
  rw [eval_sub,eval_C] at p₁ p₂
  rw [eval_add,eval_one] at z
  rw [show b.eval r=u-1 by linarith] at y₁
  rw [eval_add,eval_one,show a.eval s= -u by linarith,eval_add,eval_add,eval_pow,eval_one] at y₂
  have lo : u<1 := by
    by_contra! e
    linarith [mul_nonneg (sub_nonneg.mpr e) (sq_nonneg (y.eval r))]
  have bnd : 1≤ -u := (le_abs.mp k).resolve_left lo.not_ge
  nlinarith [mul_nonneg (show 0≤ -u-1 by linarith)
    (sq_nonneg (2*x.eval s+1)),sq_nonneg (2*x.eval s+1)]

#print axioms Bond.flat
#print axioms no_shift
end
end SigmaArc

/-! Neither a linear nor a quadratic polynomial base can lead to a quadratic successor under the simultaneous degree and arithmetic constraints. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {x y a b t : E[X]} {u v z : E}
structure Good (z : E) (x a : E[X]) : Prop where
  low : 0< x.natDegree
  high : x.natDegree≤2
  size : x.natDegree=2 → a.natDegree≤1
  pos : 1< a.eval z
  nonsq : ∀ w : E,3*a.eval z*w^2≠4

lemma Good.ne (p : Good z x a) : a≠0 := by
  intro e
  have q := p.pos
  rw [e,eval_zero] at q
  exact not_lt_of_ge zero_le_one q

lemma Good.succ (p : Good z x a) : a+1≠0 := by
  intro e
  have q := congrArg (eval z) e
  rw [eval_add,eval_one,eval_zero] at q
  linarith [p.pos]

theorem down (g : Good z x a) (j : Good z y b)
    (p : Bond x y a b) (f : LinearIn (y-x) t) (d : LinearIn (b-a) t)
    (k : 1≤|(b-a).eval z|) : y.natDegree=1 := by
  have r := g.low
  have s := g.high
  by_contra n
  have h : y.natDegree=2 := by have := j.low;have := j.high;omega
  rcases (show x.natDegree=1 ∨ x.natDegree=2 by omega) with e|e
  · have u := p.up e h g.succ j.ne (j.size h) f d
    obtain ⟨v,eq⟩ := natDegree_eq_zero.mp u
    subst b
    exact no_rise e p (by simpa using j.pos) (by simpa using j.nonsq)
  obtain ⟨v,eq⟩ := natDegree_eq_zero.mp (p.flat e h (g.size e) (j.size h) f d)
  have l : 1≤|v| := by simpa [←eq] using k
  rcases (show a.natDegree=0 ∨ a.natDegree=1 by have := g.size e;omega) with m|m
  · have c : b.natDegree=0 := by rw [sub_eq_iff_eq_add.mp eq.symm,natDegree_C_add,m]
    obtain ⟨u,u₁⟩ := natDegree_eq_zero.mp m
    obtain ⟨w,w₁⟩ := natDegree_eq_zero.mp c
    subst a b
    exact no_conic p (by simpa using g.pos) (by simpa using j.pos) r
  exact no_shift p m eq.symm l

#print axioms Good.ne
#print axioms Good.succ
#print axioms down
end
end SigmaArc

/-! Successive integral base displacements are multiples of six. Their size prevents cancellation of the two leading coefficients in the elimination step. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {x y a b t : E[X]} {u v z h g : E}
def lead (h : E) := 2*h-1
def tailC (h : E) := h^2-1

structure Gap (h g : E) : Prop where
  left : 6≤|h|
  right : 6≤|g|
  total : h+g=0 ∨ 6≤|h+g|

lemma lead_large (s : 6≤|h|) : 11≤|lead h| := by
  unfold lead
  have q := abs_sub_abs_le_abs_sub (2*h) 1
  rw [abs_mul,abs_of_pos (by norm_num : (0:E)<2),abs_one] at q
  linarith

lemma Gap.separate (e : Gap h g) :
    lead g*(tailC h+2*(h+g)*lead h)≠lead h*(lead g*h+tailC g+lead g) := by
  intro t
  have a := lead_large e.left
  have b := lead_large e.right
  have c : 4≤|6*(h+g)-4| := by
    rcases e.total with k|k
    · norm_num [k]
    have q := abs_sub_abs_le_abs_sub (6*(h+g)) 4
    rw [abs_mul,abs_of_pos (by norm_num : (0:E)<6),
      abs_of_pos (by norm_num : (0:E)<4)] at q
    linarith
  have y : (6*(h+g)-4)*lead h*lead g=3*(lead g-lead h) := by
    unfold lead tailC at *
    linear_combination 4*t
  have x := congrArg abs y
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:E)<3)] at x
  have m := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right c (abs_nonneg (lead h))) (abs_nonneg (lead g))
  nlinarith [abs_sub (lead g) (lead h),
    mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma Gap.test (e : Gap h g) (n : u≠0)
    (p : v*lead h-u*lead g=0)
    (q : v*(tailC h+2*(h+g)*lead h)-u*(lead g*h+tailC g+lead g)=0) : False := by
  apply e.separate
  apply mul_left_cancel₀ n
  linear_combination lead h*q-(tailC h+2*(h+g)*lead h)*p

#print axioms lead_large
#print axioms Gap.separate
#print axioms Gap.test
end
end SigmaArc

/-! The multiplier of the free parameter after eliminating the middle cofactor has degree at least two. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {x y a b t : E[X]} {u v z h g : E}
def den (h : E) (x : E[X]) := C (lead h)*x+C (tailC h)
def guide (h g u v : E) : E[X] :=
  C v*(X+C (h+g))^2*den h X-C u*form X*den g (X+C h)

lemma guide_degree (e : Gap h g) (n : u≠0) : 2≤(guide h g u v).natDegree := by
  let A := lead h
  let B := tailC h
  let D := lead g
  let R := lead g*h+tailC g
  let W := h+g
  have f : guide h g u v =
      C (v*A-u*D)*X^3+C (v*(B+2*W*A)-u*(R+D))*X^2+
      C (v*(W^2*A+2*W*B)-u*(D+R))*X+C (v*W^2*B-u*R) := by
    unfold guide den form A B D R W
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat]
    ring
  by_contra! m
  have t := coeff_eq_zero_of_natDegree_lt (show (guide h g u v).natDegree<3 by omega)
  have s := coeff_eq_zero_of_natDegree_lt m
  rw [f] at t s
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_mul_X,coeff_C] at t s
  apply e.test (v:=v) n
  · simpa [A,D] using t
  simpa [A,B,D,W,R] using s

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma den_eq (h : E) (x : E[X]) : den h x=(x+C h)^2-form x := by
  unfold den lead tailC form
  simp only [map_mul,map_sub,map_pow,map_ofNat,map_one]
  ring

#print axioms guide_degree
#print axioms den_eq
end
end SigmaArc

/-! Eliminate the common cofactor at two successive fixed base gaps. The residual polynomial has degree at most three, so the varying parameter can only be linear. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {x y a b c t w : E[X]} {u v z h g r s : E}
def residual (h g r s : E) : E[X] :=
  ((X+C h)^2+(X+C h)-C s*(X+C (h+g))^2)*den h X -
    (X^2+X-C r*form X)*den g (X+C h)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma residual_degree (h g r s : E) : (residual h g r s).natDegree≤3 := by
  unfold residual den form
  compute_degree!

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma eliminate (p : Bond x y a b) (q : Bond y w b c)
    (e : y-x=C h) (f : w-y=C g)
    (k : b-a=C u*t+C r) (l : c-b=C v*t+C s) :
    t*(guide h g u v).comp x=(residual h g r s).comp x := by
  have j : y=x+C h := by linear_combination e
  have m : w=x+C (h+g) := by rw [map_add];linear_combination e+f
  have i : a=b-(C u*t+C r) := by linear_combination -k
  have d : c=b+(C v*t+C s) := by linear_combination l
  rw [i,j] at p
  rw [d,j,m] at q
  unfold guide residual den form
  simp only [add_comp,sub_comp,mul_comp,pow_comp,C_comp,X_comp,one_comp]
  have v₁ := den_eq h x
  have v₂ := den_eq g (x+C h)
  rw [show x+C h+C g=x+C (h+g) by rw [map_add,add_assoc]] at v₂
  unfold den form at v₁ v₂
  rw [v₁,v₂]
  unfold Bond form at p q
  linear_combination -((x+C (h+g))^2-((x+C h)^2+(x+C h)+1))*p+
    ((x+C h)^2-(x^2+x+1))*q

lemma no_guide (p : Bond x y a b) (q : Bond y w b c) (r₀ : x.natDegree=1)
    (e : y-x=C h) (f : w-y=C g) (sep : Gap h g)
    (k : b-a=C u*t+C r) (l : c-b=C v*t+C s) (n : u≠0)
    (d : 2≤ t.natDegree) : False := by
  have z : 2≤((guide h g u v).comp x).natDegree := by
    rw [natDegree_comp,r₀,mul_one]
    exact guide_degree sep n
  have i := congrArg natDegree (eliminate p q e f k l)
  have t₀ : t≠0 := by intro a;rw [a,natDegree_zero] at d;omega
  have G : (guide h g u v).comp x≠0 := by intro a;rw [a,natDegree_zero] at z;omega
  rw [natDegree_mul t₀ G,natDegree_comp (p:=residual h g r s),r₀,mul_one] at i
  have := residual_degree h g r s
  omega

#print axioms residual_degree
#print axioms eliminate
#print axioms no_guide
end
end SigmaArc

/-! After three transitions the last three bases are linear. A parameter of higher degree would force two constant base gaps, making elimination impossible. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {x y a b c t w : E[X]} {u v z h g r s : E}
structure Edge (z : E) (t x y a b : E[X]) : Prop where
  row : Bond x y a b
  h : LinearIn (y-x) t
  k : LinearIn (b-a) t
  moves : (y-x).natDegree≠0 ∨ (b-a).natDegree≠0
  gap : 1≤|(b-a).eval z|

omit [IsStrictOrderedRing E] in
lemma Edge.fixed (p : Edge z t x y a b) (d : 2≤ t.natDegree)
    (l : x.natDegree=1) (m : y.natDegree=1) :
    y-x=C ((y-x).eval z) ∧ ∃ u r : E,u≠0 ∧ b-a=C u*t+C r := by
  have e := natDegree_sub_le y x
  have h : (y-x).natDegree=0 := p.h.alt.resolve_right (by omega)
  constructor
  · obtain ⟨v,k⟩ := natDegree_eq_zero.mp h
    rw [←k,eval_C]
  obtain ⟨u,r,q⟩ := p.k
  refine ⟨u,r,?_,q⟩
  intro n
  rw [n,map_zero,zero_mul,zero_add] at q
  exact (p.moves.resolve_left (not_not.mpr h)) (natDegree_eq_zero.mpr ⟨_,q.symm⟩)

theorem profile (q a : ℕ → E[X]) (z : E) (t : E[X])
    (p : ∀ i≤3,Good z (q i) (a i))
    (e : ∀ i<3,Edge z t (q i) (q (i+1)) (a i) (a (i+1)))
    (g : Gap ((q 2-q 1).eval z) ((q 3-q 2).eval z)) :
    (q 1).natDegree=1 ∧ t.natDegree≤1 := by
  have l (i : ℕ) (h : i<3) : (q (i+1)).natDegree=1 :=
    down (p i h.le) (p (i+1) h) (e i h).row (e i h).h (e i h).k (e i h).gap
  have r := l 0 (by decide)
  refine ⟨r,?_⟩
  by_contra! m
  have b := e 1 (by decide)
  have c := e 2 (by decide)
  have s := l 1 (by decide)
  obtain ⟨u,i,j,n,k⟩ := b.fixed m r s
  obtain ⟨v,w,h,_,d⟩ := c.fixed m s (l 2 (by decide))
  exact no_guide b.row c.row r u v g k d n m

#print axioms Edge.fixed
#print axioms profile
end
end SigmaArc

/-! A transition with two constant cofactors gives a genuine quadratic extension in the next base. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {K : Subfield E} {J : Subring E} {x y a b c t w z : E}
def Over (K : Subfield E) (t x : E) : Prop :=
  ∃ u v : K,x=(u:E)*t+(v:E)

def Law (x y a b : E) : Prop := b*y^2+1=(a+1)*(x^2+x+1)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Law.lift {P Q U V : K[X]} (p : Law x y a b)
    (r : Transcendental K z)
    (f : aeval z P=x) (g : aeval z Q=y) (i : aeval z U=a) (j : aeval z V=b) :
    Bond P Q U V := by
  apply (transcendental_iff_injective.mp r)
  unfold form
  simp only [map_add,map_mul,map_pow,map_one,f,g,i,j]
  exact p

lemma nonscalar (s : Closed K J) (f : x∈J) (g : y∈J) (n : x∉K)
    (h : a∈K) (j : b∈K) (u : 1< a) (v : 1< b)
    (p : Law x y a b) : y∉K⟮x⟯ := by
  intro m
  obtain ⟨Q,hQ⟩ := s.polynomial f n g m
  let r : K := ⟨a,h⟩
  let l : K := ⟨b,j⟩
  have e : Bond X Q (C r) (C l) :=
    p.lift (s.trans f n) (aeval_X _) hQ (aeval_C _ _) (aeval_C _ _)
  exact no_conic e u v (by simp)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Law.square (p : Law x y a b) (h : a∈K) (j : b∈K) (n : b≠0) :
    y^2∈K⟮x⟯ := by
  have u : a∈K⟮x⟯ := (K⟮x⟯).algebraMap_mem ⟨a,h⟩
  have v : b∈K⟮x⟯ := (K⟮x⟯).algebraMap_mem ⟨b,j⟩
  have w := IntermediateField.mem_adjoin_simple_self K x
  rw [show y^2=((a+1)*(x^2+x+1)-1)/b by
    apply (eq_div_iff n).mpr
    unfold Law at p
    linear_combination p]
  exact (K⟮x⟯).div_mem ((K⟮x⟯).sub_mem ((K⟮x⟯).mul_mem ((K⟮x⟯).add_mem u
    (K⟮x⟯).one_mem) ((K⟮x⟯).add_mem ((K⟮x⟯).add_mem
    ((K⟮x⟯).toSubalgebra.pow_mem w 2) w) (K⟮x⟯).one_mem)) (K⟮x⟯).one_mem) v

#print axioms Law.lift
#print axioms nonscalar
#print axioms Law.square
end
end SigmaArc

/-! Two successive constant-cofactor conics cannot be joined by affine base differences. The middle base generates a quadratic extension, and comparing its coefficient forces the next one into its own rational function field. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {K : Subfield E} {J : Subring E} {x y a b c t w z : E}
omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma adjoin_mem {u : E} (h : u∈K) (x : E) : u∈K⟮x⟯ :=
  (K⟮x⟯).algebraMap_mem ⟨u,h⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma split_scalar {r d : E}
    (p : Law y w b c) (n : y∉K) (j : y^2∈K)
    (u : r∈K) (v : d∈K) (l : b∈K) (m : c∈K)
    (e : w=r*y+d) : 2*c*r*d=b+1 := by
  have h : (2*c*r*d-(b+1))*y∈K := by
    rw [show (2*c*r*d-(b+1))*y=(b+1)*(y^2+1)-1-c*(r^2*y^2+d^2) by
      unfold Law at p
      rw [e] at p
      linear_combination p]
    exact K.sub_mem (K.sub_mem (K.mul_mem (K.add_mem l K.one_mem)
      (K.add_mem j K.one_mem)) K.one_mem)
      (K.mul_mem m (K.add_mem (K.mul_mem (K.pow_mem u 2) j) (K.pow_mem v 2)))
  by_contra f
  apply n
  have g := K.div_mem h (K.sub_mem (K.mul_mem (K.mul_mem
    (K.mul_mem (show (2:E)∈K by simp) m) u) v) (K.add_mem l K.one_mem))
  rwa [mul_div_cancel_left₀ _ (sub_ne_zero.mpr f)] at g

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma bridge (p : Law y w b c) (h : Over K t (y-x)) (g : Over K t (w-y))
    (n : y∉K⟮x⟯) (u : y^2∈K⟮x⟯) (l : b∈K) (m : c∈K) (nz : b+1≠0) :
    w∈K⟮y⟯ := by
  obtain ⟨d,e,f⟩ := h
  obtain ⟨j,k,v⟩ := g
  have dn : (d:E)≠0 := by
    intro h
    rw [h,zero_mul,zero_add] at f
    exact n ((sub_eq_iff_eq_add.mp f).symm ▸
      (K⟮x⟯).add_mem (adjoin_mem e.property x) (IntermediateField.mem_adjoin_simple_self K x))
  let r : E := (j:E)/d
  let s : E := k-r*(x+e)
  have a : w=(1+r)*y+s := by
    unfold s r
    field_simp
    linear_combination d*v-j*f
  let L := (K⟮x⟯).toSubfield
  have rK : r∈K := K.div_mem j.property d.property
  have sL : s∈L := L.sub_mem (adjoin_mem k.property x) (L.mul_mem
    (adjoin_mem rK x) (L.add_mem (IntermediateField.mem_adjoin_simple_self K x)
      (adjoin_mem e.property x)))
  have o := K.add_mem K.one_mem rK
  have q := split_scalar (K:=L) p n u (adjoin_mem o x) sL (adjoin_mem l x) (adjoin_mem m x) a
  have i : 2*c*(1+r)≠0 := by intro t;rw [t,zero_mul] at q;exact nz q.symm
  have bK : s∈K := by
    rw [show s=(b+1)/(2*c*(1+r)) from (eq_div_iff i).mpr (by rw [mul_comm,q])]
    exact K.div_mem (K.add_mem l K.one_mem) (K.mul_mem (K.mul_mem (show (2:E)∈K by simp) m) o)
  rw [a]
  exact (K⟮y⟯).add_mem ((K⟮y⟯).mul_mem (adjoin_mem o y)
    (IntermediateField.mem_adjoin_simple_self K y)) (adjoin_mem bK y)

#print axioms adjoin_mem
#print axioms split_scalar
#print axioms bridge
end
end SigmaArc

/-! A hypothetical large family gives a pattern in an ordered extension of its constant field. At least one narrow coordinate must be nonconstant. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {K : Subfield E} {J : Subring E} {x y a b c t w z : E}
def Seen (t : E) (q a : ℕ → E) (x : E) : Prop :=
  x=t ∨ ∃ i≤3,x=q i ∨ x=a i

def Narrow (K : Subfield E) (t : E) (q a : ℕ → E) (x : E) : Prop :=
  ∀ y, Seen t q a y → Band K 2 x y

structure Pattern (K : Subfield E) (J : Subring E) (t : E) (q a : ℕ → E) : Prop where
  closed : Closed K J
  integral : ∀ x,Seen t q a x → x∈J
  nt : t∉K
  outside : ∀ i≤3,¬Over K t (q i)
  pos : ∀ i≤3,1< a i
  nonsq : ∀ i≤3,∀ r : E,3*a i*r^2≠4
  law : ∀ i<3,Law (q i) (q (i+1)) (a i) (a (i+1))
  h : ∀ i<3,Over K t (q (i+1)-q i)
  k : ∀ i<3,Over K t (a (i+1)-a i)
  moves : ∀ i<3,q (i+1)-q i∉K ∨ a (i+1)-a i∉K
  agap : ∀ i<3,1≤|a (i+1)-a i|
  gap : Gap (q 2-q 1) (q 3-q 2)
  narrow : ∀ i≤3,Narrow K t q a (q i) ∨ Narrow K t q a (a i)
  wide : ∀ i≤3,∀ y,Seen t q a y → Band K 3 (q i) y

variable {q a : ℕ → E}

omit [IsStrictOrderedRing E] in
lemma Pattern.free (p : Pattern K J t q a) (i : ℕ) (h : i≤3) : q i∉K := by
  intro e
  exact p.outside i h ⟨0,⟨_,e⟩,by simp⟩

lemma Pattern.chart (p : Pattern K J t q a) :
    ∃ z,Seen t q a z ∧ z∉K ∧ Narrow K t q a z := by
  by_contra! u
  have j (i : ℕ) (h : i≤3) : q i∈J := p.integral _ (.inr ⟨i,h,.inl rfl⟩)
  have l (i : ℕ) (h : i≤3) : a i∈K := by
    by_contra e
    rcases p.narrow i h with b|b
    · exact u _ (.inr ⟨i,h,.inl rfl⟩) (p.free i h) b
    exact u _ (.inr ⟨i,h,.inr rfl⟩) e b
  have n (i : ℕ) (h : i<3) : q (i+1)∉K⟮q i⟯ :=
    nonscalar p.closed (j i h.le) (j (i+1) h) (p.free i h.le)
      (l i h.le) (l (i+1) h) (p.pos i h.le) (p.pos (i+1) h) (p.law i h)
  have b := p.pos 1 (by decide)
  exact n 1 (by decide) (bridge (p.law 1 (by decide)) (p.h 0 (by decide))
    (p.h 1 (by decide)) (n 0 (by decide)) ((p.law 0 (by decide)).square
    (l 0 (by decide)) (l 1 (by decide)) (by linarith))
    (l 1 (by decide)) (l 2 (by decide)) (by linarith))

#print axioms Pattern.free
#print axioms Pattern.chart
end
end SigmaArc

/-! Change coefficients from the constant field to the ordered sample field. Evaluation at a transcendental coordinate detects all affine identities. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E]
variable {K : Subfield E} {J : Subring E} {x y a b c t w z : E}
variable {P Q U V T : K[X]}

def extP (P : K[X]) := P.map K.subtype

lemma extP_eval (p : aeval z P=x) : (extP P).eval z=x :=
  (eval_map K.subtype z).trans p

lemma extP_deg (P : K[X]) : (extP P).natDegree=P.natDegree :=
  natDegree_map _

lemma deg_free (p : aeval z P=x) (n : x∉K) : 0< P.natDegree := by
  by_contra! h
  obtain ⟨u,r⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  rw [←r,aeval_C] at p
  rw [←p] at n
  exact n u.property

lemma extP_sub (P Q : K[X]) : extP (P-Q)=extP P-extP Q :=
  Polynomial.map_sub _

lemma extP_bond (p : Bond P Q U V) :
    Bond (extP P) (extP Q) (extP U) (extP V) := by
  unfold Bond form at *
  simpa only [extP,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
    Polynomial.map_pow] using congrArg (Polynomial.map K.subtype) p

lemma extend_linear (p : aeval z P=x) (r : aeval z T=t)
    (u : Transcendental K z) (h : Over K t x) : LinearIn (extP P) (extP T) := by
  obtain ⟨a,b,e⟩ := h
  have f : P=C a*T+C b := by
    apply transcendental_iff_injective.mp u
    rw [p,map_add,map_mul,aeval_C,aeval_C,r]
    exact e
  refine ⟨a,b,?_⟩
  rw [f]
  simp only [extP,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  rfl

lemma descend_linear (p : aeval z P=x) (r : aeval z T=t)
    (h : LinearIn P T) : Over K t x := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨a,b,?_⟩
  rw [←p,e,map_add,map_mul,aeval_C,aeval_C,r]
  rfl

#print axioms extP_eval
#print axioms extP_deg
#print axioms deg_free
#print axioms extP_sub
#print axioms extP_bond
#print axioms extend_linear
#print axioms descend_linear
end
end SigmaArc

/-! If each prime pair has a narrow coordinate, the entire sample is polynomial in one variable. The degree bounds and the obstruction for polynomial profiles finish the argument. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {K : Subfield E} {J : Subring E} {x y a b c t w z : E}
variable {q a : ℕ → E}

theorem Pattern.impossible (p : Pattern K J t q a) : False := by
  obtain ⟨z,hz,nz,bz⟩ := p.chart
  have iz := p.integral _ hz
  have tr := p.closed.trans iz nz
  have f (x : E) (h : Seen t q a x) : ∃ P : K[X],aeval z P=x :=
    (bz x h).linear p.closed iz nz (p.integral x h)
  obtain ⟨T,r⟩ := f t (.inl rfl)
  choose! P e using fun i (h : i≤3) => f (q i) (.inr ⟨i,h,.inl rfl⟩)
  choose! A d using fun i (h : i≤3) => f (a i) (.inr ⟨i,h,.inr rfl⟩)
  have base (i : ℕ) (h : i≤3) : Good z (extP (P i)) (extP (A i)) := by
    have u := e i h
    have v := d i h
    constructor
    · rw [extP_deg]
      exact deg_free u (p.free i h)
    · rw [extP_deg]
      exact Nat.le_of_lt_succ ((p.wide i h z hz).degree tr _ u)
    · rw [extP_deg,extP_deg]
      intro g
      rcases p.narrow i h with m|m
      · have s := (m z hz).degree tr _ u
        omega
      exact Nat.le_of_lt_succ ((m z hz).degree tr _ v)
    · rw [extP_eval v]
      exact p.pos i h
    rw [extP_eval v]
    exact p.nonsq i h
  have pair (i : ℕ) (h : i<3) :
      Edge z (extP T) (extP (P i)) (extP (P (i+1))) (extP (A i)) (extP (A (i+1))) := by
    have u : aeval z (P (i+1)-P i)=q (i+1)-q i := by rw [map_sub,e _ h,e _ h.le]
    have v : aeval z (A (i+1)-A i)=a (i+1)-a i := by rw [map_sub,d _ h,d _ h.le]
    constructor
    · exact extP_bond ((p.law i h).lift tr (e _ h.le) (e _ h) (d _ h.le) (d _ h))
    · rw [←extP_sub]
      exact extend_linear u r tr (p.h i h)
    · rw [←extP_sub]
      exact extend_linear v r tr (p.k i h)
    · rw [←extP_sub,←extP_sub,extP_deg,extP_deg]
      exact (p.moves i h).imp (fun k => (deg_free u k).ne') (fun k => (deg_free v k).ne')
    rw [←extP_sub,extP_eval v]
    exact p.agap i h
  have g : Gap ((extP (P 2)-extP (P 1)).eval z) ((extP (P 3)-extP (P 2)).eval z) := by
    rw [eval_sub,eval_sub,extP_eval (e 1 (by decide)),extP_eval (e 2 (by decide)),
      extP_eval (e 3 (by decide))]
    exact p.gap
  obtain ⟨u,v⟩ := profile (fun i => extP (P i)) (fun i => extP (A i)) z (extP T)
    base pair g
  rw [extP_deg] at u v
  have l := deg_free r p.nt
  exact p.outside 1 (by decide) (descend_linear (e 1 (by decide)) r
    (affine_of_deg u.le (by omega)))

#print axioms Pattern.impossible
end
end SigmaArc

/-! The coefficients forced by a double root at r, with estimates outside the interval of radius six. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

def D (r : ℚ) := r^2+r+1
def beta (r : ℚ) := -(2*r+1)/D r^2
def gamma (r : ℚ) := -(r^3*(r+2))/D r^2
def delta (r : ℚ) := -(3*r*(r+1))/D r^2

lemma positive (r : ℚ) : 0< D r := by
  unfold D
  nlinarith [sq_nonneg (2*r+1)]

lemma large (hr : 6≤ |r|) : 31≤ D r ∧ 5*|r|^2≤6*D r ∧ 5*|r|≤ D r := by
  have f := neg_le_abs r
  have g : |r|^2=r^2 := sq_abs r
  unfold D
  refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.mpr hr)
    (show 0≤ |r|+5 by positivity),mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg r)]

lemma constants (hr : 6≤ |r|) :
    gamma r≤ -(7/8) ∧ -(1/8)≤ delta r := by
  obtain ⟨u,_,v⟩ := large hr
  have w := neg_le_abs r
  have h := positive r
  have c : D r^2-r^3*(r+2)=3*D r-r-2 := by unfold D; ring
  have j : 3*r*(r+1)=3*(D r-1) := by unfold D; ring
  unfold gamma delta
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right u h.le]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right u h.le]

#print axioms positive
#print axioms large
#print axioms constants
end
end SigmaGraph

/-! The linear coefficients decay cubically, and their products with the norm are small. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

lemma beta_bounds (hr : 6≤ |r|) :
    |beta r| * D r≤ 3/4 ∧ |beta r| * |r|^3≤4 := by
  obtain ⟨_,p,q⟩ := large hr
  have h := positive r
  have e : |beta r| * D r^2=|2*r+1| := by
    rw [beta,abs_div,abs_neg,abs_of_pos (pow_pos h 2),div_mul_cancel₀ _ (by positivity)]
  have n : |2*r+1|≤ 13/6*|r| := by
    rw [abs_le]
    constructor <;> linarith [neg_le_abs r,le_abs_self r]
  constructor
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [e,n,q,abs_nonneg r]
  apply le_of_mul_le_mul_right _ (pow_pos h 2)
  have u := pow_le_pow_left₀ (by positivity) p 2
  have v := mul_le_mul_of_nonneg_right n (show 0≤ |r|^3 by positivity)
  calc
    _ = |2*r+1| * |r|^3 := by rw [←e];ring
    _ ≤ _ := v
    _ ≤ _ := by nlinarith only [u,sq_nonneg (D r)]

lemma beta_sign (hr : 0≤ r) : beta r≤0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

lemma jump (hr : 6≤ |r|) (hs : 6≤ |s|)
    (e : H*(s^2-D r)=delta r-gamma s) :
    3/4≤ H*(s^2-D r) := by
  rw [e]
  linarith only [(constants hr).2,(constants hs).1]

#print axioms beta_bounds
#print axioms beta_sign
#print axioms jump
end
end SigmaGraph

/-! An actual positive sample rules out nonpositive common leading coefficient. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

lemma sign (hr : 6≤ |r|) (hx : 0< x)
    (pa : 0< H*(x-r)^2+beta r*x+gamma r)
    (e : 3/4≤ H*(s^2-D r)) : 0< H := by
  by_contra! h
  have l : -H*D r≥3/4 := by nlinarith only [e,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg s)]
  have bh : beta r≤ -H := by
    apply le_of_mul_le_mul_right _ (positive r)
    exact (mul_le_mul_of_nonneg_right (le_abs_self (beta r)) (positive r).le).trans
      ((beta_bounds hr).1.trans l)
  have n := (constants hr).1
  rcases le_or_gt 0 r with a|a
  · linarith only [pa,n,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x-r)),
      mul_nonpos_of_nonpos_of_nonneg (beta_sign a) hx.le]
  rw [abs_of_neg a] at hr
  have k : x≤ (x-r)^2 := by nlinarith [sq_nonneg (x-r-1)]
  linarith only [pa,n,mul_le_mul_of_nonneg_right bh hx.le,
    mul_le_mul_of_nonpos_left k h]

lemma bigger (h : 0< H) (e : 3/4≤ H*(t^2-D s)) : D s< t^2 := by
  by_contra! p
  linarith only [e,mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr p)]

lemma relative (hs : 6≤ |s|) (h : D s< t^2) : 9/10 * |s|≤ |t| := by
  have k := (large hs).2.1
  by_contra! e
  nlinarith only [k,h,sq_abs t,pow_le_pow_left₀ (abs_nonneg t) e.le 2,sq_nonneg |s|]

#print axioms sign
#print axioms bigger
#print axioms relative
end
end SigmaGraph

/-! The second coefficient comparison costs a nonzero odd factor, yielding a cubic upper bound. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

lemma upper (hs : 6≤ |s|) (ht : 6≤ |t|) (hw : |w|=1)
    (u : 1≤ |2*t+w*(2*s+1)|) (h : 0< H) (l : D s< t^2)
    (e : H*(2*t+w*(2*s+1))=beta t-w*beta s) :
    H * |s|^3≤10 := by
  have b : H≤ |beta t| + |beta s| := by
    calc
      _ ≤ |H| * |2*t+w*(2*s+1)| := by rw [abs_of_pos h]; exact le_mul_of_one_le_right h.le u
      _ = |beta t-w*beta s| := by rw [←abs_mul,e]
      _ ≤ |beta t| + |w*beta s| := abs_sub _ _
      _ = _ := by rw [abs_mul,hw,one_mul]
  have k := relative hs l
  have q := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) k 3) (abs_nonneg (beta t))
  have z : |beta t| * |s|^3≤6 := by
    linarith only [q,(beta_bounds ht).2]
  linarith only [z,(beta_bounds hs).2,mul_le_mul_of_nonneg_right b
    (show 0≤ |s|^3 by positivity)]

lemma incompatible (hr : 6≤ |r|) (h : 0< H)
    (l : 3/4≤ H*(s^2-D r)) (u : H * |s|^3≤10) : False := by
  have d := (large hr).1
  have a : 0< s^2-D r := sub_pos.mpr (bigger h l)
  have b : 3/4 * |s|^3≤10*(s^2-D r) := by
    calc
      _ ≤ H*(s^2-D r) * |s|^3 := mul_le_mul_of_nonneg_right l (by positivity)
      _ = H * |s|^3*(s^2-D r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right u a.le
  rw [←sq_abs s] at b
  linarith only [d,b,abs_nonneg s,
    show 0≤(|s| - 9)^2*(3 * |s|+14) by positivity]

#print axioms upper
#print axioms incompatible
end
end SigmaGraph

/-! Canonical input and output for an arbitrary prescribed double root. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

def U (H r x : ℚ) := H*(x-r)^2+beta r*x+gamma r
def V (H r x : ℚ) := H*D x+beta r*(x-r)+delta r

lemma identity (H r x : ℚ) :
    V H r x*(x-r)^2+1=(U H r x+1)*D x := by
  unfold V U beta delta gamma
  have h := (positive r).ne'
  field_simp
  unfold D
  ring

lemma zero_linear {k l : ℚ}
    (e : ∀ x : ℚ, (k*(x-r)+l)*(x-r)^2=(a*x+b)*D x) :
    a=0 ∧ b=0 ∧ k=0 ∧ l=0 := by
  have i : a*r+b=0 := by
    have eq : (a*r+b)*D r=0 := by simpa using (e r).symm
    exact (mul_eq_zero.mp eq).resolve_right (positive _).ne'
  have m : a*D r=0 := by
    have u := e (r+1)
    have v := e (r-1)
    have w := e (r+2)
    unfold D at u v w ⊢
    linear_combination (-6*u+2*v+w)/6-(2*r+1+(r^2+r+1)/2)*i
  have p := (mul_eq_zero.mp m).resolve_right (positive _).ne'
  subst a
  have q : b=0 := by simpa using i
  subst b
  have l₁ := e (r+1)
  have l₂ := e (r-1)
  exact ⟨rfl,rfl,by linarith,by linarith⟩

#print axioms identity
#print axioms zero_linear
end
end SigmaGraph

/-! Compare the constant and linear terms of two descriptions of the middle cofactor. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

def quad (H a b x : ℚ) := H*x^2+a*x+b
def Row (H r w a b c d : ℚ) : Prop :=
  ∀ x : ℚ, quad H c d (w*(x-r))*(w*(x-r))^2+1=(quad H a b x+1)*D x

lemma formulas (e : Row H r w a b c d) (ws : w=1 ∨ w= -1) :
    a=beta r-2*H*r ∧ b=gamma r+H*r^2 ∧
    c=w*(beta r+H*(2*r+1)) ∧ d=delta r+H*D r := by
  have f : ∀ x : ℚ,
      ((c*w-beta r-H*(2*r+1))*(x-r)+(d-delta r-H*D r))*(x-r)^2 =
      ((a-beta r+2*H*r)*x+(b-gamma r-H*r^2))*D x := by
    intro x
    have i := e x
    have j := identity H r x
    unfold quad at i
    unfold V U at j
    unfold D at i j ⊢
    rcases ws with rfl|rfl <;> linear_combination i-j
  obtain ⟨i,j,k,l⟩ := zero_linear f
  exact ⟨by linarith,by linarith,by rcases ws with rfl|rfl <;> linarith,by linarith⟩

lemma form_at (e : Row H r w a b c d) (ws : w=1 ∨ w= -1) (x : ℚ) :
    quad H a b x=U H r x := by
  obtain ⟨i,j,_⟩ := formulas e ws
  rw [quad,U,i,j]
  ring

lemma compare {v : ℚ} (e : Row H r w a b c d) (ws : w=1 ∨ w= -1)
    (e' : Row H s v c d f g) (vs : v=1 ∨ v= -1) :
    H*(s^2-D r)=delta r-gamma s ∧ H*(2*s+w*(2*r+1))=beta s-w*beta r := by
  obtain ⟨_,_,i,j⟩ := formulas e ws
  obtain ⟨k,l,_⟩ := formulas e' vs
  constructor <;> linarith only [i,j,k,l]

#print axioms formulas
#print axioms form_at
#print axioms compare
end
end SigmaGraph

/-! Three transitions with shifts of absolute value at least six cannot realize a common quadratic coefficient. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

theorem impossible {u v i j : ℚ}
    (e₀ : Row H r w a b c d) (w₀ : w=1 ∨ w= -1)
    (e₁ : Row H s v c d f g) (w₁ : v=1 ∨ v= -1)
    (e₂ : Row H t u f g i j) (w₂ : u=1 ∨ u= -1)
    (hr : 6≤ |r|) (hs : 6≤ |s|) (ht : 6≤ |t|)
    (sep : 1≤ |2*t+v*(2*s+1)|)
    (xp : 0< x) (ap : 0< quad H a b x) : False := by
  have p := jump hr hs (compare e₀ w₀ e₁ w₁).1
  obtain ⟨m,n⟩ := compare e₁ w₁ e₂ w₂
  have q := jump hs ht m
  rw [form_at e₀ w₀] at ap
  have z := sign hr xp ap p
  have hv : |v|=1 := by rcases w₁ with rfl|rfl <;> norm_num
  exact incompatible hr z p (upper hs ht hv sep z (bigger z q) n)

def offset (x y : ℕ) (w : ℚ) : ℚ := (x:ℚ)-w*y

lemma wide {m n : ℕ} (a : 3≤ m) (b : 3≤ n) (p : Odd m) (q : Odd n)
    (i : m%3=2) (j : n%3=2) (mn : m≠n)
    (w₀ : w=1 ∨ w= -1) : 6≤ |offset m n w| := by
  obtain ⟨u,hu⟩ := p
  obtain ⟨v,hv⟩ := q
  unfold offset
  rcases w₀ with rfl|rfl
  · rcases lt_or_gt_of_ne mn with h|h
    · apply le_trans _ (neg_le_abs _)
      linarith [show (m:ℚ)+6≤ n by exact_mod_cast (by omega : m+6≤ n)]
    apply le_trans _ (le_abs_self _)
    linarith [show (n:ℚ)+6≤ m by exact_mod_cast (by omega : n+6≤ m)]
  apply le_trans _ (le_abs_self _)
  linarith [show (6:ℚ)≤ m+n by exact_mod_cast (by omega : 6≤ m+n)]

lemma separated (m n l : ℕ) (w₀ : w=1 ∨ w= -1) (w₁ : x=1 ∨ x= -1) :
    1≤ |2*offset n l x+w*(2*offset m n w+1)| := by
  have one (j : ℤ) : (1:ℚ)≤ |2*(j:ℚ)+1| := by
    exact_mod_cast (by rw [le_abs];omega : (1:ℤ)≤ |2*j+1|)
  unfold offset
  rcases w₀ with rfl|rfl <;> rcases w₁ with rfl|rfl
  · convert one ((m:ℤ)-l) using 2; push_cast; ring
  · convert one ((m:ℤ)+l) using 2; push_cast; ring
  · convert one (-(m:ℤ)-l-1) using 2; push_cast; ring
  · convert one (-(m:ℤ)+l-1) using 2; push_cast; ring

#print axioms impossible
#print axioms wide
#print axioms separated
end
end SigmaGraph

/-! A common nonzero quadratic term forces all base slopes to agree up to sign. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H u v h k : ℚ}

def Panel (x y a b u v h k H : ℚ) : Prop :=
  ∀ t : ℚ, quad H k b t*(y+v*t)^2+1=(quad H h a t+1)*D (x+u*t)

lemma equal_sq (e : Panel x y a b u v h k H) (n : H≠0) : v^2=u^2 := by
  have z := e 0
  have i := e 1
  have j := e 2
  have p := e (-1)
  have q := e (-2)
  unfold quad D at z i j p q
  apply mul_left_cancel₀ n
  linear_combination (q-4*p+6*z-4*i+j)/24

def slope (H x u h : ℚ) := h/u-2*H*x
def constant (H x u h a : ℚ) := H*x^2-h/u*x+a

lemma substitute (n : u≠0) (hc : H=f*u^2) :
    quad H h a t=quad f (slope f x u h) (constant f x u h a) (x+u*t) := by
  unfold quad slope constant
  rw [hc]
  field_simp
  ring

lemma orient (e : Panel x y a b u v h k H) (n : H≠0) (nu : u≠0)
    (hc : H=f*u^2) :
    ∃ w : ℚ, (w=1 ∨ w= -1) ∧ Row f (x-w*y) w
      (slope f x u h) (constant f x u h a) (slope f y v k) (constant f y v k b) := by
  have sv := equal_sq e n
  have nv : v≠0 := by intro p;rw [p,zero_pow (by decide)] at sv;exact pow_ne_zero 2 nu sv.symm
  have hd : H=f*v^2 := by rw [sv,hc]
  obtain ⟨w,h₁,h₂⟩ : ∃ w : ℚ, (w=1 ∨ w= -1) ∧ v=w*u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sv with p|p
    · exact ⟨1,Or.inl rfl,by simpa using p⟩
    exact ⟨-1,Or.inr rfl,by simpa using p⟩
  refine ⟨w,h₁,fun r => ?_⟩
  let t := (r-x)/u
  have m : x+u*t=r := by rw [show u*t=r-x from mul_div_cancel₀ _ nu,add_sub_cancel]
  have l : y+v*t=w*(r-(x-w*y)) := by
    rw [h₂, mul_assoc, show u*t=r-x from mul_div_cancel₀ _ nu]
    rcases h₁ with rfl|rfl <;> ring
  have p := e t
  rw [substitute nv hd,substitute nu hc,l,m] at p
  exact p

#print axioms equal_sq
#print axioms substitute
#print axioms orient
end
end SigmaGraph

-- The affine case and prime recovery from the earlier plane estimate.
-- Source: https://github.com/SeokhunEom/open-math-agents/blob/1c315afd5e265880ee1fa1b9357b1cbfa9d580d9/research/Erdos409Sigma/SigmaFlatAll.lean#L1-L505

/-! The norm u squared plus u times v plus v squared is coprime to either entry of a primitive pair. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

def normF (u v : ℤ) := u^2+u*v+v^2
def lin (u v : ℤ) := 2*u+v

lemma disc (u v : ℤ) : lin u v^2+3*v^2=4*normF u v := by
  unfold lin normF
  ring

lemma positive (h : 0< v) (u : ℤ) : 0< normF u v := by
  nlinarith [disc u v,sq_nonneg (lin u v)]

lemma primitive (cp : IsCoprime u v) :
    IsCoprime (normF u v) u ∧ IsCoprime (normF u v) v := by
  constructor
  · rw [show normF u v=v^2+u*(u+v) by unfold normF;ring]
    exact cp.symm.pow_left.add_mul_left_left _
  rw [show normF u v=u^2+v*(u+v) by unfold normF;ring]
  exact cp.pow_left.add_mul_left_left _

def Pin (u v x p : ℤ) :=
  normF u v^2*(p+1)=v^2*(normF u v-lin u v*(v*x-u))

lemma Pin.divisor (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v∣lin u v*(v*x-u) := by
  have h : normF u v∣v^2*(normF u v-lin u v*(v*x-u)) := by
    rw [←e]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by decide : 2≠0)) _
  have r := (primitive cp).2.pow_right.dvd_of_dvd_mul_left h
  exact (dvd_sub_right (dvd_refl _)).mp r

lemma Pin.triple (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v ∣ 3*(v*x-u) := by
  apply (primitive cp).2.pow_right (n:=2) |>.dvd_of_dvd_mul_left
  obtain ⟨w,h⟩ := e.divisor cp
  refine ⟨4*(v*x-u)-lin u v*w,?_⟩
  linear_combination (v*x-u)*disc u v - lin u v*h

lemma Pin.integral (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v^2 ∣ 3*lin u v*(v*x-u)^3 := by
  obtain ⟨j,r⟩ := e.divisor cp
  obtain ⟨k,s⟩ := e.triple cp
  refine ⟨j*k*(v*x-u),?_⟩
  linear_combination 3*(v*x-u)^2*r + normF u v*j*(v*x-u)*s

#print axioms primitive
#print axioms Pin.divisor
#print axioms Pin.triple
#print axioms Pin.integral
end
end SigmaRatio

/-! A second description of the slope forces the next primitive norm to divide twenty-seven. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

def Limited (u v x : ℤ) := normF u v^2∣3*lin u v*(v*x)^3

lemma Pin.small (e : Pin u v x p) (cp : IsCoprime u v) (l : Limited u v x) :
    normF u v ∣ 27 := by
  let D := normF u v
  let A := lin u v
  have h : D ∣ 3*A*(v*x)^3 :=
    dvd_trans (dvd_pow (dvd_refl _) (by decide : 2≠0)) l
  obtain ⟨k,g⟩ := h
  obtain ⟨w,f⟩ := e.divisor cp
  change A*(v*x-u)=D*w at f
  have t : D∣3*A^3*u^3 := by
    refine ⟨A^2*(k-3*w*((v*x)^2+v*x*u+u^2)),?_⟩
    linear_combination A^2*g-3*A^2*((v*x)^2+v*x*u+u^2)*f
  obtain ⟨r,b⟩ := (primitive cp).1.pow_right.dvd_of_dvd_mul_right t
  apply (primitive cp).2.pow_right (n:=4) |>.dvd_of_dvd_mul_right
  refine ⟨A*r-12*(A^2-3*v^2),?_⟩
  change 3*A^3=D*r at b
  have q : A^2+3*v^2=4*D := disc u v
  change 27*v^4=D*(A*r-12*(A^2-3*v^2))
  linear_combination A*b-3*(A^2-3*v^2)*q

lemma not_nine (cp : IsCoprime u v) : ¬9∣normF u v := by
  rintro ⟨w,h⟩
  have pr : Prime (3 : ℤ) := by norm_num
  have dl : (3 : ℤ)∣(u-v)^2 := by
    refine ⟨3*w-u*v,?_⟩
    unfold normF at h
    linear_combination h
  obtain ⟨k,z⟩ := pr.dvd_of_dvd_pow dl
  have du : (3 : ℤ)∣u*v := by
    refine ⟨w-k^2,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    unfold normF at h
    linear_combination h-(u-v+3*k)*z
  have both : 3∣u ∧ 3∣v := by
    rcases pr.dvd_or_dvd du with d|d
    · exact ⟨d,(dvd_sub_right d).mp ⟨k,z⟩⟩
    exact ⟨(dvd_sub_left d).mp ⟨k,z⟩,d⟩
  exact pr.not_isUnit (cp.isUnit_of_dvd' both.1 both.2)

lemma tiny (v0 : 0< v) (cp : IsCoprime u v) (d : normF u v∣27) :
    normF u v≤3 := by
  have l := positive v0 u
  have no := not_nine cp
  have up := Int.le_of_dvd (by decide : (0:ℤ)<27) d
  generalize normF u v = D at *
  interval_cases D <;> norm_num at *

#print axioms Pin.small
#print axioms not_nine
#print axioms tiny
end
end SigmaRatio

/-! Small primitive norms contradict the two odd entries or the restriction at three. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

lemma Pin.forbid_prim (e : Pin u v x p) (cp : IsCoprime u v) (vp : 0< v)
    (xp : 0< x) (pp : 0< p) (xo : Odd x) (po : Odd p)
    (nx : ¬3∣x) (l : Limited u v x) : False := by
  have d := tiny vp cp (e.small cp l)
  have vp2 : v≤2 := by nlinarith [disc u v,sq_nonneg (lin u v)]
  have ab : -3≤ lin u v ∧ lin u v≤3 := by
    have lt : lin u v^2≤9 := by nlinarith [disc u v]
    constructor <;> nlinarith [sq_nonneg (lin u v+3),sq_nonneg (lin u v-3)]
  unfold lin at ab
  have lo : -2≤ u := by omega
  have hi : u≤1 := by omega
  obtain ⟨i,hi'⟩ := xo
  obtain ⟨j,hj⟩ := po
  unfold Pin normF lin at e
  unfold normF at d
  interval_cases v <;> interval_cases u <;> (try norm_num at d e) <;> omega

lemma reduce_pair (vp : 0< v) (u : ℤ) :
    ∃ g u' v' : ℤ, 0< g ∧ 0< v' ∧ IsCoprime u' v' ∧ u=g*u' ∧ v=g*v' := by
  obtain ⟨i,r⟩ := Int.gcd_dvd_left u v
  obtain ⟨j,s⟩ := Int.gcd_dvd_right u v
  have pos : 0<(Int.gcd u v:ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right u vp.ne'
  refine ⟨_,i,j,pos,Int.pos_of_mul_pos_right (s ▸ vp) pos,?_,r,s⟩
  refine ⟨Int.gcdA u v,Int.gcdB u v,?_⟩
  apply mul_left_cancel₀ pos.ne'
  linear_combination -(Int.gcd_eq_gcd_ab u v)-Int.gcdA u v*r-Int.gcdB u v*s

#print axioms Pin.forbid_prim
#print axioms reduce_pair
end
end SigmaRatio

/-! The equations and divisibilities have degree four in the pair, so no normalization is required in the hypotheses. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

variable {g : ℤ}

lemma normF_scale (g u v : ℤ) : normF (g*u) (g*v)=g^2*normF u v := by
  unfold normF
  ring

lemma lin_scale (g u v : ℤ) : lin (g*u) (g*v)=g*lin u v := by
  unfold lin
  ring

lemma Pin.cancel (e : Pin (g*u) (g*v) x p) (gp : 0< g) : Pin u v x p := by
  unfold Pin at *
  rw [normF_scale,lin_scale] at e
  apply mul_left_cancel₀ (pow_ne_zero 4 gp.ne')
  linear_combination e

lemma Limited.cancel (e : Limited (g*u) (g*v) x) (gp : 0< g) : Limited u v x := by
  obtain ⟨k,h⟩ := e
  rw [normF_scale,lin_scale] at h
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 gp.ne')
  linear_combination h

lemma Pin.gain (e : Pin u v x p) (vp : 0< v) :
    normF u v^2∣3*lin u v*(v*x-u)^3 := by
  obtain ⟨g,i,j,gp,_,cp,rfl,rfl⟩ := reduce_pair vp u
  obtain ⟨k,h⟩ := (e.cancel gp).integral cp
  rw [normF_scale,lin_scale]
  refine ⟨k,?_⟩
  linear_combination g^4*h

lemma Pin.forbid (e : Pin u v x p) (vp : 0< v) (xp : 0< x) (pp : 0< p)
    (xo : Odd x) (po : Odd p) (nx : ¬3∣x) (l : Limited u v x) : False := by
  obtain ⟨g,i,j,gp,jp,cp,rfl,rfl⟩ := reduce_pair vp u
  exact (e.cancel gp).forbid_prim cp jp xp pp xo po nx (l.cancel gp)

#print axioms Pin.cancel
#print axioms Limited.cancel
#print axioms Pin.gain
#print axioms Pin.forbid
end
end SigmaRatio

/-! A chain segment determines an exact congruence for the initial cofactor. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {x y z a b c d e f n k i j : ℕ}

def tri (x : ℕ) := x^2+x+1

def Link (x y a b : ℕ) := b*y^2+1=(a+1)*tri x

lemma disjoint (p : y.Prime) (t : y%3=2) (x : ℕ) : y.Coprime (tri x) := by
  let _ : Fact (Nat.Prime y) := ⟨p⟩
  rw [p.coprime_iff_not_dvd]
  intro d
  have h := (ZMod.natCast_eq_zero_iff (tri x) y).mpr d
  simp only [tri,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
  have h3 : (x:ZMod y)^3=1 := by
    linear_combination ((x:ZMod y)-1)*h
  have nz : (x:ZMod y)≠0 := fun z => by simp [z] at h3
  have u := ZMod.pow_card_sub_one_eq_one nz
  have hy : y-1=3*(y/3)+1 := by omega
  rw [hy,pow_succ,pow_mul,h3,one_pow,one_mul] at u
  rw [u] at h
  have d3 : y∣3 := (ZMod.natCast_eq_zero_iff 3 y).mp (by norm_num at h ⊢; exact h)
  have := (Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp d3
  omega

lemma Link.back (h : Link x y a b) (g : Link x y d e) (t : b ≡ e [MOD n])
    (r : (n*y^2).Coprime (tri x)) : a ≡ d [MOD n*y^2] := by
  have ht : b*y^2 ≡ e*y^2 [MOD n*y^2] := by
    rw [Nat.ModEq,mul_comm b,mul_comm e,mul_comm n, Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact congrArg (y^2*·) t
  have l := ht.add_right 1
  rw [show b*y^2+1=_ from h,show e*y^2+1=_ from g] at l
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (l.cancel_right_of_coprime r)

theorem recover (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) :
    a ≡ d [MOD z^2*y^2] := by
  have h1 : c ≡ f [MOD 1] := by rw [Nat.ModEq]; omega
  have hz := g.back g' h1 (by simpa using (disjoint pz tz y).pow_left 2)
  rw [one_mul] at hz
  exact h.back h' hz (((disjoint pz tz x).pow_left 2).mul_left ((disjoint py ty x).pow_left 2))

lemma recover_unique (nx : n< x) (ny : n< y) (nz : n< z)
    (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (ha : a*x^2≤ n^5) (hd : d*x^2≤ n^5)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) : a=d := by
  have size : n^5< z^2*y^2*x^2 := by
    have hw : n^5≤ n^6 := by
      by_cases hn : n=0
      · simp [hn]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    apply hw.trans_lt
    rw [show n^6=n^2*n^2*n^2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left nz (by decide))
        (Nat.pow_lt_pow_left ny (by decide))) (Nat.pow_lt_pow_left nx (by decide))
  exact (recover py ty pz tz h g h' g').eq_of_lt_of_lt
    (Nat.lt_of_mul_lt_mul_right (ha.trans_lt size)) (Nat.lt_of_mul_lt_mul_right (hd.trans_lt size))

#print axioms disjoint
#print axioms recover
#print axioms recover_unique
end
end SigmaShape

/-! A rational root describes the input and the slope of the cofactor as a function of the base. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

def norm (t : ℚ) := t^2+t+1

structure Tangent (x a : ℤ) (u h t : ℚ) : Prop where
  point : ((a:ℚ)+1)*norm t^2=norm t-(2*t+1)*(x-t)
  slope : h*norm t^2=-(2*t+1)*u

lemma norm_pos (t : ℚ) : 0< norm t := by
  unfold norm
  nlinarith [sq_nonneg (2*t+1)]

lemma Tangent.clear (p : Tangent x a u h t) {m n : ℤ}
    (r : (n:ℚ)*t=m) :
    Pin m n x a ∧
      h*(normF m n:ℚ)^2=-(lin m n:ℚ)*n^3*u := by
  have s : (normF m n:ℚ)=(n:ℚ)^2*norm t := by
    unfold normF norm
    push_cast
    rw [←r]
    ring
  have j : (lin m n:ℚ)=(n:ℚ)*(2*t+1) := by
    unfold lin
    push_cast
    rw [←r]
    ring
  constructor
  · unfold Pin
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [s,j,←r]
    linear_combination (n:ℚ)^4*p.point
  rw [s,j]
  linear_combination (n:ℚ)^4*p.slope

lemma represent (t : ℚ) : ∃ m n : ℤ, 0< n ∧ (n:ℚ)*t=m := by
  refine ⟨t.num,t.den,by exact_mod_cast t.den_pos,?_⟩
  rw [Int.cast_natCast,mul_comm,Rat.mul_den_eq_num]

#print axioms Tangent.clear
#print axioms represent
end
end SigmaFlat

/-! The root gives an integral cubic after translation. Without translation, integrality is impossible for the middle pair. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

lemma Tangent.int_cubic (p : Tangent x a u h t) :
    ∃ j : ℤ, 3*h*((x:ℚ)-t)^3=-u*(j:ℚ) := by
  obtain ⟨m,n,np,eq⟩ := represent t
  obtain ⟨pin,sl⟩ := p.clear eq
  obtain ⟨j,hj⟩ := pin.gain np
  refine ⟨j,?_⟩
  have gd : (3:ℚ)*lin m n*((n:ℚ)*x-m)^3=(normF m n:ℚ)^2*j := by
    exact_mod_cast hj
  rw [←eq] at gd
  have hd : (normF m n:ℚ) ≠ 0 := by exact_mod_cast (SigmaRatio.positive np m).ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination 3*((x:ℚ)-t)^3*sl-u*gd

lemma Tangent.no_int (p : Tangent x a u h t) (hu : u≠0)
    (xp : 0< x) (ap : 0< a) (xo : Odd x) (ea : Odd a) (nx : ¬3∣x)
    (j : ℤ) (ej : 3*h*(x:ℚ)^3= -u*(j:ℚ)) : False := by
  obtain ⟨m,n,np,eq⟩ := represent t
  obtain ⟨pin,sl⟩ := p.clear eq
  apply pin.forbid np xp ap xo ea nx
  refine ⟨j,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  apply mul_left_cancel₀ hu
  linear_combination 3*(x:ℚ)^3*sl-(normF m n:ℚ)^2*ej

#print axioms Tangent.int_cubic
#print axioms Tangent.no_int
end
end SigmaFlat

/-! The top two coefficients in the transition identity show that the two base slopes vanish together. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

def RowAt (x y a b u v h k s : ℚ) : Prop :=
  (b+s*k)*(y+s*v)^2+1=(a+s*h+1)*norm (x+s*u)

variable {X Y A B : ℚ}

lemma coeff (g : ∀ s : ℚ, RowAt X Y A B u v h k s) :
    k*v^2=h*u^2 ∧ B*v^2+2*k*Y*v=(A+1)*u^2+h*(2*X+1)*u ∧
    2*B*Y*v+k*Y^2=h*norm X+(A+1)*(2*X+1)*u := by
  unfold RowAt norm at *
  have p := g 1
  have m := g (-1)
  have z := g 0
  have q := g 2
  refine ⟨?_,?_,?_⟩
  · linear_combination (q-3*p+3*z-m)/6
  · linear_combination (p+m-2*z)/2
  · linear_combination (6*p-2*m-3*z-q)/6

lemma same (g : ∀ s : ℚ, RowAt X Y A B u v h k s)
    (pa : 0< A) (pb : 0< B) : u=0 ↔ v=0 := by
  obtain ⟨i,j,_⟩ := coeff g
  constructor
  · rintro rfl
    by_contra nv
    have nk : k=0 := (mul_eq_zero.mp (by simpa using i : k*v^2=0)).resolve_right
      (pow_ne_zero 2 nv)
    rw [nk] at j
    exact (mul_pos pb (sq_pos_of_ne_zero nv)).ne (by simpa using j.symm)
  rintro rfl
  by_contra nu
  have nh : h=0 := (mul_eq_zero.mp (by simpa using i.symm : h*u^2=0)).resolve_right
    (pow_ne_zero 2 nu)
  rw [nh] at j
  exact (mul_pos (by linarith : 0< A+1) (sq_pos_of_ne_zero nu)).ne (by simpa using j)

#print axioms coeff
#print axioms same
end
end SigmaFlat

/-! At the zero of the next base, the double factor fixes the two tangent equations. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

variable {X Y A B : ℚ}

lemma shifted (g : ∀ s : ℚ, RowAt X Y A B u v h k s) (t : ℚ) :
    ∀ s : ℚ, RowAt (X+t*u) (Y+t*v) (A+t*h) (B+t*k) u v h k s := by
  intro s
  unfold RowAt norm at *
  convert g (t+s) using 1 <;> ring

lemma at_root (g : ∀ s : ℚ, RowAt X 0 A B u v h k s) :
    (A+1)*norm X=1 ∧ h*norm X^2= -(2*X+1)*u := by
  have c : (A+1)*norm X=1 := by simpa [RowAt] using (g 0).symm
  have d := (coeff g).2.2
  refine ⟨c,?_⟩
  linear_combination -norm X*d-(2*X+1)*u*c

lemma tangent (g : ∀ s : ℚ, RowAt x y a b u v h k s) (t : ℚ)
    (r : (y:ℚ)+t*v=0) : Tangent x a u h (x+t*u) := by
  have f := shifted g t
  rw [r] at f
  obtain ⟨m,n⟩ := at_root f
  refine ⟨?_,n⟩
  linear_combination norm (x+t*u)*m-t*n

#print axioms shifted
#print axioms at_root
#print axioms tangent
end
end SigmaFlat

/-! Two consecutive affine identities through one admissible integer point force every base slope to vanish. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

lemma cubic_transfer (g : ∀ s : ℚ, RowAt x y a b u v h k s)
    (nu : u≠0) (nv : v≠0) : ∃ j : ℤ, 3*k*(y:ℚ)^3= -v*(j:ℚ) := by
  let t : ℚ := -y/v
  have r : (y:ℚ)+t*v=0 := by rw [show t=(-y:ℚ)/v from rfl,div_mul_cancel₀ _ nv]; ring
  obtain ⟨j,m⟩ := (tangent g t r).int_cubic
  refine ⟨j,?_⟩
  have e : (y:ℚ)= -(t*v) := eq_neg_of_add_eq_zero_left r
  rw [e]
  apply mul_left_cancel₀ nu
  linear_combination v*m-3*u*v*t^3*(coeff g).1

theorem two (g : ∀ s : ℚ, RowAt x y a b u v h k s)
    (f : ∀ s : ℚ, RowAt y z b c v w k l s)
    (pa : 0< a) (pb : 0< b) (pc : 0< c)
    (py : 0< y) (yo : Odd y) (bo : Odd b) (ny : ¬3∣y) :
    u=0 ∧ v=0 ∧ w=0 := by
  have i := same g (by exact_mod_cast pa) (by exact_mod_cast pb)
  have j := same f (by exact_mod_cast pb) (by exact_mod_cast pc)
  by_cases nv : v=0
  · exact ⟨i.mpr nv,nv,j.mp nv⟩
  obtain ⟨d,hd⟩ := cubic_transfer g (mt i.mp nv) nv
  have nw := mt j.mpr nv
  have r : (z:ℚ)+(-z/w)*w=0 := by rw [div_mul_cancel₀ _ nw]; ring
  exact ((tangent f _ r).no_int nv py pb yo bo ny d hd).elim

#print axioms cubic_transfer
#print axioms two
end
end SigmaFlat

/-! Three transitions tested at a fixed sequence of integer bases. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {x y z i : ℕ} {u v H f h k : ℚ} {q a : ℕ → ℕ} {U₀ J : ℕ → ℚ}

structure Start (q a : ℕ → ℕ) : Prop where
  big : ∀ i≤3, 3≤ q i
  odd : ∀ i≤3, Odd (q i)
  md : ∀ i≤3, q i%3=2
  ne : ∀ i<3, q i≠q (i+1)
  pos : ∀ i≤3, 0< a i
  ao : Odd (a 1)

def Holds (q a : ℕ → ℕ) (U₀ J : ℕ → ℚ) (H : ℚ) :=
  ∀ i<3, Panel (q i) (q (i+1)) (a i) (a (i+1))
    (U₀ i) (U₀ (i+1)) (J i) (J (i+1)) H

lemma Start.wide (p : Start q a) (hi : i<3) (hw : u=1 ∨ u= -1) :
    6≤ |offset (q i) (q (i+1)) u| :=
  SigmaGraph.wide (p.big i hi.le) (p.big _ hi)
    (p.odd i hi.le) (p.odd _ hi) (p.md i hi.le) (p.md _ hi) (p.ne i hi) hw

lemma Holds.squares (p : Holds q a U₀ J H) (n : H≠0) (hi : i≤3) :
    U₀ i^2=U₀ 0^2 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (equal_sq (p i hi) n).trans (ih (by omega))

def L (q : ℕ → ℕ) (U₀ J : ℕ → ℚ) (f : ℚ) (i : ℕ) :=
  slope f (q i) (U₀ i) (J i)
def K (q a : ℕ → ℕ) (U₀ J : ℕ → ℚ) (f : ℚ) (i : ℕ) :=
  constant f (q i) (U₀ i) (J i) (a i)

lemma Holds.row (p : Holds q a U₀ J H) (n : H≠0)
    (e : H=f*U₀ 0^2) (hi : i<3) :
    ∃ w : ℚ, (w=1 ∨ w= -1) ∧
      Row f (offset (q i) (q (i+1)) w) w
        (L q U₀ J f i) (K q a U₀ J f i)
        (L q U₀ J f (i+1)) (K q a U₀ J f (i+1)) := by
  have c : H=f*U₀ i^2 := by rw [p.squares n hi.le,e]
  exact orient (p i hi) n (fun z => n (by simpa [z] using c)) c

#print axioms Start.wide
#print axioms Holds.squares
#print axioms Holds.row
end
end SigmaGraph

/-! All three rows would be identities over the rationals. Both possible degrees force the four base slopes to vanish. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {x y z i : ℕ} {u v H f h k : ℚ} {q a : ℕ → ℕ} {U₀ J : ℕ → ℚ}

lemma Holds.higher (p : Start q a) (m : Holds q a U₀ J H) (n : H≠0)
    (u : U₀ 0≠0) : False := by
  let f := H/U₀ 0^2
  have hc : H=f*U₀ 0^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 u)).symm
  obtain ⟨w,j,r⟩ := m.row n hc (i:=0) (by decide)
  obtain ⟨v,h,s⟩ := m.row n hc (i:=1) (by decide)
  obtain ⟨b,k,t⟩ := m.row n hc (i:=2) (by decide)
  have q₀ := p.big 0 (by decide)
  have e : quad f (L q U₀ J f 0) (K q a U₀ J f 0) (q 0)=a 0 := by
    unfold quad L K slope constant
    ring
  exact impossible r j s h t k (p.wide (i:=0) (by decide) j)
    (p.wide (i:=1) (by decide) h) (p.wide (i:=2) (by decide) k)
    (separated (q 1) (q 2) (q 3) h k)
    (show 0<(q 0:ℚ) by exact_mod_cast (by omega : 0< q 0))
    (by rw [e];exact_mod_cast p.pos 0 (by decide))

lemma Holds.lower (p : Start q a) (m : Holds q a U₀ J 0) (hi : i≤3) :
    U₀ i=0 := by
  have r (j : ℕ) (hj : j<3) (s : ℚ) : SigmaFlat.RowAt
      ((q j:ℤ):ℚ) ((q (j+1):ℤ):ℚ) ((a j:ℤ):ℚ) ((a (j+1):ℤ):ℚ)
      (U₀ j) (U₀ (j+1)) (J j) (J (j+1)) s := by
    unfold SigmaFlat.RowAt SigmaFlat.norm
    push_cast
    have z := m j hj s
    unfold quad D at z
    convert z using 1 <;> ring
  have y := p.big 1 (by decide)
  have v : ¬3∣(q 1:ℤ) := by
    have l := p.md 1 (by decide)
    omega
  have h (j : ℕ) (hj : j≤3) : 0<(a j:ℤ) := by exact_mod_cast p.pos j hj
  obtain ⟨x₀,x₁,x₂⟩ := SigmaFlat.two (r 0 (by decide)) (r 1 (by decide))
    (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
    (by exact_mod_cast (show 0<q 1 by omega)) (by exact_mod_cast p.odd 1 (by decide)) (by exact_mod_cast p.ao) v
  have x₃ := (SigmaFlat.same (r 2 (by decide))
    (by exact_mod_cast p.pos 2 (by decide))
    (by exact_mod_cast p.pos 3 (by decide))).mp x₂
  interval_cases i <;> assumption

theorem Holds.rigid (p : Start q a) (m : Holds q a U₀ J H) (hi : i≤3) : U₀ i=0 := by
  by_cases n : H=0
  · subst H
    exact m.lower p hi
  have v : U₀ 0=0 := by_contra (m.higher p n)
  have e := m.squares n hi
  simpa [v] using e

#print axioms Holds.higher
#print axioms Holds.lower
#print axioms Holds.rigid
end
end SigmaGraph

/-! Divisor count from the offset reduction, with an explicit signed fiber budget. The exponent 256 is just a height allowance. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N l m : ℕ} {x y z : ℤ}
namespace FactorCounting
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

end FactorCounting


def Small (N l : ℕ) : Prop :=
  l≤4 ∨ ∃ M : ℕ, M≤ N^256 ∧ l≤4*M.divisors.card

lemma Small.mono (h : Small N l) (b : m≤ l) : Small N m := by
  rcases h with h|⟨M,k,h⟩
  · exact Or.inl (b.trans h)
  exact Or.inr ⟨M,k,b.trans h⟩

lemma uniform {d : ℕ} (hd : 0< d) :
    ∃ C : ℕ, ∀ N l : ℕ, 2≤ N → Small N l → l^d≤ C*N := by
  obtain ⟨M,hM,e⟩ := FactorCounting.exists_card_divisors_pow_le
    (show 1≤ d*256 by omega)
  refine ⟨4^d*M,fun N l hn s => ?_⟩
  rw [mul_assoc]
  rcases s with s|⟨B,b,s⟩
  · exact (Nat.pow_le_pow_left s d).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have t : B.divisors.card^d≤ M*N := by
    by_contra! h
    have r := Nat.pow_lt_pow_left h (show 256≠0 by decide)
    rw [mul_pow M N,←pow_mul B.divisors.card d] at r
    exact r.not_ge ((e B).trans
      (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) b))
  exact (Nat.pow_le_pow_left s d).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ t)

#print axioms Small.mono
#print axioms uniform
end
end SigmaGraph

/-! Elementary height bookkeeping for integer resultants. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N l m : ℕ} {x y z : ℤ}
def Size (N l : ℕ) (x : ℤ) := |x|≤(N:ℤ)^l

lemma Size.weaken (a : Size N l x) (hn : 2≤ N) (w : l≤ m) : Size N m x :=
  a.trans (pow_le_pow_right₀ (by omega : (1:ℤ)≤ N) w)

lemma Size.small (a : Size N 256 x) : x.natAbs≤ N^256 := by
  exact_mod_cast (show (x.natAbs:ℤ)≤(N:ℤ)^256 by simpa [Size] using a)

lemma Size.neg (a : Size N l x) : Size N l (-x) := by simpa [Size] using a

lemma Size.mul (a : Size N l x) (b : Size N m y) : Size N (l+m) (x*y) := by
  unfold Size at *
  rw [abs_mul,pow_add]
  exact mul_le_mul a b (abs_nonneg _) (by positivity)

lemma Size.power (a : Size N l x) (p : ℕ) : Size N (l*p) (x^p) := by
  unfold Size at *
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) a p

lemma Size.add (a : Size N l x) (b : Size N m y) (hn : 2≤ N) :
    Size N (max l m+1) (x+y) := by
  have t : |x|≤(N:ℤ)^max l m := a.weaken hn (le_max_left _ _)
  have s : |y|≤(N:ℤ)^max l m := b.weaken hn (le_max_right _ _)
  unfold Size
  rw [pow_succ]
  refine (abs_add_le _ _).trans ((add_le_add t s).trans ?_)
  rw [←mul_two]
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

lemma Size.sub (a : Size N l x) (b : Size N m y) (hn : 2≤ N) :
    Size N (max l m+1) (x-y) := by rw [sub_eq_add_neg]; exact a.add b.neg hn

lemma twoSize (hn : 2≤ N) : Size N 1 2 := by simp [Size]; omega

#print axioms Size.weaken
#print axioms Size.small
#print axioms Size.neg
#print axioms Size.mul
#print axioms Size.power
#print axioms Size.add
#print axioms Size.sub
#print axioms twoSize
end
end SigmaGraph

/-! An integer linear or quadratic divisor gives at most four inputs per positive divisor of a fixed nonzero integer. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {a b c d x y z r j k : ℤ}
def Q (a b c t : ℤ) := a*t^2+b*t+c

lemma fibers (h : a≠0 ∨ b≠0) (S : Finset ℤ) (v : ℤ) :
    (S.filter (fun t => Q a b c t=v)).card≤2 := by
  let T := S.filter (fun t => Q a b c t=v)
  change T.card≤2
  rcases T.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have row (y : ℤ) (hy : y∈T) (ne : y≠x) : a*(y+x)+b=0 := by
    have t : Q a b c y=Q a b c x :=
      (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    unfold Q at t
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination t
  by_cases s : ∀ y∈T,y=x
  · exact (card_le_card (show T⊆{x} by intro y hy;simpa using s y hy)).trans (by simp)
  push Not at s
  obtain ⟨y,hy,ny⟩ := s
  have e := row y hy ny
  have ha : a≠0 := by
    intro f
    exact h.resolve_left (not_not.mpr f) (by simpa [f] using e)
  apply le_trans _ (card_le_two (a:=x) (b:=y))
  apply card_le_card
  intro z hz
  by_cases hzx : z=x
  · simp [hzx]
  have hzy : z=y := by
    apply mul_left_cancel₀ ha
    linear_combination row z hz hzx-e
  simp [hzy]

lemma few (h : a≠0 ∨ b≠0) (nz : r≠0) (w : Size N 256 r)
    (p : ∀ t∈S,Q a b c t∣r) : Small N S.card := by
  let T := r.natAbs.divisors
  let U := T.image (fun (d : ℕ) => (d:ℤ)) ∪ T.image (fun (d : ℕ) => -(d:ℤ))
  have m (t : ℤ) (ht : t∈S) : Q a b c t∈U := by
    have md : (Q a b c t).natAbs∈T :=
      Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (p t ht),Int.natAbs_ne_zero.mpr nz⟩
    apply mem_union.mpr
    rcases Int.natAbs_eq (Q a b c t) with e|e
    · exact Or.inl (mem_image.mpr ⟨_,md,e.symm⟩)
    exact Or.inr (mem_image.mpr ⟨_,md,e.symm⟩)
  have hu : U.card≤2*T.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine Or.inr ⟨r.natAbs,w.small,?_⟩
  have z := card_le_mul_card_image_of_maps_to m 2 (fun v _ => fibers h S v)
  change S.card≤4*T.card
  omega

#print axioms fibers
#print axioms few
end
end SigmaGraph

/-! The resultant controls a linear remainder. At resultant zero the complementary factor divides the square of the remaining slope. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {a b c d e f g x y z r j k : ℤ} {A : ℤ → ℤ}
def resultant (a b c j k : ℤ) := a*k^2-b*j*k+c*j^2

lemma res_eq (a b c j k t : ℤ) :
    j^2*Q a b c t=(j*t+k)*Q 0 (a*j) (b*j-a*k) t+resultant a b c j k := by
  unfold Q resultant
  ring

lemma remainder (hn : 2≤ N) (nz : a≠0)
    (ha : Size N 30 a) (hb : Size N 30 b) (hc : Size N 30 c)
    (hj : Size N 95 j) (hk : Size N 95 k)
    (n : ∀ t∈S,Q a b c t≠0)
    (p : ∀ t∈S,Q a b c t∣j*t+k) :
    Small N S.card ∨ (j=0 ∧ k=0) := by
  by_cases h : resultant a b c j k=0
  · by_cases nj : j=0
    · subst j
      have v : a*k^2=0 := by simpa [resultant] using h
      exact Or.inr ⟨rfl,by simpa using (mul_eq_zero.mp v).resolve_left nz⟩
    left
    refine few (a:=0) (b:=a*j) (c:=b*j-a*k) (Or.inr (mul_ne_zero nz nj))
      (pow_ne_zero 2 nj) ((hj.power 2).weaken hn (by decide)) ?_
    intro t ht
    have u := res_eq a b c j k t
    obtain ⟨w,hw⟩ := p t ht
    rw [h,add_zero,hw] at u
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (n t ht)
    linear_combination u
  left
  have w : Size N 256 (resultant a b c j k) :=
    (((ha.mul (hk.power 2)).sub ((hb.mul hj).mul hk) hn).add
      (hc.mul (hj.power 2)) hn).weaken hn (by decide)
  refine few (a:=a) (b:=b) (c:=c) (Or.inl nz) h w ?_
  intro t ht
  rw [show resultant a b c j k=j^2*Q a b c t-(j*t+k)*Q 0 (a*j) (b*j-a*k) t by
    rw [res_eq a b c j k t];ring]
  exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left (p t ht) _)

#print axioms res_eq
#print axioms remainder
end
end SigmaGraph

/-! A pseudo-division identity for a cubic over a nonzero denominator controls both divisibility and exact polynomial interpolation. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {a b c d e f g x y z r j k : ℤ} {A : ℤ → ℤ}
def P (d e f g t : ℤ) := d*t^3+e*t^2+f*t+g

def Fits (S : Finset ℤ) (A : ℤ → ℤ) : Prop :=
  ∃ H u w : ℚ, ∀ t∈S,(A t:ℚ)=quad H u w t

structure Data (N : ℕ) (S : Finset ℤ) (A : ℤ → ℤ) (a b c d e f g : ℤ) : Prop where
  hn : 2≤ N
  ha : Size N 30 a
  hb : Size N 30 b
  hc : Size N 30 c
  hd : Size N 30 d
  he : Size N 30 e
  hf : Size N 30 f
  hg : Size N 30 g
  nz : ∀ t∈S,Q a b c t≠0
  atPt : ∀ t∈S,A t*Q a b c t=P d e f g t

lemma Data.divide (s : Data N S A a b c d e f g) {l m n : ℤ} (z : k≠0)
    (r : ℤ → ℤ) (e₀ : ∀ t, k*P d e f g t=Q l m n t*Q a b c t+r t) :
    (∀ t∈S,Q a b c t∣r t) ∧ ((∀ t∈S,r t=0) → Fits S A) := by
  have p (t : ℤ) (ht : t∈S) : r t=Q a b c t*(k*A t-Q l m n t) := by
    have h := e₀ t
    rw [←s.atPt t ht] at h
    linear_combination -h
  refine ⟨fun t ht => ⟨_,p t ht⟩,fun h => ⟨l/k,m/k,n/k,fun t ht => ?_⟩⟩
  have m₀ : k*A t=Q l m n t :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((p t ht).symm.trans (h t ht))).resolve_left (s.nz t ht))
  have m₁ : (k:ℚ)*A t=l*(t:ℚ)^2+m*t+n := by unfold Q at m₀; exact_mod_cast m₀
  have nz : (k:ℚ)≠0 := by exact_mod_cast z
  unfold quad
  field_simp
  linear_combination m₁

#print axioms Data.divide
end
end SigmaGraph

/-! Many integral specializations of a cubic divided by a quadratic force an exact polynomial graph of degree at most two, with a proviso for constant denominators. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {a b c d e f g x y z r j k : ℤ} {A : ℤ → ℤ}
lemma Data.second (s : Data N S A a b c d e f g) (z : a≠0) :
    Small N S.card ∨ Fits S A := by
  let n := a*e-b*d
  let i := a^2*f-a*d*c-n*b
  let w := a^2*g-n*c
  have hn := s.hn
  have h : Size N 61 n := (s.ha.mul s.he).sub (s.hb.mul s.hd) hn
  have hi : Size N 95 i :=
    ((((s.ha.power 2).mul s.hf).sub ((s.ha.mul s.hd).mul s.hc) hn).sub
      (h.mul s.hb) hn).weaken hn (by decide)
  have hw : Size N 95 w :=
    (((s.ha.power 2).mul s.hg).sub (h.mul s.hc) hn).weaken hn (by decide)
  obtain ⟨u,v⟩ := s.divide (l:=0) (m:=a*d) (n:=n) (pow_ne_zero 2 z)
    (fun t => i*t+w) (by intro t; unfold Q P i w n; ring)
  rcases remainder hn z s.ha s.hb s.hc hi hw s.nz u with b|⟨p,q⟩
  · exact Or.inl b
  exact Or.inr (v (by intro t _;simp [p,q]))

lemma Data.first (s : Data N S A 0 b c d e f g) (z : b≠0) :
    Small N S.card ∨ Fits S A := by
  let l := b^2*d
  let m := b^2*e-b*c*d
  let n := b^2*f-b*c*e+c^2*d
  let w := b^3*g-n*c
  have hn := s.hn
  have h : Size N 92 n :=
    (((s.hb.power 2).mul s.hf).sub ((s.hb.mul s.hc).mul s.he) hn).add
      ((s.hc.power 2).mul s.hd) hn
  have hw : Size N 256 w :=
    (((s.hb.power 3).mul s.hg).sub (h.mul s.hc) hn).weaken hn (by decide)
  obtain ⟨u,v⟩ := s.divide (l:=l) (m:=m) (n:=n) (pow_ne_zero 3 z)
    (fun _ => w) (by intro t; unfold Q P w l m n; ring)
  by_cases p : w=0
  · exact Or.inr (v (fun _ _ => p))
  exact Or.inl (few (Or.inr z) p hw u)

theorem Data.alternative (s : Data N S A a b c d e f g)
    (constant_case : a=0 → b=0 → d=0) :
    Small N S.card ∨ Fits S A := by
  by_cases p : a=0
  case neg => exact s.second p
  by_cases q : b=0
  case neg => subst a;exact s.first q
  have w := constant_case p q
  subst a b d
  rcases S.eq_empty_or_nonempty with h|⟨t,ht⟩
  · exact Or.inl (Or.inl (by simp [h]))
  have z : c≠0 := by simpa [Q] using s.nz t ht
  exact Or.inr ((s.divide (l:=e) (m:=f) (n:=g) z (fun _ => 0)
    (by intro r;unfold P Q;ring)).2 (fun _ _ => rfl))

#print axioms Data.second
#print axioms Data.first
#print axioms Data.alternative
end
end SigmaGraph

/-! Clear the cube of the integer scale in the first transition. Its denominator cannot vanish at any positive integer base. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {x y u v w k m X Y A B t : ℤ}
structure Chart (N : ℕ) where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  k : ℤ
  w : ℤ
  m : ℤ
  hn : 2≤ N
  nz : m≠0
  hx : Size N 3 x
  hy : Size N 3 y
  hu : Size N 4 u
  hv : Size N 4 v
  hk : Size N 6 k
  hw : Size N 7 w
  hm : Size N 4 m

namespace Chart
variable (s : Chart N)

def a := s.m*(s.v^2-s.u^2)
def b := s.m^2*(2*s.y*s.v-2*s.x*s.u-s.u)
def c := s.m^3*(s.y^2-s.x^2-s.x-1)
def d := -s.w*s.v^2
def e := s.m*(s.u^2-s.k*s.v^2-2*s.w*s.y*s.v)
def f := s.m^2*(2*s.x*s.u+s.u-2*s.k*s.y*s.v-s.w*s.y^2)
def g := s.m^3*(s.x^2+s.x-s.k*s.y^2)

lemma const_case (ha : s.a=0) (hb : s.b=0) : s.d=0 := by
  have p := (mul_eq_zero.mp ha).resolve_left s.nz
  have q := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero 2 s.nz)
  have e : s.v=0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp p) with h|h
    · have r : (2*s.y-2*s.x-1)*s.u=0 := by rw [h] at q;linear_combination q
      rw [h]
      exact (mul_eq_zero.mp r).resolve_left (by omega)
    have r : (-2*s.y-2*s.x-1)*s.u=0 := by rw [h] at q;linear_combination q
    simp [h,(mul_eq_zero.mp r).resolve_left (by omega)]
  simp [d,e]

lemma value (px : s.m*X=s.m*s.x+s.u*t) (py : s.m*Y=s.m*s.y+s.v*t) :
    Q s.a s.b s.c t=s.m^3*(Y^2-X^2-X-1) := by
  unfold Q a b c
  linear_combination s.m*(s.m*X+(s.m*s.x+s.u*t)+s.m)*px -
    s.m*(s.m*Y+(s.m*s.y+s.v*t))*py

lemma den (hx : 0< X) (hy : 0< Y)
    (px : s.m*X=s.m*s.x+s.u*t) (py : s.m*Y=s.m*s.y+s.v*t) :
    Q s.a s.b s.c t≠0 := by
  rw [s.value px py]
  apply mul_ne_zero (pow_ne_zero 3 s.nz)
  rcases le_or_gt Y X with h|h
  · nlinarith
  nlinarith [show X+1≤ Y by omega]

end Chart

#print axioms Chart.const_case
#print axioms Chart.value
#print axioms Chart.den
end
end SigmaGraph

/-! Every integral specialization on the rational line satisfies the claimed cubic quotient, including at the reference point. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {x y u v w k m X Y A B t : ℤ}
namespace Chart
variable (s : Chart N)

lemma formula (px : s.m*X=s.m*s.x+s.u*t) (py : s.m*Y=s.m*s.y+s.v*t)
    (pk : s.m*(B-A)=s.m*s.k+s.w*t)
    (p : B*Y^2+1=(A+1)*(X^2+X+1)) :
    A*Q s.a s.b s.c t=P s.d s.e s.f s.g t := by
  rw [s.value px py]
  unfold P d e f g
  linear_combination s.m^3*p+s.m*(s.m*X+s.m*s.x+s.u*t+s.m)*px-
    (s.m*Y)^2*pk-(s.m*s.k+s.w*t)*(s.m*Y+s.m*s.y+s.v*t)*py

lemma pack {A : ℤ → ℤ} (h : ∀ t∈S, ∃ X Y B : ℤ, 0< X ∧ 0< Y ∧
      s.m*X=s.m*s.x+s.u*t ∧ s.m*Y=s.m*s.y+s.v*t ∧
      s.m*(B-A t)=s.m*s.k+s.w*t ∧ B*Y^2+1=(A t+1)*(X^2+X+1)) :
    Data N S A s.a s.b s.c s.d s.e s.f s.g := by
  have hn := s.hn
  have p := twoSize hn
  have z : Size N 0 1 := by simp [Size]
  refine ⟨hn,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (s.hm.mul ((s.hv.power 2).sub (s.hu.power 2) hn)).weaken hn (by decide)
  · exact ((s.hm.power 2).mul ((((p.mul s.hy).mul s.hv).sub
      ((p.mul s.hx).mul s.hu) hn).sub s.hu hn)).weaken hn (by decide)
  · exact ((s.hm.power 3).mul ((((s.hy.power 2).sub (s.hx.power 2) hn).sub
      s.hx hn).sub z hn)).weaken hn (by decide)
  · exact (s.hw.neg.mul (s.hv.power 2)).weaken hn (by decide)
  · exact (s.hm.mul (((s.hu.power 2).sub (s.hk.mul (s.hv.power 2)) hn).sub
      (((p.mul s.hw).mul s.hy).mul s.hv) hn)).weaken hn (by decide)
  · exact ((s.hm.power 2).mul (((((p.mul s.hx).mul s.hu).add s.hu hn).sub
      (((p.mul s.hk).mul s.hy).mul s.hv) hn).sub (s.hw.mul (s.hy.power 2)) hn)).weaken hn (by decide)
  · exact ((s.hm.power 3).mul (((s.hx.power 2).add s.hx hn).sub
      (s.hk.mul (s.hy.power 2)) hn)).weaken hn (by decide)
  · intro t ht
    obtain ⟨X,Y,B,hx,hy,px,py,_⟩ := h t ht
    exact s.den hx hy px py
  intro t ht
  obtain ⟨X,Y,B,_,_,px,py,pk,p⟩ := h t ht
  exact s.formula px py pk p

end Chart

#print axioms Chart.formula
#print axioms Chart.pack
end
end SigmaGraph

/-! Five points suffice to test the degree-four transition polynomial. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {x y a b u v h k H : ℚ}
open Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47583886fc5d1cd6d437f2e13443badd31c0e694/proofs/opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R2.H1.lean#L147-L157 (via LTS Wiki)
private lemma eq_zero_of_five_roots {P : Polynomial ℚ} (hdeg : P.natDegree ≤ 4)
    (R : Finset ℚ) (hcard : 5 ≤ R.card) (hroots : ∀ r ∈ R, P.IsRoot r) :
    P = 0 := by
  by_contra hne
  have hsub : R.val ⊆ P.roots := by
    intro r hr
    exact (Polynomial.mem_roots hne).mpr (hroots r (Finset.mem_def.mpr hr))
  have hle : R.val ≤ P.roots := (Multiset.le_iff_subset R.nodup).mpr hsub
  have hc1 : R.card ≤ P.roots.card := Multiset.card_le_card hle
  have hc2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega


lemma extend (p : 5≤ S.card)
    (e : ∀ t∈S, quad H k b t*(y+v*t)^2+1=(quad H h a t+1)*D (x+u*t)) :
    Panel x y a b u v h k H := by
  let F : Polynomial ℚ :=
    (C H*X^2+C k*X+C b)*(C y+C v*X)^2+1-
    (C H*X^2+C h*X+C a+1)*((C x+C u*X)^2+(C x+C u*X)+1)
  have b₁ : F.natDegree≤4 := by
    unfold F
    compute_degree!
  have ev (t : ℚ) : F.eval t=0 ↔
      quad H k b t*(y+v*t)^2+1=(quad H h a t+1)*D (x+u*t) := by
    simp [F,quad,D,sub_eq_zero]
  have r : 5≤(S.image (fun z : ℤ => (z:ℚ))).card := by
    rw [card_image_of_injective _ Int.cast_injective]
    exact p
  have z := eq_zero_of_five_roots b₁ _ r (by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact (ev j).mpr (e j hj))
  intro t
  exact (ev t).mp (by rw [z,eval_zero])

#print axioms extend
end
end SigmaGraph

/-! Four consecutive prime pairs and their natural integer height bounds in the quintic box. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
def Box (N : ℕ) (a q : ℕ → ℕ) : Prop :=
  (∀ i≤3, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
    a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) ∧
  (∀ i<3, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))

structure Series (N : ℕ) where
  a : ℕ → ℕ
  q : ℕ → ℕ
  mem : Box N a q

namespace Series
variable (r : Series N)

def step (i : ℕ) := (r.a i:ℤ)-r.a 0

lemma start (hn : 2≤ N) : Start r.q r.a := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have w := (r.mem.1 i hi).2.2.2.2.2.2.1
    omega
  · intro i hi
    obtain ⟨_,p,_,_,_,_,x,_⟩ := r.mem.1 i hi
    exact p.odd_of_ne_two (by omega)
  · exact fun i hi => (r.mem.1 i hi).2.2.2.2.1
  · intro i hi eq
    obtain ⟨p,t,k,_⟩ := r.mem.1 i hi.le
    have e := r.mem.2 i hi
    rw [←eq] at e
    have d : r.q i∣r.a i := by
      have z : r.a i+r.q i*((r.a i+1)*(r.q i+1))=r.q i*(r.a (i+1)*r.q i) := by
        linarith only [e]
      exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ⟨_,z⟩
    exact k ((Nat.prime_dvd_prime_iff_eq t p).mp d).symm
  · exact fun i hi => (r.mem.1 i hi).1.pos
  obtain ⟨p,_,_,_,_,w,_⟩ := r.mem.1 1 (by decide)
  exact p.odd_of_ne_two (by omega)

lemma sizes (hn : 2≤ N) (hi : i≤3) :
    Size N 3 (r.q i) ∧ Size N 5 (r.a i) := by
  obtain ⟨p,t,_,_,_,_,_,s⟩ := r.mem.1 i hi
  have u := (Nat.le_mul_of_pos_left _ p.pos).trans s
  have v := (Nat.le_mul_of_pos_right _ (pow_pos t.pos 2)).trans s
  have bound : r.q i≤ N^3 := by
    by_contra! e
    have w := Nat.pow_lt_pow_left e (by decide : 2≠0)
    rw [←pow_mul] at w
    exact w.not_ge (u.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  unfold Size
  rw [abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast And.intro bound v

lemma steps (hn : 2≤ N) (hi : i≤3) : Size N 6 (r.step i) :=
  (r.sizes hn hi).2.sub (r.sizes hn (i:=0) (by decide)).2 hn

end Series

#print axioms Series.start
#print axioms Series.sizes
#print axioms Series.steps
end
end SigmaGraph

/-! An integer parameter taken from one varying base clears every affine interpolation formula simultaneously. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
def moveQ (r s : Series N) (j : ℕ) : ℤ := (s.q j:ℤ)-r.q j
def shift (r s : Series N) (j : ℕ) : ℤ := s.step j-r.step j

structure Aligned (r s w : Series N) (m t : ℤ) : Prop where
  bases : ∀ i≤3, m*(w.q i:ℤ)=m*r.q i+moveQ r s i*t
  steps : ∀ i≤3, m*w.step i=m*r.step i+shift r s i*t

lemma line_chart (hn : 2≤ N) (hj : j≤3) (nz : moveQ r s j≠0)
    (e : ∀ t∈S,Aligned r s (F t) (moveQ r s j) t) :
    Small N S.card ∨ Fits S (fun t => (F t).a 0) := by
  have base (i : ℕ) (hi : i≤3) : Size N 4 (moveQ r s i) :=
    (s.sizes hn hi).1.sub (r.sizes hn hi).1 hn
  let C : Chart N :=
    ⟨r.q 0,r.q 1,moveQ r s 0,moveQ r s 1,r.step 1,shift r s 1,moveQ r s j,hn,nz,
    (r.sizes hn (i:=0) (by decide)).1,(r.sizes hn (i:=1) (by decide)).1,
    base 0 (by decide),base 1 (by decide),r.steps hn (by decide),
    (s.steps hn (i:=1) (by decide)).sub (r.steps hn (i:=1) (by decide)) hn,base j hj⟩
  refine (C.pack ?_).alternative C.const_case
  intro t ht
  have p := (F t).start hn
  have f := e t ht
  refine ⟨(F t).q 0,(F t).q 1,(F t).a 1,?_,?_,f.bases 0 (by decide),
    f.bases 1 (by decide),f.steps 1 (by decide),?_⟩
  · have u := p.big 0 (by decide)
    omega
  · have u := p.big 1 (by decide)
    omega
  exact_mod_cast (F t).mem.2 0 (by decide)

lemma fraction {x y z : ℤ} (n : m≠0) (e : m*x=m*y+z*t) :
    (x:ℚ)=y+(z:ℚ)/m*t := by
  have u : (m:ℚ)≠0 := by exact_mod_cast n
  have f : (m:ℚ)*x=m*y+z*t := by exact_mod_cast e
  field_simp
  linear_combination f

#print axioms line_chart
#print axioms fraction
end
end SigmaGraph

/-! The same quadratic term occurs in every cofactor. Five points then force a stationary base at every coordinate. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
lemma samples (hn : 2≤ N) (hj : j≤3) (nz : moveQ r s j≠0)
    (e : ∀ t∈S,Aligned r s (F t) (moveQ r s j) t) (o : 0∈S) (fr : F 0=r) :
    Small N S.card := by
  rcases line_chart hn hj nz e with z|⟨H,u,b,p⟩
  · exact z
  by_cases h : S.card≤4
  · exact Or.inl h
  let m := moveQ r s j
  let U (i : ℕ) := (moveQ r s i:ℚ)/m
  let J (i : ℕ) := u+(shift r s i:ℚ)/m
  have at₀ : b=r.a 0 := by simpa [fr,quad] using (p 0 o).symm
  have bases (t : ℤ) (ht : t∈S) (i : ℕ) (hi : i≤3) :
      ((F t).q i:ℚ)=r.q i+U i*t := by
    simpa only [Int.cast_natCast] using fraction nz ((e t ht).bases i hi)
  have cof (t : ℤ) (ht : t∈S) (i : ℕ) (hi : i≤3) :
      ((F t).a i:ℚ)=quad H (J i) (r.a i) t := by
    have y := fraction nz ((e t ht).steps i hi)
    have x := p t ht
    rw [at₀] at x
    unfold Series.step at y
    unfold quad J m at *
    push_cast at y x
    linear_combination x+y
  have w : Holds r.q r.a U J H := by
    intro i hi
    apply extend (S:=S) (by omega)
    intro t ht
    rw [←cof t ht i hi.le,←cof t ht _ hi,←bases t ht i hi.le,←bases t ht _ hi]
    unfold D
    exact_mod_cast (F t).mem.2 i hi
  have z := w.rigid (r.start hn) hj
  have n : (m:ℚ)≠0 := by exact_mod_cast nz
  exact (n ((div_eq_zero_iff.mp z).resolve_right n)).elim

#print axioms samples
end
end SigmaGraph

/-! The first three bases already pin the first cofactor in the quintic box. Matching all bases therefore recovers every entry. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
def Same (r s : Series N) : Prop := ∀ i≤3,r.q i=s.q i ∧ r.a i=s.a i

lemma recover_all (h : ∀ i≤3,r.q i=s.q i) : Same r s := by
  obtain ⟨_,_,_,_,_,_,nx,w⟩ := r.mem.1 0 (by decide)
  obtain ⟨_,py,_,_,my,_,ny,_⟩ := r.mem.1 1 (by decide)
  obtain ⟨_,pz,_,_,mz,_,nz,_⟩ := r.mem.1 2 (by decide)
  have b := (s.mem.1 0 (by decide)).2.2.2.2.2.2.2
  have f := s.mem.2 0 (by decide)
  have g := s.mem.2 1 (by decide)
  rw [←h 0 (by decide)] at b
  rw [←h 0 (by decide),←h 1 (by decide)] at f
  rw [←h 1 (by decide),←h 2 (by decide)] at g
  have t : r.a 0=s.a 0 :=
    SigmaShape.recover_unique nx ny nz py my pz mz w b
      (r.mem.2 0 (by decide)) (r.mem.2 1 (by decide)) f g
  intro i hi
  refine ⟨h i hi,?_⟩
  induction i with
  | zero => exact t
  | succ i ih =>
    have e := s.mem.2 i hi
    rw [←h i (by omega),←h _ hi,←ih (by omega)] at e
    have pos := (r.mem.1 (i+1) hi).2.1.pos
    exact Nat.eq_of_mul_eq_mul_right (pow_pos pos 2)
      (Nat.add_right_cancel ((r.mem.2 i hi).trans e.symm))

lemma Aligned.same {v : Series N} (n : m≠0)
    (p : Aligned r s w m t) (q : Aligned r s v m t) : Same w v := by
  apply recover_all
  intro i hi
  exact_mod_cast (mul_left_cancel₀ n ((p.bases i hi).trans (q.bases i hi).symm))

#print axioms recover_all
#print axioms Aligned.same
end
end SigmaGraph

/-! Enumerate a representative for each attained integer base displacement. This also handles lines of unrestricted rational height. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
theorem aligned_list (hn : 2≤ N) (hj : j≤3) (nz : moveQ r s j≠0) :
    ∃ T : Finset (Series N), Small N T.card ∧
      ∀ w, Aligned r s w (moveQ r s j) (moveQ r w j) → ∃ v∈T,Same w v := by
  let E (t : ℤ) := ∃ w,Aligned r s w (moveQ r s j) t
  have zero : Aligned r s r (moveQ r s j) 0 := by
    constructor <;> intros <;> simp
  let T := (Icc (-(N:ℤ)^4) ((N:ℤ)^4)).filter E
  let F (t : ℤ) := if t=0 then r else if h : E t then Classical.choose h else r
  have o : 0∈T := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp,by positivity⟩,r,zero⟩
  have f (t : ℤ) (ht : t∈T) : Aligned r s (F t) (moveQ r s j) t := by
    by_cases e : t=0
    · subst t
      simpa [F] using zero
    have ex := (mem_filter.mp ht).2
    unfold F
    simp only [e,ex,↓reduceIte,↓reduceDIte]
    exact Classical.choose_spec ex
  have b := samples hn hj nz f o (by simp [F])
  refine ⟨T.image F,b.mono card_image_le,fun w p => ?_⟩
  have u : Size N 4 (moveQ r w j) := (w.sizes hn hj).1.sub (r.sizes hn hj).1 hn
  have v : moveQ r w j∈T := mem_filter.mpr
    ⟨mem_Icc.mpr (abs_le.mp u),w,p⟩
  exact ⟨_,mem_image_of_mem F v,Aligned.same nz p (f _ v)⟩

#print axioms aligned_list
end
end SigmaGraph

/-! The observation keeps the four bases and the cofactor differences from the first row. It does not retain the first cofactor. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
abbrev Obs := Fin 4 × Bool → ℚ

def observe (a q : ℕ → ℕ) (i : Fin 4 × Bool) : ℚ :=
  if i.2 then (a i.1:ℚ)-a 0 else (q i.1:ℚ)

def Lives (p d : Obs) (r : Series N) : Prop :=
  ∃ t : ℚ,observe r.a r.q=p+t • d

variable {p d : Obs}

lemma aligned (hj : j≤3) (hr : Lives p d r) (hs : Lives p d s) (hw : Lives p d w) :
    Aligned r s w (moveQ r s j) (moveQ r w j) := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hs
  obtain ⟨z,hz⟩ := hw
  have col (i : Fin 4 × Bool) :
      ((s.q j:ℚ)-r.q j)*(observe w.a w.q i-observe r.a r.q i)=
      (observe s.a s.q i-observe r.a r.q i)*((w.q j:ℚ)-r.q j) := by
    let l : Fin 4 × Bool := (⟨j,Nat.lt_succ_of_le hj⟩,false)
    change (observe s.a s.q l-observe r.a r.q l)*(observe w.a w.q i-observe r.a r.q i)=
      (observe s.a s.q i-observe r.a r.q i)*(observe w.a w.q l-observe r.a r.q l)
    rw [hx,hy,hz]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro i hi
    apply Int.cast_injective (α:=ℚ)
    unfold moveQ
    push_cast
    have e := col (⟨i,Nat.lt_succ_of_le hi⟩,false)
    simp only [observe,Bool.false_eq_true,↓reduceIte] at e
    linear_combination e
  intro i hi
  apply Int.cast_injective (α:=ℚ)
  unfold moveQ shift Series.step
  push_cast
  have e := col (⟨i,Nat.lt_succ_of_le hi⟩,true)
  simp only [observe,↓reduceIte] at e
  linear_combination e

theorem lines (hn : 2≤ N) (p d : Obs) :
    ∃ T : Finset (Series N), Small N T.card ∧
      ∀ w, Lives p d w → ∃ v∈T,Same w v := by
  by_cases h : ∃ r : Series N,Lives p d r
  case neg => exact ⟨∅,Or.inl (by simp),fun w hw => (h ⟨w,hw⟩).elim⟩
  obtain ⟨r,hr⟩ := h
  by_cases b : ∃ s : Series N,Lives p d s ∧ ∃ j≤3,moveQ r s j≠0
  · obtain ⟨s,hs,j,hj,h⟩ := b
    obtain ⟨T,b,g⟩ := aligned_list hn hj h
    exact ⟨T,b,fun w hw => g w (aligned hj hr hs hw)⟩
  refine ⟨{r},Or.inl (by simp),fun w hw => ⟨r,mem_singleton_self _,?_⟩⟩
  apply recover_all
  intro i hi
  have e : moveQ r w i=0 := by_contra (fun ne => b ⟨w,hw,i,hi,ne⟩)
  exact_mod_cast sub_eq_zero.mp e

#print axioms aligned
#print axioms lines
end
end SigmaGraph

/-! Uniform small candidate sets for one affine line or for a finite collection of lines. Constants and direction vectors can depend on the box. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
def pair (a q : ℕ → ℕ) : ℤ × ℤ := ((q 1:ℤ)-q 0,(a 1:ℤ)-a 0)

theorem single (hn : 2≤ N) (p d : Obs) :
    ∃ T : Finset (ℤ × ℤ), Small N T.card ∧
      ∀ a q, Box N a q → (∃ t : ℚ,observe a q=p+t • d) → pair a q∈T := by
  obtain ⟨T,b,g⟩ := lines hn p d
  refine ⟨T.image (fun x => pair x.a x.q),b.mono card_image_le,fun a q h l => ?_⟩
  obtain ⟨y,hy,e⟩ := g ⟨a,q,h⟩ l
  have f : q 0=y.q 0 ∧ a 0=y.a 0 := e 0 (by decide)
  have k : q 1=y.q 1 ∧ a 1=y.a 1 := e 1 (by decide)
  exact mem_image.mpr ⟨y,hy,by simp [pair,f.1,f.2,k.1,k.2]⟩

def Covers (L : Finset (Obs × Obs)) (a q : ℕ → ℕ) : Prop :=
  ∃ l∈L,∃ t : ℚ,observe a q=l.1+t • l.2

theorem family {d : ℕ} (hd : 0< d) :
    ∃ C : ℕ, ∀ N≥2, ∀ L : Finset (Obs × Obs), ∃ T : Finset (ℤ × ℤ),
      T.card^d≤ L.card^d*(C*N) ∧ ∀ a q, Box N a q → Covers L a q → pair a q∈T := by
  obtain ⟨C,e⟩ := uniform hd
  refine ⟨C,fun N hn L => ?_⟩
  rcases L.eq_empty_or_nonempty with rfl|p
  · refine ⟨∅,le_of_eq (by simp [zero_pow hd.ne']),?_⟩
    simp [Covers]
  choose T h using fun l : Obs × Obs => single hn l.1 l.2
  obtain ⟨i,_,m⟩ := L.exists_max_image (fun j => (T j).card) p
  refine ⟨L.biUnion T,?_,?_⟩
  · have b : (L.biUnion T).card≤ L.card*(T i).card := by
      apply card_biUnion_le.trans
      simpa using (sum_le_sum m)
    apply (Nat.pow_le_pow_left b d).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (e N _ hn (h i).1)
  rintro a q u ⟨l,v,w⟩
  exact mem_biUnion.mpr ⟨l,v,(h l).2 a q u w⟩

#print axioms single
#print axioms family
end
end SigmaGraph

/-! Any covered window of three consecutive transitions suffices. A power saving for the number of lines yields a power saving for the common list of differences. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ}
theorem hit (h : ℕ) :
    ∃ B : ℕ, ∀ N≥ B, ∀ L : Finset (Obs × Obs), L.card^(h+1)≤ N^h →
      ∃ T : Finset (ℤ × ℤ), T.card^(3*h+2+1)≤ N^(3*h+2) ∧
      ∀ k : ℕ, ∀ a q : ℕ → ℕ,
      (∀ i≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
        a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) →
      (∀ i< k+1, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      (∃ j, j+3≤ k+1 ∧ Covers L (fun i => a (j+i)) (fun i => q (j+i))) →
      ∃ i< k,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈T := by
  obtain ⟨C,f⟩ := family (show 0<(h+1)*3 by omega)
  refine ⟨max C 2,fun N hn L l => ?_⟩
  obtain ⟨T,b,e⟩ := f N (by omega) L
  refine ⟨T,?_,?_⟩
  · rw [show 3*h+2+1=(h+1)*3 by omega,show 3*h+2=h*3+2 by omega]
    apply b.trans
    rw [pow_add,pow_mul L.card,pow_mul N, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left l 3) (Nat.mul_le_mul_right _ (by omega))
  rintro k a q u v ⟨j,hj,l⟩
  have w : Box N (fun i => a (j+i)) (fun i => q (j+i)) := by
    refine ⟨fun i hi => u (j+i) (by omega),?_⟩
    intro i hi
    simpa only [Nat.add_assoc] using v (j+i) (by omega)
  exact ⟨j,by omega,e _ _ w l⟩

#print axioms hit
end
end SigmaGraph

/-! Consecutive prime bases and consecutive prime cofactors are distinct in the quintic box. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j a b x y d h : ℕ}

structure Point (n a x : ℕ) : Prop where
  pa : a.Prime
  px : x.Prime
  ne : a≠x
  modx : x%3=2
  na : n< a
  nx : n< x
  size : a*x^2≤ n^5

lemma Point.small (p : Point n a x) : x< n^2 := by
  by_contra! v
  have u : n^5=n*(n^2)^2 := by ring
  have h := p.size
  rw [u] at h
  exact (Nat.mul_lt_mul_of_lt_of_le p.na (Nat.pow_le_pow_left v 2)
    (show 0< x^2 from pow_pos p.px.pos _)).not_ge h

lemma up (p : Point n a x) (r : SigmaShape.Link x y a b) : a*x^2< b*y^2 := by
  unfold SigmaShape.Link SigmaShape.tri at r
  have e : 0<(x+1)*(x+a) := Nat.mul_pos (by omega) (by have := p.px.pos;omega)
  nlinarith only [r,e]

lemma Point.base (p : Point n a x) (r : SigmaShape.Link x y a b) : x≠y := by
  rintro rfl
  unfold SigmaShape.Link SigmaShape.tri at r
  have e : a+x*((a+1)*(x+1))=x*(b*x) := by linarith only [r]
  have d : x∣a := (Nat.dvd_add_iff_left (dvd_mul_right x ((a+1)*(x+1)))).mpr
    (e.symm ▸ dvd_mul_right _ _)
  exact p.ne ((Nat.prime_dvd_prime_iff_eq p.px p.pa).mp d).symm

lemma impossible_gap (px : 1<x) (sh : 2<h) (sm : d^2<x+1)
    (eq : 2*x*h+h^2=x*(d+1)+1) : False := by
  have hd : h≤d := by
    by_contra! w
    have j := Nat.mul_le_mul_left x (show d+1≤h from by omega)
    nlinarith
  have small := (Nat.pow_le_pow_left hd 2).trans_lt sm
  have gt : 1<h^2 := by nlinarith
  have e : x*(d+1)=x*(2*h)+(h^2-1) := by
    rw [show x*(2*h)=2*x*h by ring]
    omega
  have z : x∣h^2-1 := (Nat.dvd_add_iff_right (dvd_mul_right x (2*h))).mpr
    (e ▸ dvd_mul_right _ (d+1))
  have := Nat.le_of_dvd (by omega) z
  omega

lemma Point.cofactor (p : Point n a x) (t : Point n b y) (r : SigmaShape.Link x y a b) :
    a≠b := by
  rintro rfl
  have g := up p r
  have xy : x< y := by
    by_contra! v
    exact g.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2))
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le xy.le
  have sh : 2< h := by have := t.modx;have := p.modx;omega
  unfold SigmaShape.Link SigmaShape.tri at r
  have e : (x+a)*(x+1)+a*x^2=a*(x+h)^2 := by linarith only [r]
  have j : a∣(x+a)*(x+1) := (Nat.dvd_add_iff_left (dvd_mul_right a (x^2))).mpr
    (e.symm ▸ dvd_mul_right _ ((x+h)^2))
  have m : ¬a∣x+a := by
    intro z
    exact p.ne ((Nat.prime_dvd_prime_iff_eq p.pa p.px).mp
      ((Nat.dvd_add_iff_left (dvd_refl a)).mpr z))
  obtain ⟨d,eq⟩ := (p.pa.dvd_mul.mp j).resolve_left m
  have lt : a*d< a*a := by
    rw [←eq,←sq]
    exact lt_of_le_of_lt p.small (Nat.pow_lt_pow_left p.na (by decide))
  have hd : 0< d := Nat.pos_of_ne_zero fun q => by rw [q,mul_zero] at eq;omega
  have sm : d^2< x+1 := by
    rw [sq,eq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left lt) hd
  apply impossible_gap p.px.one_lt sh sm
  apply Nat.eq_of_mul_eq_mul_left p.pa.pos
  nlinarith only [e,congrArg (fun z : ℕ => x*z) eq]

#print axioms Point.small
#print axioms up
#print axioms Point.base
#print axioms impossible_gap
#print axioms Point.cofactor
end
end SigmaRankOne

/-! Localize the integral coordinates by nonzero supported denominators. If every divisor of a supported integer is supported, the fraction field of the supports is closed under taking factors in this localization. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

variable {E : Type} [Field E] {S I : Subring E} {x y : E}
def loc (S I : Subring E) (h : S≤ I) : Subring E where
  carrier := {x | ∃ d∈S,d≠0 ∧ d*x∈I}
  zero_mem' := ⟨1,S.one_mem,one_ne_zero,by simp⟩
  one_mem' := ⟨1,S.one_mem,one_ne_zero,by simp⟩
  neg_mem' := by
    rintro x ⟨d,m,n,r⟩
    exact ⟨d,m,n,by rw [mul_neg];exact I.neg_mem r⟩
  add_mem' := by
    rintro x y ⟨d,m,n,r⟩ ⟨e,f,g,p⟩
    refine ⟨d*e,S.mul_mem m f,mul_ne_zero n g,?_⟩
    rw [show d*e*(x+y)=e*(d*x)+d*(e*y) by ring]
    exact I.add_mem (I.mul_mem (h f) r) (I.mul_mem (h m) p)
  mul_mem' := by
    rintro x y ⟨d,m,n,r⟩ ⟨e,f,g,p⟩
    refine ⟨d*e,S.mul_mem m f,mul_ne_zero n g,?_⟩
    rw [show d*e*(x*y)=d*x*(e*y) by ring]
    exact I.mul_mem r p

def frac (S : Subring E) : Subfield E where
  __ := loc S S le_rfl
  inv_mem' := by
    rintro x ⟨d,m,n,r⟩
    by_cases h : x=0
    · subst x
      exact ⟨1,S.one_mem,one_ne_zero,by simp⟩
    exact ⟨d*x,r,mul_ne_zero n h,by rw [mul_inv_cancel_right₀ h];exact m⟩

lemma into_loc (h : S≤ I) (u : x∈I) : x∈loc S I h :=
  ⟨1,S.one_mem,one_ne_zero,by rwa [one_mul]⟩

lemma into_frac (u : x∈S) : x∈frac S := into_loc le_rfl u

lemma loc_closed (h : S≤ I)
    (f : ∀ x y,x∈I → y∈I → x*y≠0 → x*y∈S → x∈S) :
    Closed (frac S) (loc S I h) := by
  constructor
  · rintro x ⟨d,m,n,r⟩
    exact ⟨d,m,n,h r⟩
  rintro x y ⟨d,m,n,r⟩ ⟨e,k,l,u⟩ v ⟨a,b,c,w⟩
  refine ⟨d,m,n,f (d*x) (a*(e*y)) r (I.mul_mem (h b) u) ?_ ?_⟩ <;>
    rw [show d*x*(a*(e*y))=d*e*(a*(x*y)) by ring]
  · exact mul_ne_zero (mul_ne_zero n l) (mul_ne_zero c v)
  exact S.mul_mem (S.mul_mem m k) w

#print axioms into_loc
#print axioms into_frac
#print axioms loc_closed
end
end SigmaArc

/-! A sequence of sample sizes is negligible when every fixed positive power grows at most linearly in the scale. These sequences form an ideal under domination, addition and pairwise products. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

structure Scale where
  B : ℕ → ℕ
  N : ℕ → ℕ
  n : ℕ → ℕ
  big : ∀ i,i+2≤ B i
  box : ∀ i,2≤ N i
  bound : ∀ i,N i≤ B i^25
  many : ∀ i,B i≤ n i^2

def Slow (w : Scale) (L : ℕ → ℕ) := ∀ d : ℕ,0< d → ∃ C : ℕ,∀ i,L i^d≤ C*w.B i

variable {w : Scale} {L M : ℕ → ℕ}

lemma Scale.two (w : Scale) (i : ℕ) : 2≤ w.B i := by have := w.big i;omega

lemma Scale.pos (w : Scale) (i : ℕ) : 0< w.n i := by
  by_contra! h
  have b := w.many i
  rw [Nat.eq_zero_of_le_zero h] at b
  have := w.two i
  simp at b
  omega

lemma Slow.const (w : Scale) (a : ℕ) : Slow w (fun _ => a) := by
  intro d _
  exact ⟨a^d,fun i => Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) (w.two i))⟩

lemma Slow.mono (p : Slow w L) (h : ∀ i,M i≤ L i) : Slow w M := by
  intro d e
  obtain ⟨C,f⟩ := p d e
  exact ⟨C,fun i => (Nat.pow_le_pow_left (h i) d).trans (f i)⟩

lemma Slow.max (p : Slow w L) (q : Slow w M) : Slow w (fun i => max (L i) (M i)) := by
  intro d e
  obtain ⟨C,f⟩ := p d e
  obtain ⟨D,g⟩ := q d e
  refine ⟨C+D,fun i => ?_⟩
  dsimp only
  rw [add_mul]
  rcases le_total (L i) (M i) with h|h
  · rw [max_eq_right h]
    exact (g i).trans (Nat.le_add_left _ _)
  rw [max_eq_left h]
  exact (f i).trans (Nat.le_add_right _ _)

lemma Slow.mul (p : Slow w L) (q : Slow w M) : Slow w (fun i => L i*M i) := by
  intro d e
  obtain ⟨C,f⟩ := p.max q (2*d) (by omega)
  refine ⟨C,fun i => le_trans ?_ (f i)⟩
  rw [pow_mul,sq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)) d

lemma Slow.add (p : Slow w L) (q : Slow w M) : Slow w (fun i => L i+M i) :=
  ((Slow.const w 2).mul (p.max q)).mono (fun i => by omega)

lemma Slow.few (p : Slow w L) : ∃ i,L i< w.n i := by
  obtain ⟨C,f⟩ := p 4 (by decide)
  have h := w.big C
  have s := w.many C
  refine ⟨C,?_⟩
  by_contra! m
  have a := (Nat.pow_le_pow_left (s.trans (Nat.pow_le_pow_left m 2)) 2)
  rw [←pow_mul] at a
  have b : w.B C*w.B C≤ C*w.B C := (sq _).symm.le.trans (a.trans (f C))
  exact (not_le.mpr (by omega : C< w.B C)) (Nat.le_of_mul_le_mul_right b (by omega))

#print axioms Scale.two
#print axioms Scale.pos
#print axioms Slow.const
#print axioms Slow.mono
#print axioms Slow.max
#print axioms Slow.mul
#print axioms Slow.add
#print axioms Slow.few
end
end SigmaArc

/-! Choose an ultrafilter on all individual samples avoiding every family of negligible exceptional sets. Fiberwise injections into small sets are impossible on a large event. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
variable {w : Scale}

abbrev Scale.Index (w : Scale) := Σ i,Fin (w.n i)

def negligibleFilter (w : Scale) : Filter w.Index where
  sets := {s | ∃ L : ∀ i,Finset (Fin (w.n i)),Slow w (fun i => (L i).card) ∧
    ∀ i j,j∉L i → (⟨i,j⟩ : w.Index)∈s}
  univ_sets := ⟨fun _ => ∅,by simpa using Slow.const w 0,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨L,h,p⟩ u
    exact ⟨L,h,fun i j e => u (p i j e)⟩
  inter_sets := by
    rintro s t ⟨L,h,p⟩ ⟨M,k,q⟩
    refine ⟨fun i => L i∪M i,(h.add k).mono (fun i => card_union_le _ _),?_⟩
    intro i j e
    exact ⟨p i j (fun g => e (mem_union_left _ g)),q i j (fun g => e (mem_union_right _ g))⟩

instance nb (w : Scale) : (negligibleFilter w).NeBot := by
  constructor
  intro e
  have g : (∅ : Set w.Index)∈negligibleFilter w := by rw [e];simp
  obtain ⟨L,h,p⟩ := g
  obtain ⟨i,k⟩ := h.few
  have eq : L i=univ := eq_univ_of_forall fun j => by_contra (p i j)
  rw [eq,card_univ,Fintype.card_fin] at k
  exact lt_irrefl _ k

abbrev Scale.ultra (w : Scale) := Ultrafilter.of (negligibleFilter w)
abbrev Scale.U (w : Scale) : Filter w.Index := ↑w.ultra
abbrev Scale.field (w : Scale) := Germ w.U ℚ

theorem excludes {β : Type} (L : ℕ → Finset β) (h : Slow w (fun i => (L i).card))
    (f : w.Index → β) (inj : ∀ i,Function.Injective (fun j => f ⟨i,j⟩)) :
    ¬∀ᶠ s in w.U,f s∈L s.1 := by
  apply Ultrafilter.eventually_not.mp
  apply Eventually.filter_mono (Ultrafilter.of_le (negligibleFilter w))
  let M (i : ℕ) : Finset (Fin (w.n i)) := univ.filter fun j => f ⟨i,j⟩∈L i
  refine ⟨M,h.mono ?_,fun i j u e => u (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  intro i
  exact card_le_card_of_injOn (fun j => f ⟨i,j⟩) (fun _ hj => (mem_filter.mp hj).2)
    (inj i).injOn

#print axioms nb
#print axioms excludes
end
end SigmaArc

/-! Finite supports, with negligible cardinality, and the homomorphism taking integer-valued functions to the sample field. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
variable {w : Scale} {f g : w.Index → ℤ}

def rational (w : Scale) : (w.Index → ℚ) →+* w.field := Germ.coeRingHom w.U

def integer (w : Scale) : (w.Index → ℤ) →+* w.field :=
  (rational w).comp (RingHom.pi fun s =>
    (Int.castRingHom ℚ).comp (Pi.evalRingHom (fun _ : w.Index => ℤ) s))

lemma rat_eq {F G : w.Index → ℚ} : rational w F=rational w G ↔ ∀ᶠ s in w.U,F s=G s :=
  Germ.coe_eq

lemma cast_lift (f : w.Index → ℤ) : integer w f=rational w (fun s => (f s : ℚ)) := rfl

lemma int_eq : integer w f=integer w g ↔ ∀ᶠ s in w.U,f s=g s := by
  rw [cast_lift,cast_lift,rat_eq]
  simp

lemma int_ne_zero : integer w f≠0 ↔ ∀ᶠ s in w.U,f s≠0 := by
  rw [←map_zero (integer w),Ne,int_eq,←Ultrafilter.eventually_not]
  rfl

def Listed {α : Type} (w : Scale) (F : w.Index → α) : Prop :=
  ∃ L : ℕ → Finset α, Slow w (fun i => (L i).card) ∧ ∀ᶠ s in w.U,F s∈L s.1

variable {α β γ : Type} {F : w.Index → α} {G : w.Index → β}

lemma Listed.comp (p : Listed w F) (u : α → β) : Listed w (fun s => u (F s)) := by
  obtain ⟨L,h,r⟩ := p
  refine ⟨fun i => (L i).image u,h.mono (fun _ => card_image_le),?_⟩
  exact r.mono fun s e => mem_image_of_mem _ e

lemma Listed.join (p : Listed w F) (q : Listed w G) (u : α → β → γ) :
    Listed w (fun s => u (F s) (G s)) := by
  obtain ⟨L,h,r⟩ := p
  obtain ⟨M,k,t⟩ := q
  refine ⟨fun i => (L i).image₂ u (M i),(h.mul k).mono (fun _ => card_image₂_le _ _ _),?_⟩
  filter_upwards [r,t] with s a b
  exact mem_image₂_of_mem a b

lemma Listed.of_index (w : Scale) (u : ℕ → α) : Listed w (fun s => u s.1) :=
  ⟨fun i => {u i},by simpa using Slow.const w 1,Eventually.of_forall fun _ => mem_singleton_self _⟩

lemma Listed.not_injective (p : Listed w F)
    (inj : ∀ i,Function.Injective (fun j => F ⟨i,j⟩)) : False := by
  obtain ⟨L,h,r⟩ := p
  exact excludes L h F inj r

#print axioms rat_eq
#print axioms cast_lift
#print axioms int_eq
#print axioms int_ne_zero
#print axioms Listed.comp
#print axioms Listed.join
#print axioms Listed.of_index
#print axioms Listed.not_injective
end
end SigmaArc

/-! The integer germs admitting negligible lists of polynomial height form a subring. The constant field consists of their fractions. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size)
variable {w : Scale} {f g : w.Index → ℤ}

def Bounded (w : Scale) (f : w.Index → ℤ) : Prop :=
  ∃ m : ℕ,∀ᶠ s in w.U,Size (w.B s.1) m (f s)

def supports (w : Scale) : Subring w.field where
  carrier := {x | ∃ f,integer w f=x ∧ Listed w f ∧ Bounded w f}
  zero_mem' := ⟨0,map_zero _,Listed.of_index w (fun _ => 0),0,
    Eventually.of_forall fun _ => by simp [Size]⟩
  one_mem' := ⟨1,map_one _,Listed.of_index w (fun _ => 1),0,
    Eventually.of_forall fun _ => by simp [Size]⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,h,m,p⟩
    exact ⟨-f,map_neg _ _,h.comp (-·),m,p.mono fun _ e => e.neg⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,h,m,p⟩ ⟨g,rfl,k,n,q⟩
    refine ⟨f+g,map_add _ _ _,h.join k (·+·),max m n+1,?_⟩
    filter_upwards [p,q] with s a b
    exact a.add b (w.two _)
  mul_mem' := by
    rintro _ _ ⟨f,rfl,h,m,p⟩ ⟨g,rfl,k,n,q⟩
    refine ⟨f*g,map_mul _ _ _,h.join k (·*·),m+n,?_⟩
    filter_upwards [p,q] with s a b
    exact a.mul b

lemma supports_le (w : Scale) : supports w≤(integer w).range := by
  rintro x ⟨f,h,_⟩
  exact ⟨f,h⟩

abbrev Scale.K (w : Scale) := frac (supports w)
abbrev Scale.J (w : Scale) := loc (supports w) (integer w).range (supports_le w)

lemma int_mem (f : w.Index → ℤ) : integer w f∈w.J :=
  into_loc (supports_le w) ⟨f,rfl⟩

lemma index_mem (F : ℕ → ℤ) {m : ℕ} (h : ∀ i,Size (w.B i) m (F i)) :
    integer w (fun s => F s.1)∈w.K :=
  into_frac ⟨_,rfl,Listed.of_index w F,m,Eventually.of_forall fun _ => h _⟩

lemma list_rep {x : w.field} (h : x∈w.K) :
    ∃ F : w.Index → ℚ,rational w F=x ∧ Listed w F := by
  obtain ⟨_,⟨g,rfl,k,_⟩,p,f,e,l,_⟩ := h
  refine ⟨fun s => (f s:ℚ)/g s,?_,l.join k (fun x y => (x:ℚ)/y)⟩
  change integer w f/integer w g=x
  rw [e,mul_div_cancel_left₀ _ p]

lemma outside {f : w.Index → ℤ}
    (h : ∀ i,Function.Injective (fun j => f ⟨i,j⟩)) : integer w f∉w.K := by
  intro p
  obtain ⟨F,e,L,r,k⟩ := list_rep p
  apply excludes L r (fun s => (f s:ℚ)) (fun i _ _ u => h i (Int.cast_injective u))
  filter_upwards [k,rat_eq.mp (e.trans (cast_lift f))] with s a b
  exact b ▸ a

#print axioms supports_le
#print axioms int_mem
#print axioms index_mem
#print axioms list_rep
#print axioms outside
end
end SigmaArc

/-! A negligible list can be replaced entry by entry by uniformly small finite lists, including the possible values of a signed divisor. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size)
variable {w : Scale} {f g : w.Index → ℤ}
lemma Slow.union {α β : Type} [DecidableEq β] {L : ℕ → Finset α} (h : Slow w (fun i => (L i).card))
    (M : ℕ → α → Finset β)
    (u : ∀ d : ℕ,0< d → ∃ C : ℕ,∀ i,∀ a∈L i,(M i a).card^d≤ C*w.B i) :
    Slow w (fun i => ((L i).biUnion (M i)).card) := by
  let D (i : ℕ) (a : α) := (M i a).card
  have r : Slow w (fun i => (L i).sup (D i)) := by
    intro d e
    obtain ⟨C,p⟩ := u d e
    refine ⟨C,fun i => ?_⟩
    dsimp only
    rcases (L i).eq_empty_or_nonempty with f|f
    · rw [f,sup_empty]
      simp [zero_pow e.ne']
    obtain ⟨a,b,g⟩ := exists_max_image (L i) (D i) f
    exact (Nat.pow_le_pow_left ((Finset.sup_le_iff (f:=D i)).mpr g) _).trans (p i a b)
  exact (h.mul r).mono (fun i => card_biUnion_le_card_mul _ _ _ fun _ e => le_sup (f:=D i) e)

def signed (a : ℤ) : Finset ℤ :=
  a.natAbs.divisors.image (fun m : ℕ => (m:ℤ)) ∪
    a.natAbs.divisors.image (fun m : ℕ => -(m:ℤ))

lemma signed_mem {a b : ℤ} (e : a∣b) (n : b≠0) : a∈signed b := by
  have h := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr e,Int.natAbs_ne_zero.mpr n⟩
  rcases Int.natAbs_eq a with u|u
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,u.symm⟩)
  exact mem_union_right _ (mem_image.mpr ⟨_,h,u.symm⟩)

lemma size_iff {N m : ℕ} {a : ℤ} : Size N m a ↔ a.natAbs≤ N^m := by
  unfold Size
  rw [←Int.natCast_natAbs]
  norm_cast

lemma signed_uniform (m d : ℕ) (hd : 0< d) :
    ∃ C : ℕ,∀ (B : ℕ) (a : ℤ),2≤ B → Size B m a → (signed a).card^d≤ C*B := by
  obtain ⟨M,k,h⟩ := SigmaGraph.FactorCounting.exists_card_divisors_pow_le
    (show 1≤ d*(m+1) by exact Nat.mul_pos hd (Nat.succ_pos m))
  refine ⟨2^d*M,fun B a b p => ?_⟩
  have f : a.natAbs.divisors.card^d≤ M*B := by
    by_contra! r
    have t := Nat.pow_lt_pow_left r (Nat.succ_ne_zero m)
    rw [mul_pow,←pow_mul] at t
    exact t.not_ge ((h _).trans (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero m) _)
      (size_iff.mp (p.weaken b (Nat.le_succ m)))))
  have j : (signed a).card≤2*a.natAbs.divisors.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  rw [mul_assoc]
  exact (Nat.pow_le_pow_left j d).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ f)

#print axioms Slow.union
#print axioms signed_mem
#print axioms size_iff
#print axioms signed_uniform
end
end SigmaArc

/-! A supported nonzero product of integral samples has supported factors. This supplies the required closure of the constant field. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size)
variable {w : Scale} {f g : w.Index → ℤ}
lemma support_factor {x y : w.field} (r : x∈(integer w).range) (s : y∈(integer w).range)
    (n : x*y≠0) (p : x*y∈supports w) : x∈supports w := by
  obtain ⟨f,rfl⟩ := r
  obtain ⟨g,rfl⟩ := s
  obtain ⟨b,e,⟨L,h,j⟩,m,k⟩ := p
  have nz := int_ne_zero.mp (show integer w b≠0 by rwa [e])
  rw [←map_mul] at e
  have event : ∀ᶠ z in w.U,b z∈L z.1 ∧ Size (w.B z.1) m (b z) ∧
      f z∣b z ∧ b z≠0 := by
    filter_upwards [j,k,int_eq.mp e,nz] with z a v d l
    exact ⟨a,v,⟨g z,d⟩,l⟩
  let M (i : ℕ) := (L i).filter (Size (w.B i) m)
  have slow : Slow w (fun i => (M i).card) := h.mono fun _ => card_filter_le _ _
  refine ⟨f,rfl,⟨fun i => (M i).biUnion signed,?_,?_⟩,m,?_⟩
  · refine slow.union (fun _ => signed) ?_
    intro d hd
    obtain ⟨C,u⟩ := signed_uniform m d hd
    exact ⟨C,fun i a ha => u _ _ (w.two i) (mem_filter.mp ha).2⟩
  · filter_upwards [event] with z a
    exact mem_biUnion.mpr ⟨b z,mem_filter.mpr ⟨a.1,a.2.1⟩,signed_mem a.2.2.1 a.2.2.2⟩
  filter_upwards [event] with z a
  exact size_iff.mpr ((Nat.le_of_dvd (Int.natAbs_pos.mpr a.2.2.2)
    (Int.natAbs_dvd_natAbs.mpr a.2.2.1)).trans (size_iff.mp a.2.1))

theorem Scale.closed (w : Scale) : Closed w.K w.J :=
  loc_closed (supports_le w) fun _ _ => support_factor

#print axioms support_factor
#print axioms Scale.closed
end
end SigmaArc

/-! Singularity transfers through a homomorphism from the product ring. Coefficients of linear combinations may vary arbitrarily over the samples. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size)
variable {w : Scale} {f g : w.Index → ℤ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma int_det (A : Matrix ι ι (w.Index → ℤ))
    (h : ∀ s,(Matrix.of fun i j => A i j s).det=0) :
    (Matrix.of fun i j => integer w (A i j)).det=0 := by
  have e : A.det=0 := by
    ext s
    have r := RingHom.map_det (Pi.evalRingHom (fun _ : w.Index => ℤ) s) A
    exact r.trans (h s)
  have u := RingHom.map_det (integer w) A
  rw [e,map_zero] at u
  exact u.symm

omit [DecidableEq ι] in
lemma int_span (c : ι → w.Index → ℚ) (A : ι → w.Index → ℤ) (f : w.Index → ℤ)
    (h : ∀ s, ∑ i,c i s*(A i s:ℚ)=(f s:ℚ)) :
    ∑ i,rational w (c i)*integer w (A i)=integer w f := by
  simp_rw [cast_lift,←map_mul]
  rw [←map_sum]
  apply congrArg
  funext s
  rw [Finset.sum_apply]
  exact h s

def fibre (f : w.Index → ℤ) (i : ℕ) (j : Fin (w.n i)) : ℤ := f ⟨i,j⟩

def HasSize (w : Scale) (m : ℕ) (f : w.Index → ℤ) := ∀ s,Size (w.B s.1) m (f s)

lemma selected {m : ℕ} (p : HasSize w m f) (F : ∀ i,Fin (w.n i)) :
    integer w (fun s => fibre f s.1 (F s.1))∈w.K :=
  index_mem (fun i => fibre f i (F i)) (fun i => p ⟨i,F i⟩)

#print axioms int_det
#print axioms int_span
#print axioms selected
end
end SigmaArc

/-! Every vanishing rectangle yields a dependence over the constant field. In each fiber, first select rows spanning all the monomial vectors. The selected entries therefore depend on the fiber index alone. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size)
variable {w : Scale} {f g : w.Index → ℤ}
variable {n m l k : ℕ}

theorem descent (x : HasSize w l f) (y : HasSize w k g)
    (p : ∀ i,Vanish n m (fibre f i) (fibre g i)) :
    Band w.K m (integer w f) (integer w g) := by
  let R (i : ℕ) (a : Fin (w.n i)) (j : Slots n m) : ℚ :=
    ↑(fibre f i a^j.1.val*fibre g i a^j.2.val)
  have opt (i : ℕ) :
      ∃ u : Slots n m → Fin (w.n i),∀ a,∃ c : Slots n m → ℚ,∀ j,
        ∑ b,c b*R i (u b) j=R i a j := by
    let _ : Nonempty (Fin (w.n i)) := ⟨⟨0,w.pos i⟩⟩
    exact rows (R i)
  choose u e using opt
  choose c d using fun s : w.Index => e s.1 s.2
  let A : Matrix (Slots n m) (Slots n m) (w.Index → ℤ) := Matrix.of fun b j s =>
    sample (fibre f s.1) (fibre g s.1) (u s.1) b j
  let M := Matrix.of fun b j => integer w (A b j)
  have b (i j : Slots n m) : M i j∈w.K := by
    let F := fun s : w.Index => fibre f s.1 (u s.1 i)
    let G := fun s : w.Index => fibre g s.1 (u s.1 i)
    change integer w (F^j.1.val*G^j.2.val)∈w.K
    rw [map_mul,map_pow,map_pow]
    exact w.K.mul_mem (w.K.pow_mem (selected x (fun r => u r i)) _)
      (w.K.pow_mem (selected y (fun r => u r i)) _)
  have z : M.det=0 := int_det A fun s => p s.1 (u s.1)
  let W (j : Slots n m) := (integer w f)^j.1.val*(integer w g)^j.2.val
  let C (b : Slots n m) := rational w fun s => c s b
  have q (j : Slots n m) : ∑ i,C i*M i j=W j := by
    unfold W
    rw [←map_pow,←map_pow,←map_mul]
    exact int_span (fun i s => c s i) (fun i => A i j) _ fun s => d s j
  obtain ⟨v,h,r⟩ := descend w.K M b z W C q
  exact band_of_kernel v h r

#print axioms descent
end
end SigmaArc

/-! Arithmetic facts at an individual sample. The factor 3 in three times a cofactor has odd valuation. Cubic and quadratic box bounds control the two prime coordinates. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}

def base (i : ℕ) (r : Series n) : ℤ := r.q i
def cofac (i : ℕ) (r : Series n) : ℤ := r.a i
def delta (i : ℕ) (r : Series n) : ℤ := base (i+1) r-base i r
def changeA (i : ℕ) (r : Series n) : ℤ := cofac (i+1) r-cofac i r

lemma nonsquare {a : ℕ} (h : a%12=1) (r : ℚ) : 3*(a:ℚ)*r^2≠4 := by
  intro e
  have f : IsSquare (3*a) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨3*(a:ℚ)*r/2,?_⟩
    push_cast
    linear_combination -(3*(a:ℚ)/4)*e
  obtain ⟨k,g⟩ := f
  have p : 3∣k*k := by rw [←g];exact dvd_mul_right _ _
  obtain ⟨u,rfl⟩ := (Nat.prime_three.dvd_mul.mp p).elim id id
  have b : a=3*(u*u) := by nlinarith only [g]
  omega

lemma point (r : Series n) (h : i≤3) : SigmaRankOne.Point n (r.a i) (r.q i) := by
  obtain ⟨a,b,c,_,d,e,f,g⟩ := r.mem.1 i h
  exact ⟨a,b,c,d,e,f,g⟩

lemma steps (r : Series n) (h : i<3) (b : 2≤ n) :
    6≤|delta i r| ∧ 1≤|changeA i r| := by
  have e := r.start b
  have z := (point r h.le).cofactor (point r h) (r.mem.2 i h)
  have g := e.ne i h
  obtain ⟨u,hu⟩ := e.odd i h.le
  obtain ⟨v,hv⟩ := e.odd (i+1) h
  have j := e.md i h.le
  have k := e.md (i+1) h
  have m : r.q i%6=5 := by omega
  have l : r.q (i+1)%6=5 := by omega
  unfold delta changeA base cofac
  constructor
  · rw [le_abs]
    clear hu hv j k
    omega
  exact Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_injective.ne z.symm))

lemma separation (r : Series n) (b : 2≤ n) :
    delta 1 r+delta 2 r=0 ∨ 6≤|delta 1 r+delta 2 r| := by
  have e := r.start b
  obtain ⟨u,hu⟩ := e.odd 1 (by decide)
  obtain ⟨v,hv⟩ := e.odd 3 (by decide)
  have j := e.md 1 (by decide)
  have k := e.md 3 (by decide)
  unfold delta base
  rw [le_abs]
  norm_num
  omega

lemma sizes (r : Series n) (h : i≤3) :
    r.q i≤ n^2 ∧ r.a i≤ n^3 := by
  have p := point r h
  refine ⟨p.small.le,?_⟩
  have e : r.a i*n^2≤ n^3*n^2 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.nx.le 2)).trans
      (p.size.trans (pow_add n 3 2).le)
  exact Nat.le_of_mul_le_mul_right e ((Nat.zero_le _).trans_lt p.small)

#print axioms nonsquare
#print axioms point
#print axioms steps
#print axioms separation
#print axioms sizes
end
end SigmaArc

/-! Transfer the signed gap bounds, the rational square obstruction and the transition laws to the sample field. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}

lemma abs_ge (h : ∀ᶠ s in w.U,(n:ℤ)≤|f s|) : (n:w.field)≤|integer w f| := by
  rw [le_abs,←map_natCast (integer w),←map_neg]
  have u := h.mono fun s e => le_abs.mp e
  rcases Ultrafilter.eventually_or.mp u with m|m
  · left
    rw [cast_lift,cast_lift]
    apply Germ.coe_le.mpr
    exact m.mono fun s e => Int.cast_le.mpr (by simpa)
  right
  rw [cast_lift,cast_lift]
  apply Germ.coe_le.mpr
  exact m.mono fun s e => Int.cast_le.mpr (by simpa)

lemma pos_lift (h : ∀ s,1< f s) : 1< integer w f := by
  rw [←map_one (integer w),cast_lift,cast_lift]
  exact Germ.coe_lt.mpr (Eventually.of_forall fun s => Int.cast_lt.mpr (h s))

lemma ns_lift (h : ∀ s,∀ r : ℚ,3*(f s:ℚ)*r^2≠4) :
    ∀ r : w.field,3*integer w f*r^2≠4 := by
  intro r
  induction r using Germ.inductionOn with
  | h r =>
    intro e
    have a : rational w (3*(fun s => (f s:ℚ))*r^2)=rational w 4 := by
      rw [map_mul,map_mul,map_ofNat,map_pow,map_ofNat]
      exact e
    obtain ⟨s,b⟩ := (rat_eq.mp a).exists
    exact h s (r s) (by simpa using b)

lemma gap_lift (h : ∀ s,6≤|f s|) (j : ∀ s,6≤|g s|)
    (u : ∀ s,f s+g s=0 ∨ 6≤|f s+g s|) :
    Gap (integer w f) (integer w g) := by
  refine ⟨abs_ge (n:=6) (Eventually.of_forall h),abs_ge (n:=6) (Eventually.of_forall j),?_⟩
  rw [←map_add]
  rcases (Ultrafilter.eventually_or (f:=w.ultra)).mp (Eventually.of_forall u) with l|l
  · left
    rw [←map_zero (integer w)]
    exact int_eq.mpr l
  exact Or.inr (abs_ge (n:=6) l)

lemma law_lift {a b : w.Index → ℤ} (h : ∀ s,b s*g s^2+1=(a s+1)*(f s^2+f s+1)) :
    Law (integer w f) (integer w g) (integer w a) (integer w b) := by
  have e : b*g^2+1=(a+1)*(f^2+f+1) := by
    funext s
    simpa only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply] using h s
  simpa only [Law,map_add,map_mul,map_pow,map_one] using congrArg (integer w) e

#print axioms abs_ge
#print axioms pos_lift
#print axioms ns_lift
#print axioms gap_lift
#print axioms law_lift
end
end SigmaArc

/-! A finite line need not come with small coefficients. Reconstruct its slope from two rows in each fiber. These rows always exist because the parameter is injective. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}

def Straight {α : Type} (t x : α → ℤ) : Prop :=
  ∃ u v : ℚ,∀ j,(x j:ℚ)=u*(t j:ℚ)+v

lemma Straight.cross {α : Type} {t x : α → ℤ} (p : Straight t x) (i j k : α) :
    (x k-x i)*(t j-t i)=(t k-t i)*(x j-x i) := by
  obtain ⟨a,b,e⟩ := p
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [e,e,e]
  ring

lemma Scale.second (w : Scale) (i : ℕ) : 1< w.n i := by
  by_contra! h
  have p := (w.many i).trans (Nat.pow_le_pow_left h 2)
  have := w.two i
  simp at p
  omega

lemma over_of_fibres
    (p : ∀ i,Straight (fibre f i) (fibre g i))
    (h : ∀ i,Function.Injective (fibre f i))
    (a : HasSize w n f) (b : HasSize w m g) :
    Over w.K (integer w f) (integer w g) := by
  let u (i : ℕ) : Fin (w.n i) := ⟨0,w.pos i⟩
  let v (i : ℕ) : Fin (w.n i) := ⟨1,w.second i⟩
  let A (s : w.Index) := fibre f s.1 (u s.1)
  let B (s : w.Index) := fibre f s.1 (v s.1)
  let C (s : w.Index) := fibre g s.1 (u s.1)
  let D (s : w.Index) := fibre g s.1 (v s.1)
  have neq : integer w B-integer w A≠0 := by
    rw [←map_sub,int_ne_zero]
    exact Eventually.of_forall fun s => sub_ne_zero.mpr ((h s.1).ne
      (show v s.1≠u s.1 by simp [v,u]))
  let r := (integer w D-integer w C)/(integer w B-integer w A)
  have rk : r∈w.K := w.K.div_mem (w.K.sub_mem (selected b v) (selected b u))
    (w.K.sub_mem (selected a v) (selected a u))
  refine ⟨⟨_,rk⟩,⟨_,w.K.sub_mem (selected b u) (w.K.mul_mem rk (selected a u))⟩,?_⟩
  change integer w g=r*integer w f+(integer w C-r*integer w A)
  have e : (g-C)*(B-A)=(f-A)*(D-C) := funext fun s => (p s.1).cross (u s.1) (v s.1) s.2
  have z := congrArg (integer w) e
  simp only [map_mul,map_sub] at z
  unfold r
  field_simp
  linear_combination z

#print axioms Straight.cross
#print axioms Scale.second
#print axioms over_of_fibres
end
end SigmaArc

/-! A vector affine over the constant field puts individual rational samples on a negligible collection of rational lines. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}

variable {ι α : Type} [Fintype ι]

omit [Fintype ι] in
lemma Slow.product (x : ι → ℕ → ℕ) (p : ∀ i,Slow w (x i)) (s : Finset ι) :
    Slow w (fun k => ∏ j∈s,x j k) := by
  induction s using Finset.induction_on with
  | empty => simpa using Slow.const w 1
  | @insert i s h b =>
    simp_rw [prod_insert h]
    exact (p i).mul b

lemma Listed.vector {F : ι → w.Index → α} (p : ∀ i,Listed w (F i)) :
    Listed w (fun s i => F i s) := by
  unfold Listed at p
  choose L h e using p
  refine ⟨fun k => Fintype.piFinset (fun i => L i k),?_,?_⟩
  · simp_rw [Fintype.card_piFinset]
    exact Slow.product _ h _
  exact (eventually_all.mpr e).mono fun _ a => Fintype.mem_piFinset.mpr a

lemma straight_rep {t : w.field} {F : w.Index → ℚ} (h : Over w.K t (rational w F))
    (T : w.Index → ℚ) (b : rational w T=t) :
    ∃ U V : w.Index → ℚ,Listed w U ∧ Listed w V ∧ ∀ᶠ s in w.U,F s=V s+T s*U s := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨U,hu,m⟩ := list_rep u.property
  obtain ⟨V,hv,n⟩ := list_rep v.property
  refine ⟨U,V,m,n,?_⟩
  have r : rational w F=rational w (V+T*U) := by
    rw [e,map_add,map_mul,hu,hv,b]
    ring
  exact rat_eq.mp r

lemma line_rep {T : w.Index → ℚ} {F : ι → w.Index → ℚ}
    (h : ∀ i,Over w.K (rational w T) (rational w (F i))) :
    ∃ L : ℕ → Finset ((ι → ℚ) × (ι → ℚ)),Slow w (fun i => (L i).card) ∧
      ∀ᶠ s in w.U,∃ l∈L s.1,(fun i => F i s)=l.1+T s • l.2 := by
  choose U V m n e using fun i => straight_rep (h i) T rfl
  obtain ⟨L,k,p⟩ := (Listed.vector n).join (Listed.vector m) Prod.mk
  refine ⟨L,k,?_⟩
  filter_upwards [p,eventually_all.mpr e] with s a b
  exact ⟨_,a,funext (b ·)⟩

lemma outside_pair (h : ∀ i,Function.Injective (fun j => (f ⟨i,j⟩,g ⟨i,j⟩))) :
    integer w f∉w.K ∨ integer w g∉w.K := by
  by_contra! e
  obtain ⟨F,a,u⟩ := list_rep e.1
  obtain ⟨G,b,v⟩ := list_rep e.2
  obtain ⟨L,k,r⟩ := u.join v Prod.mk
  apply excludes L k (fun s => ((f s:ℚ),(g s:ℚ))) (fun i _ _ t => h i (by simpa using t))
  filter_upwards [r,rat_eq.mp (a.trans (cast_lift f)),rat_eq.mp (b.trans (cast_lift g))]
    with s j p q
  simpa only [p,q] using j

#print axioms Slow.product
#print axioms Listed.vector
#print axioms straight_rep
#print axioms line_rep
#print axioms outside_pair
end
end SigmaArc

/-! Apply the four-base affine-line estimate with its uniform divisor bound. Negligibly many lines cannot contain samples with an injective first pair of successive differences. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}
open SigmaGraph (Obs observe pair)

abbrev Scale.Records (w : Scale) := ∀ s : w.Index,Series (w.N s.1)

def view (A : w.Records) (j : Fin 4 × Bool) (s : w.Index) : ℚ :=
  observe (A s).a (A s).q j

def firstPair (A : w.Records) (s : w.Index) : ℤ × ℤ := pair (A s).a (A s).q

lemma small_scale (w : Scale) (d : ℕ) (h : 0< d) :
    ∃ C : ℕ,∀ i l,SigmaGraph.Small (w.N i) l → l^d≤ C*w.B i := by
  obtain ⟨C,p⟩ := SigmaGraph.uniform (d:=d*25) (by omega)
  refine ⟨C,fun i l s => ?_⟩
  by_contra! e
  have f := Nat.pow_lt_pow_left e (by decide : 25≠0)
  rw [mul_pow,←pow_mul] at f
  exact f.not_ge ((p _ _ (w.box i) s).trans (Nat.mul_le_mul (Nat.le_self_pow
    (by decide) _) (w.bound i)))

theorem collection (A : w.Records) (T : w.Index → ℚ)
    (e : ∀ j,Over w.K (rational w T) (rational w (view A j))) :
    Listed w (firstPair A) := by
  obtain ⟨L,h,p⟩ := line_rep e
  choose M b using fun i (l : Obs × Obs) => SigmaGraph.single (w.box i) l.1 l.2
  refine ⟨fun i => (L i).biUnion (M i),h.union M ?_,?_⟩
  · intro d u
    obtain ⟨C,r⟩ := small_scale w d u
    exact ⟨C,fun i l _ => r i _ (b i l).1⟩
  filter_upwards [p] with s a
  obtain ⟨l,k,u⟩ := a
  exact mem_biUnion.mpr ⟨l,k,(b s.1 l).2 _ _ (A s).mem ⟨T s,u⟩⟩

variable {E : Type} [Field E] {K : Subfield E} {t x y : E}

lemma Over.sub (p : Over K t x) (q : Over K t y) : Over K t (x-y) := by
  obtain ⟨u,v,rfl⟩ := p
  obtain ⟨a,b,rfl⟩ := q
  exact ⟨u-a,v-b,by simp;ring⟩

lemma Over.shift {X : ℕ → E} (p : ∀ j<3,Over K t (X (j+1)-X j)) (h : i≤3) :
    Over K t (X i-X 0) := by
  induction i with
  | zero => exact ⟨0,0,by simp⟩
  | succ i ih =>
    have r := ih (by omega)
    obtain ⟨a,b,e⟩ := r
    obtain ⟨u,v,f⟩ := p i h
    refine ⟨a+u,b+v,?_⟩
    simp only [Subfield.coe_add]
    linear_combination e+f

#print axioms small_scale
#print axioms collection
#print axioms Over.sub
#print axioms Over.shift
end
end SigmaArc

/-! The affine differences propagate any one affine base value to all four observed bases. The collection bound rules this out. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}
def bases (A : w.Records) (i : ℕ) := integer w fun s => base i (A s)
def cofactors (A : w.Records) (i : ℕ) := integer w fun s => cofac i (A s)

lemma view_base (A : w.Records) (j : Fin 4) :
    rational w (view A (j,false))=bases A j.val := by
  unfold bases
  rw [cast_lift]
  apply congrArg
  funext s
  simp [view,SigmaGraph.observe,base]

lemma view_cofac (A : w.Records) (j : Fin 4) :
    rational w (view A (j,true))=cofactors A j.val-cofactors A 0 := by
  unfold cofactors
  rw [cast_lift,cast_lift,←map_sub]
  apply congrArg
  funext s
  simp [view,SigmaGraph.observe,cofac]

theorem unseen (A : w.Records) (t : w.Index → ℤ)
    (p : ∀ j<3,Over w.K (integer w t) (bases A (j+1)-bases A j))
    (q : ∀ j<3,Over w.K (integer w t) (cofactors A (j+1)-cofactors A j))
    (k : ∀ r,Function.Injective (fun s => firstPair A ⟨r,s⟩))
    (u : i≤3) : ¬Over w.K (integer w t) (bases A i) := by
  intro e
  apply Listed.not_injective (F:=firstPair A) _ k
  apply collection A (fun s => (t s:ℚ))
  rintro ⟨j,b⟩
  rw [←cast_lift]
  cases b with
  | true =>
    rw [view_cofac]
    exact Over.shift q (Nat.le_of_lt_succ j.isLt)
  | false =>
    rw [view_base]
    have a := (Over.shift p u).sub (Over.shift p (Nat.le_of_lt_succ j.isLt))
    have r := e.sub a
    rwa [show bases A i-(bases A i-bases A 0-(bases A j-bases A 0))=bases A j by ring] at r

lemma bases_diff (A : w.Records) (i : ℕ) :
    bases A (i+1)-bases A i=integer w (fun s => delta i (A s)) :=
  (map_sub (integer w) _ _).symm

lemma cofactors_diff (A : w.Records) (i : ℕ) :
    cofactors A (i+1)-cofactors A i=integer w (fun s => changeA i (A s)) :=
  (map_sub (integer w) _ _).symm

#print axioms view_base
#print axioms view_cofac
#print axioms unseen
#print axioms bases_diff
#print axioms cofactors_diff
end
end SigmaArc

/-! A packet is a finite family in one local parameter with all the arithmetic coordinates tracked at the same prime. A putative sequence of large packets gives data on a scale. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}

def stepPair (i : ℕ) (r : Series n) := (delta i r,changeA i r)

structure Packet (B N n : ℕ) where
  r : Fin n → Series N
  t : Fin n → ℤ
  p : ℕ
  size : ∀ j,Size B 75 (t j)
  inject : Function.Injective t
  pairs : ∀ i<3,Function.Injective (stepPair i ∘ r)
  h : ∀ i<3,Straight t (delta i ∘ r)
  k : ∀ i<3,Straight t (changeA i ∘ r)
  patch : Patch B p t
  q : ∀ i≤3,Trace p t (base i ∘ r)
  a : ∀ i≤3,Trace p t (cofac i ∘ r)

abbrev Scale.Packets (w : Scale) := ∀ k,Packet (w.B k) (w.N k) (w.n k)

def entries (P : w.Packets) : w.Records := fun s => (P s.1).r s.2
def param (P : w.Packets) (s : w.Index) := (P s.1).t s.2

def Tracks (P : w.Packets) (f : w.Index → ℤ) :=
  ∀ k,Trace (P k).p (P k).t (fibre f k)

lemma box_sizes {B N : ℕ} (r : Series N) (b : N≤ B^25) (h : i≤3) :
    Size B 50 (base i r) ∧ Size B 75 (cofac i r) := by
  obtain ⟨e,f⟩ := sizes r h
  rw [size_iff,size_iff]
  unfold base cofac
  simp only [Int.natAbs_natCast]
  constructor
  · exact e.trans ((Nat.pow_le_pow_left b 2).trans (pow_mul B 25 2).symm.le)
  exact f.trans ((Nat.pow_le_pow_left b 3).trans (pow_mul B 25 3).symm.le)

lemma little {B N : ℕ} (r : Series N) (b : N≤ B^25) (h : i≤3) :
    Size B 42 (base i r) ∨ Size B 42 (cofac i r) := by
  rw [size_iff,size_iff]
  unfold base cofac
  simp only [Int.natAbs_natCast]
  by_contra! e
  have p := (point r h).size.trans (Nat.pow_le_pow_left b 5)
  have j := Nat.mul_lt_mul_of_lt_of_le e.2 (Nat.pow_le_pow_left e.1.le 2)
    (pow_pos (point r h).px.pos 2)
  have g : (B^25)^5≤ B^42*(B^42)^2 := by
    rw [←pow_mul,←pow_mul,←pow_add]
    have a : 0< B := by
      by_contra! t
      have u := p
      rw [Nat.eq_zero_of_le_zero t] at u
      have z := Nat.mul_pos (point r h).pa.pos (pow_pos (point r h).px.pos 2)
      norm_num at u
      omega
    exact Nat.pow_le_pow_right a (by decide)
  exact j.not_ge (p.trans g)

#print axioms box_sizes
#print axioms little
end
end SigmaArc

/-! Restrict to the event where one coordinate is small. A fiber containing such rows is retracted onto them. In an empty fiber, use a zero coordinate. The two resulting germs are unchanged. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}
variable {P : w.Packets}

lemma vanishing_small (u : Tracks P f) (v : Tracks P g)
    (a : ∀ᶠ s in w.U,Size (w.B s.1) 42 (f s)) (b : HasSize w 75 g) :
    Band w.K 2 (integer w f) (integer w g) := by
  let good (i : ℕ) (j : Fin (w.n i)) := Size (w.B i) 42 (fibre f i j)
  let R (i : ℕ) (j : Fin (w.n i)) :=
    if good i j then j else if h : ∃ l,good i l then h.choose else j
  let F (s : w.Index) :=
    if ∃ l,good s.1 l then fibre f s.1 (R s.1 s.2) else 0
  let G (s : w.Index) := fibre g s.1 (R s.1 s.2)
  have fe : integer w F=integer w f := by
    apply int_eq.mpr
    filter_upwards [a] with s e
    have h : good s.1 s.2 := e
    have k : ∃ l,good s.1 l := ⟨_,h⟩
    simp [F,k,R,h,fibre]
  have ge : integer w G=integer w g := by
    apply int_eq.mpr
    filter_upwards [a] with s e
    have h : good s.1 s.2 := e
    simp [G,R,h,fibre]
  have fs : HasSize w 42 F := by
    rintro ⟨i,j⟩
    by_cases h : ∃ l,good i l
    · simp only [F,h,↓reduceIte]
      change good i (R i j)
      by_cases k : good i j
      · simp [R,k]
      simpa [R,k,h] using h.choose_spec
    simp [F,h,Size]
  have gs : HasSize w 75 G := fun s => b ⟨s.1,R s.1 s.2⟩
  rw [←fe,←ge]
  apply descent fs gs
  intro i
  have patch : Patch (w.B i) (P i).p ((P i).t ∘ R i) := by
    obtain ⟨l,h,k,r,e⟩ := (P i).patch
    exact ⟨l,h,k,r,fun _ => e _⟩
  have q : Trace (P i).p ((P i).t ∘ R i) (fibre F i) := by
    by_cases h : ∃ l,good i l
    · have e : fibre F i=fibre f i ∘ R i := by funext j;simp [fibre,F,h]
      rw [e]
      exact (u i).pull _
    have e : fibre F i=fun _ => 0 := by funext j;simp [fibre,F,h]
    rw [e]
    exact Trace.const _ _ _
  exact patch.small q ((v i).pull (R i)) (fun j => fs ⟨i,j⟩) (fun j => gs ⟨i,j⟩)

lemma vanishing_base (u : Tracks P f) (v : Tracks P g)
    (a : HasSize w 50 f) (b : HasSize w 75 g) :
    Band w.K 3 (integer w f) (integer w g) :=
  descent a b fun i => (P i).patch.base (u i) (v i)
    (fun j => a ⟨i,j⟩) (fun j => b ⟨i,j⟩)

#print axioms vanishing_small
#print axioms vanishing_base
end
end SigmaArc

/-! The uniform archimedean estimates give a width-three band at every base and width two at at least one member of every prime pair. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}
variable {P : w.Packets}

abbrev chartT (P : w.Packets) := integer w (param P)
abbrev chartQ (P : w.Packets) := bases (entries P)
abbrev chartA (P : w.Packets) := cofactors (entries P)

lemma chart_repr {y : w.field} (h : Seen (chartT P) (chartQ P) (chartA P) y) :
    ∃ f,integer w f=y ∧ Tracks P f ∧ HasSize w 75 f := by
  rcases h with rfl|⟨j,b,rfl|rfl⟩
  · exact ⟨param P,rfl,fun i => Trace.param _ _,fun s => (P s.1).size s.2⟩
  · exact ⟨fun s => base j (entries P s),rfl,fun i => (P i).q j b,
      fun s => (box_sizes (entries P s) (w.bound s.1) b).1.weaken (w.two _) (by decide)⟩
  exact ⟨fun s => cofac j (entries P s),rfl,fun i => (P i).a j b,
    fun s => (box_sizes (entries P s) (w.bound s.1) b).2⟩

lemma chart_narrow (u : Tracks P f)
    (a : ∀ᶠ s in w.U,Size (w.B s.1) 42 (f s)) :
    Narrow w.K (chartT P) (chartQ P) (chartA P) (integer w f) := by
  intro y h
  obtain ⟨g,rfl,v,b⟩ := chart_repr h
  exact vanishing_small u v a b

theorem chart_choice (P : w.Packets) (h : i≤3) :
    Narrow w.K (chartT P) (chartQ P) (chartA P) (chartQ P i) ∨
    Narrow w.K (chartT P) (chartQ P) (chartA P) (chartA P i) := by
  have e := (Ultrafilter.eventually_or (f:=w.ultra)).mp
    (Eventually.of_forall fun s => little (entries P s) (w.bound s.1) h)
  rcases e with e|e
  · exact Or.inl (chart_narrow (P:=P) (f:=fun s => base i (entries P s))
      (fun j => (P j).q i h) e)
  exact Or.inr (chart_narrow (P:=P) (f:=fun s => cofac i (entries P s))
    (fun j => (P j).a i h) e)

theorem chart_wide (P : w.Packets) (h : i≤3) (y : w.field)
    (k : Seen (chartT P) (chartQ P) (chartA P) y) : Band w.K 3 (chartQ P i) y := by
  obtain ⟨g,rfl,v,b⟩ := chart_repr k
  exact vanishing_base (f:=fun s => base i (entries P s)) (fun j => (P j).q i h) v
    (fun s => (box_sizes (entries P s) (w.bound s.1) h).1) b

#print axioms chart_repr
#print axioms chart_narrow
#print axioms chart_choice
#print axioms chart_wide
end
end SigmaArc

/-! The lifted numbers satisfy all hypotheses of the polynomial obstruction. In particular, pairwise distinct differences force the required motion in every edge. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open Filter
open SigmaGraph (Size Series)
variable {w : Scale} {f g : w.Index → ℤ} {n m i : ℕ}
variable {P : w.Packets}
lemma chart_h (P : w.Packets) (h : i<3) :
    Over w.K (chartT P) (chartQ P (i+1)-chartQ P i) := by
  rw [chartQ,bases_diff]
  refine over_of_fibres (n:=75) (m:=max 50 50+1) (fun k => (P k).h i h)
    (fun k => (P k).inject) (fun s => (P s.1).size s.2) ?_
  exact fun s => (box_sizes (entries P s) (w.bound s.1) h).1.sub
    (box_sizes (entries P s) (w.bound s.1) h.le).1 (w.two _)

lemma chart_k (P : w.Packets) (h : i<3) :
    Over w.K (chartT P) (chartA P (i+1)-chartA P i) := by
  rw [chartA,cofactors_diff]
  refine over_of_fibres (n:=75) (m:=max 75 75+1) (fun k => (P k).k i h)
    (fun k => (P k).inject) (fun s => (P s.1).size s.2) ?_
  exact fun s => (box_sizes (entries P s) (w.bound s.1) h).2.sub
    (box_sizes (entries P s) (w.bound s.1) h.le).2 (w.two _)

theorem construction (P : w.Packets) :
    Pattern w.K w.J (chartT P) (chartQ P) (chartA P) := by
  refine ⟨w.closed,?_,outside (fun i => (P i).inject),?_,?_,?_,?_,
    fun _ => chart_h P,fun _ => chart_k P,?_,?_,?_,fun _ => chart_choice P,
    fun _ => chart_wide P⟩
  · intro x h
    obtain ⟨f,rfl,_⟩ := chart_repr h
    exact int_mem _
  · exact fun _ h => unseen (entries P) (param P) (fun _ => chart_h P) (fun _ => chart_k P)
      (fun i => (P i).pairs 0 (by decide)) h
  · intro j hj
    apply pos_lift
    intro s
    unfold cofac
    exact_mod_cast (point (entries P s) hj).pa.one_lt
  · intro j hj
    apply ns_lift
    intro s r
    unfold cofac
    rw [Int.cast_natCast]
    exact nonsquare ((entries P s).mem.1 j hj).2.2.2.1 r
  · intro j hj
    apply law_lift
    intro s
    unfold base cofac
    exact_mod_cast (entries P s).mem.2 j hj
  · intro j hj
    rw [chartQ,chartA,bases_diff,cofactors_diff]
    exact outside_pair (fun i => (P i).pairs j hj)
  · intro j hj
    rw [chartA,cofactors_diff]
    exact abs_ge (n:=1) (Eventually.of_forall fun s => (steps (entries P s) hj (w.box s.1)).2)
  rw [chartQ,bases_diff _ 1,bases_diff _ 2]
  exact gap_lift (fun s => (steps (entries P s) (by decide) (w.box s.1)).1)
    (fun s => (steps (entries P s) (by decide) (w.box s.1)).1)
    (fun s => separation (entries P s) (w.box s.1))

theorem packet_bound :
    ∃ C : ℕ,∀ B≥ C,∀ N≥2,N≤ B^25 → ∀ n : ℕ,Packet B N n → n^2< B := by
  by_contra! e
  choose B b N u l m r a using fun i => e (i+2)
  let w : Scale := ⟨B,N,m,b,u,l,a⟩
  exact (construction (w:=w) r).impossible

#print axioms chart_h
#print axioms chart_k
#print axioms construction
#print axioms packet_bound
end
end SigmaArc

/-! Choose a derivative that witnesses a simple root after specialization. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

abbrev Param (d : ℕ) := MvPolynomial (Fin d) ℤ
abbrev Family (d : ℕ) := Polynomial (Param d)
def spec (Q : Family d) (w : Fin d → ℤ) := Q.map (eval w)
def value (Q : Family d) (w : Fin d → ℤ) (x : ℤ) := (spec Q w).eval x
def slope (Q : Family d) (w : Fin d → ℤ) (x : ℤ) := (spec Q w).derivative.eval x

def Simple (Q : Family d) (w : Fin d → ℤ) (x : ℤ) :=
  value Q w x=0 ∧ slope Q w x≠0

lemma derivatives (Q : Family d) :
    ∃ A : Finset (Family d), ∀ w x, spec Q w≠0 → value Q w x=0 →
      ∃ P∈A,Simple P w x := by
  induction h : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hn : Q.natDegree=0
    · refine ⟨∅,?_⟩
      intro w x ne z
      have m : (spec Q w).natDegree=0 :=
        Nat.eq_zero_of_le_zero ((Polynomial.natDegree_map_le).trans_eq hn)
      have eq := Polynomial.eq_C_of_natDegree_eq_zero m
      unfold value at z
      rw [eq,Polynomial.eval_C] at z
      exact (ne (eq.trans (by rw [z,map_zero]))).elim
    obtain ⟨A,b⟩ := ih _ ((Polynomial.natDegree_derivative_lt hn).trans_eq h)
      Q.derivative rfl
    refine ⟨insert Q A,?_⟩
    intro w x ne z
    by_cases a : slope Q w x=0
    · have nz : (spec Q w).natDegree≠0 := by
        intro m
        have eq := Polynomial.eq_C_of_natDegree_eq_zero m
        unfold value at z
        rw [eq,Polynomial.eval_C] at z
        exact ne (eq.trans (by rw [z,map_zero]))
      have v : spec Q.derivative w=(spec Q w).derivative := (Polynomial.derivative_map ..).symm
      obtain ⟨P,pa,g⟩ := b w x (v ▸ (Polynomial.derivative_ne_zero.mpr nz))
        (by rw [value,v];exact a)
      exact ⟨P,mem_insert_of_mem pa,g⟩
    exact ⟨Q,mem_insert_self ..,z,a⟩

#print axioms derivatives
end
end SigmaLinear

/-! Specialization of the chosen equation and its derivative commutes with reduction. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def residue (Q : Family d) (u : Fin d → ZMod p) :=
  Q.map ((eval u).comp (MvPolynomial.map (Int.castRingHom (ZMod p))))

variable {w : Fin d → ℤ} {u : Fin d → ZMod p} {x : ℤ} {v : ZMod p}
lemma reduce_spec (Q : Family d) (h : ∀ i,(w i:ZMod p)=u i) :
    (spec Q w).map (Int.castRingHom (ZMod p))=residue Q u := by
  rw [spec,Polynomial.map_map,residue]
  congr 1
  apply RingHom.ext
  intro f
  have e : Int.castRingHom (ZMod p) ∘ w=u := funext h
  rw [RingHom.comp_apply,map_eval,e]
  rfl

lemma reduce_pair (Q : Family d) (h : ∀ i,(w i:ZMod p)=u i) (s : (x:ZMod p)=v) :
    (value Q w x:ZMod p)=(residue Q u).eval v ∧
    (slope Q w x:ZMod p)=(residue Q u).derivative.eval v := by
  rw [←reduce_spec Q h,←s,Polynomial.derivative_map]
  exact ⟨(Polynomial.eval_map_apply (p:=spec Q w) (Int.castRingHom (ZMod p)) x).symm,
    (Polynomial.eval_map_apply (p:=(spec Q w).derivative) (Int.castRingHom (ZMod p)) x).symm⟩

lemma newton (P : Polynomial ℤ) (u x c : ℤ) (y : P.eval x=0)
    (j : (p:ℤ) ∣ 1-c*P.derivative.eval x)
    (h : (p:ℤ)^(t+1) ∣ u-x) :
    (p:ℤ)^(t+1+1) ∣ u-c*P.eval u-x := by
  obtain ⟨b,e⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add x (u-x)
  rw [y,add_zero,add_sub_cancel] at e
  have v : (p:ℤ)∣u-x := (dvd_pow_self (p:ℤ) (Nat.succ_ne_zero _)).trans h
  have k : (p:ℤ)∣(1-c*P.derivative.eval x)-c*b*(u-x) :=
    dvd_sub j (dvd_mul_of_dvd_right v _)
  rw [pow_succ,←e]
  rw [show u-c*(b*(u-x)^2+P.derivative.eval x*(u-x))-x=
    (u-x)*((1-c*P.derivative.eval x)-c*b*(u-x)) by ring]
  exact mul_dvd_mul h k

#print axioms reduce_spec
#print axioms reduce_pair
#print axioms newton
end
end SigmaLinear

/-! Uniform Newton approximation on a residue class without divisions in the approximating polynomial. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

theorem lift [Fact p.Prime] (Q : Family d) (u : Fin d → ZMod p) (v : ZMod p)
    (nv : (residue Q u).derivative.eval v≠0) (t : ℕ) :
    ∃ F : Param d, ∀ (w : Fin d → ℤ) (x : ℤ), (∀ i,(w i:ZMod p)=u i) →
      (x:ZMod p)=v → value Q w x=0 → (p:ℤ)^(t+1) ∣ eval w F-x := by
  induction t with
  | zero =>
    obtain ⟨c,h⟩ := ZMod.intCast_surjective v
    refine ⟨C c,fun w x _ e _ => ?_⟩
    rw [Nat.zero_add,pow_one,eval_C,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,e,sub_self]
  | succ t ih =>
    obtain ⟨F,f⟩ := ih
    obtain ⟨c,h⟩ := ZMod.intCast_surjective ((residue Q u).derivative.eval v)⁻¹
    refine ⟨F-C c*Q.eval F,?_⟩
    intro w x a b z
    rw [map_sub,map_mul,eval_C,←Polynomial.eval_map_apply]
    apply newton (spec Q w) _ x c z _ (f w x a b z)
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,Int.cast_mul,h,
      show (((spec Q w).derivative.eval x:ℤ):ZMod p)=(residue Q u).derivative.eval v from
        (reduce_pair Q a b).2,inv_mul_cancel₀ nv,sub_self]

#print axioms lift
end
end SigmaLinear

/-! A polynomial bound for the nonzero derivatives used to choose the modulus. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def Box (m : ℕ) (x : I → ℤ) := ∀ i,|x i|≤(m:ℤ)

lemma add_cost {u v : ℤ} (e : 1< m) (a : u.natAbs≤ m^r) (b : v.natAbs≤ m^t) :
    (u+v).natAbs≤ m^(max r t+1) := by
  rw [pow_succ]
  have p := a.trans (Nat.pow_le_pow_right (by omega : 0< m) (le_max_left _ t))
  have q := b.trans (Nat.pow_le_pow_right (by omega : 0< m) (le_max_right r _))
  exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add p q).trans
    (by rw [←mul_two];exact Nat.mul_le_mul_left _ e))

lemma box_abs {w : I → ℤ} (b : Box m w) (i : I) : (w i).natAbs≤ m := by
  rw [←Int.ofNat_le,Int.natCast_natAbs]
  exact b i

lemma param_cost (F : Param d) :
    ∃ k : ℕ, ∀ {m w}, 1< m → Box m w → (eval w F).natAbs≤ m^k := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs,?_⟩
    intro m w g _
    rw [eval_C]
    exact (Nat.lt_pow_self g).le
  | add f g ih jh =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,u⟩ := jh
    refine ⟨max a b+1,?_⟩
    intro m w h l
    rw [map_add]
    exact add_cost h (t h l) (u h l)
  | mul_X f i ih =>
    obtain ⟨a,t⟩ := ih
    refine ⟨a+1,?_⟩
    intro m w h l
    rw [map_mul,eval_X,Int.natAbs_mul,pow_succ]
    exact Nat.mul_le_mul (t h l) (box_abs l _)

lemma value_cost (Q : Family d) :
    ∃ k : ℕ, ∀ {m w x}, 1< m → Box m w → |x|≤(m:ℤ) → (value Q w x).natAbs≤ m^k := by
  induction Q using Polynomial.induction_on' with
  | add f g ih jh =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,u⟩ := jh
    refine ⟨max a b+1,?_⟩
    intro m w x h l r
    simp only [value,spec,Polynomial.map_add,Polynomial.eval_add]
    exact add_cost h (t h l r) (u h l r)
  | monomial n f =>
    obtain ⟨a,t⟩ := param_cost f
    refine ⟨a+n,?_⟩
    intro m w x h l r
    have v : x.natAbs≤ m := by rwa [←Int.ofNat_le,Int.natCast_natAbs]
    rw [value,spec,Polynomial.map_monomial,Polynomial.eval_monomial,Int.natAbs_mul,
      Int.natAbs_pow,pow_add]
    exact Nat.mul_le_mul (t h l) (Nat.pow_le_pow_left v _)

lemma slope_cost (A : Finset (Family d)) :
    ∃ k : ℕ, ∀ {m w x Q}, Q∈A → 1< m → Box m w → |x|≤(m:ℤ) →
      (slope Q w x).natAbs≤ m^k := by
  choose k g using fun Q : Family d => value_cost Q.derivative
  refine ⟨A.sup k,?_⟩
  intro m w x Q h e b u
  rw [slope,spec,Polynomial.derivative_map]
  exact (g Q e b u).trans (Nat.pow_le_pow_right (by omega) (le_sup h))

#print axioms add_cost
#print axioms box_abs
#print axioms param_cost
#print axioms value_cost
#print axioms slope_cost
end
end SigmaLinear

/-! A short list of candidate primes suffices even when a point is singular after some reductions. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def Batch (s : Finset ℕ) (b k : ℕ) :=
  s.card=k ∧ ∀ p∈s, p.Prime ∧ b< p ∧ p≤2^k*b

lemma batch (k : ℕ) (hp : 0< b) : ∃ s : Finset ℕ, Batch s b k := by
  induction k with
  | zero => exact ⟨∅,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨s,c,g⟩ := ih
    obtain ⟨p,u,e,y⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k*b) (by positivity)
    have ne : p∉s := fun h => (not_le.mpr e) (g p h).2.2
    have q : 2^(k+1)*b=2*(2^k*b) := by rw [pow_succ];ring
    refine ⟨insert p s,(card_insert_of_notMem ne).trans (congrArg Nat.succ c),?_⟩
    intro a l
    rw [q]
    rcases mem_insert.mp l with rfl|h
    · exact ⟨u,(Nat.le_mul_of_pos_left _ (by positivity : 0<2^k)).trans_lt e,y⟩
    obtain ⟨z,v,f⟩ := g a h
    exact ⟨z,v,f.trans (Nat.le_mul_of_pos_left _ (by decide))⟩

lemma prime_divisors (s : Finset ℕ)
    (h : ∀ p∈s,p.Prime) (v : ∀ p∈s,p∣n) : (∏ p∈s,p)∣n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s ne ih =>
    rw [prod_insert ne]
    have g : ∀ q∈s,q.Prime := fun q y => h q (mem_insert_of_mem y)
    have co : p.Coprime (∏ q∈s,q) := Nat.Coprime.prod_right fun q y =>
      (Nat.coprime_primes (h p (mem_insert_self ..)) (g q y)).mpr
        (fun e => ne (e ▸ y))
    exact co.mul_dvd_of_dvd_of_dvd (v p (mem_insert_self ..))
      (ih g fun q y => v q (mem_insert_of_mem y))

lemma avoid {s : Finset ℕ} (t : Batch s b (k+1)) (g : 1< b) (u : 0< n) (l : n≤ b^k) :
    ∃ p∈s,¬p∣n := by
  by_contra! bad
  have h := Nat.le_of_dvd u (prime_divisors s (fun p a => (t.2 p a).1) bad)
  have z := SigmaArc.compare_products (s:=s) (f:=fun _ => b) (g:=fun p => p)
    (fun _ _ => Nat.zero_le _) (fun p a => (t.2 p a).2.1.le)
  rw [prod_const,t.1] at z
  exact not_lt_of_ge (z.trans (h.trans l)) (Nat.pow_lt_pow_right g (Nat.lt_succ_self _))

#print axioms batch
#print axioms prime_divisors
#print axioms avoid
end
end SigmaLinear

/-! In the equation obtained by eliminating the middle cofactor, the first denominator has a genuine pole. Its root cannot kill either of the other factors. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}

def rowD {R : Type} [CommRing R] (h x : R) := (2*h-1)*x+h^2-1

def merged {R : Type} [CommRing R] (h k g l x : R) :=
  (x^2+x-k*(x^2+x+1))*rowD g (x+h)-
  ((x+h)^2+(x+h)-l*(x+h+g)^2)*rowD h x

lemma residual_ne (h k : ℤ) (far : 3 ≤ |h|) : ((1-k)*(h^2-h+1)^2-(2*h-1)^2)≠0 := by
  have sep : |2*h-1| < h^2-h+1 := by
    rw [abs_lt]
    rcases le_total 0 h with pos|neg
    · rw [abs_of_nonneg pos] at far
      constructor <;> nlinarith only [mul_nonneg (show 0 ≤ h-3 by omega) pos,far]
    · rw [abs_of_nonpos neg] at far
      constructor <;> nlinarith only [mul_nonneg (show 0 ≤  -h-3 by omega) (show 0 ≤  -h by omega),far]
  have pos : 0 < (2*h-1)^2 := sq_pos_of_ne_zero (by omega)
  have big : (2*h-1)^2 < (h^2-h+1)^2 := by
    have p := mul_self_lt_mul_self (abs_nonneg (2*h-1)) sep
    simpa only [←sq, sq_abs] using p
  intro z
  by_cases lk : k ≤ 0
  · have q := mul_le_mul_of_nonneg_right (show 1 ≤ 1-k by omega) (sq_nonneg (h^2-h+1))
    nlinarith only [z,q,big]
  · have q := mul_nonpos_of_nonpos_of_nonneg (show 1-k ≤ 0 by omega) (sq_nonneg (h^2-h+1))
    nlinarith only [z,q,pos]

lemma gap_ne (s : 6≤|h|) (t : 6≤|g|) :
    (2*g-1)*(h^2-h+1)+(2*h-1)*(g^2-1)≠0 := by
  intro e
  let a := 2*h-1
  let b := 2*g-1
  have u : 11≤|a| := by unfold a;rw [le_abs] at s ⊢;omega
  have v : 11≤|b| := by unfold b;rw [le_abs] at t ⊢;omega
  have r : (h+g)*2*a*b=3*(a-b) := by
    unfold a b
    linear_combination 4*e
  have w : h+g≠0 := by
    intro k
    rw [k] at r
    unfold a b at r
    rw [le_abs] at s
    omega
  have j := congrArg abs r
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2),
    abs_of_pos (by decide : (0:ℤ)<3)] at j
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Int.one_le_abs w) (by decide : (0:ℤ)≤2))
    (abs_nonneg a)) (abs_nonneg b)
  nlinarith [abs_sub a b,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

#print axioms residual_ne
#print axioms gap_ne
end
end SigmaArc

/-! Evaluate the eliminated cubic at the pole of the first denominator. This certifies nonvanishing after every admissible specialization of its four integer parameters. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}

lemma at_pole (k l : ℤ) (s : 6≤|h|) (t : 6≤|g|) :
    ∃ r : ℚ,merged (h:ℚ) k g l r≠0 := by
  have u : 2*(h:ℚ)-1≠0 := by exact_mod_cast (show 2*h-1≠0 by omega)
  let r := (1-(h:ℚ)^2)/(2*(h:ℚ)-1)
  have f : rowD (h:ℚ) r=0 := by unfold rowD r;field_simp;ring
  have a : r^2+r-(k:ℚ)*(r^2+r+1)≠0 := by
    intro n
    have z : (1-(k:ℚ))*((h:ℚ)^2-h+1)^2-(2*(h:ℚ)-1)^2=0 := by
      have j : (2*(h:ℚ)-1)*r=1-(h:ℚ)^2 := by
        unfold r
        rw [mul_div_cancel₀ _ u]
      linear_combination (2*(h:ℚ)-1)^2*n-(1-(k:ℚ))*
        (1-(h:ℚ)^2+(2*(h:ℚ)-1)*r+(2*(h:ℚ)-1))*j
    exact residual_ne h k (by omega) (by exact_mod_cast z)
  have b : rowD (g:ℚ) (r+h)≠0 := by
    intro n
    have z : (2*(g:ℚ)-1)*((h:ℚ)^2-h+1)+(2*(h:ℚ)-1)*((g:ℚ)^2-1)=0 := by
      unfold rowD r at n
      field_simp at n
      linear_combination n
    exact gap_ne s t (by exact_mod_cast z)
  refine ⟨r,?_⟩
  rw [merged,f,mul_zero,sub_zero]
  exact mul_ne_zero a b

lemma row_nonzero (u : 0< x) (v : 0< y) : rowD (y-x) x≠0 := by
  intro e
  unfold rowD at e
  rcases le_total y x with l|l
  · nlinarith [sq_le_sq₀ v.le u.le |>.mpr l]
  by_cases b : x=y
  · nlinarith [b]
  have j : x+1≤ y := by omega
  nlinarith [sq_le_sq₀ (show 0≤ x+1 by omega) v.le |>.mpr j]

lemma paired (e : b*y^2+1=(a+1)*(x^2+x+1)) :
    a*rowD (y-x) x=x^2+x-(b-a)*y^2 ∧
    b*rowD (y-x) x=x^2+x-(b-a)*(x^2+x+1) := by
  unfold rowD
  constructor <;> linear_combination e

lemma eliminate_pair (e : b*y^2+1=(a+1)*(x^2+x+1))
    (j : c*z^2+1=(b+1)*(y^2+y+1)) :
    merged (y-x) (b-a) (z-y) (c-b) x=0 := by
  rw [merged,add_sub_cancel,add_sub_cancel,←(paired e).2,←(paired j).1]
  ring

#print axioms at_pole
#print axioms row_nonzero
#print axioms paired
#print axioms eliminate_pair
end
end SigmaArc

/-! A fixed integer polynomial in the initial base, with the first two pairs of differences as parameters. Its derivatives give a fixed finite collection of possible simple equations. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)

def vars (r : Series N) : Fin 4 → ℤ :=
  ![delta 0 r,changeA 0 r,delta 1 r,changeA 1 r]

def cubic : Family 4 :=
  merged (C (MvPolynomial.X 0)) (C (MvPolynomial.X 1))
    (C (MvPolynomial.X 2)) (C (MvPolynomial.X 3)) X

lemma cubic_spec (r : Series N) :
    spec cubic (vars r)=merged (C (delta 0 r)) (C (changeA 0 r))
        (C (delta 1 r)) (C (changeA 1 r)) X := by
  simp [spec,cubic,merged,rowD,Polynomial.map_ofNat,vars]

lemma cubic_ne (r : Series N) (hn : 2≤ N) : spec cubic (vars r)≠0 := by
  intro e
  obtain ⟨z,n⟩ := at_pole (changeA 0 r) (changeA 1 r)
    (steps r (i:=0) (by decide) hn).1 (steps r (i:=1) (by decide) hn).1
  rw [cubic_spec] at e
  have t := congrArg (eval₂RingHom (Int.castRingHom ℚ) z) e
  apply n
  simp only [merged,rowD,map_sub,map_ofNat,map_mul,map_one,map_add,map_pow,map_zero] at t
  have U : eval₂RingHom (Int.castRingHom ℚ) z X=z := eval₂_X ..
  have V (m : ℤ) : eval₂RingHom (Int.castRingHom ℚ) z (C m)=(m:ℚ) := eval₂_C ..
  simpa only [merged,rowD,U,V] using t

lemma series_law (r : Series N) (e : i<3) :
    cofac (i+1) r*(base (i+1) r)^2+1=
      (cofac i r+1)*((base i r)^2+base i r+1) := by
  unfold base cofac
  exact_mod_cast r.mem.2 i e

lemma cubic_value (r : Series N) : value cubic (vars r) (base 0 r)=0 := by
  rw [value,cubic_spec]
  simpa [merged,rowD,delta,changeA] using
    eliminate_pair (series_law r (i:=0) (by decide)) (series_law r (i:=1) (by decide))

theorem equations :
    ∃ A : Finset (Family 4),∀ N≥2,∀ r : Series N,∃ Q∈A,Simple Q (vars r) (base 0 r) := by
  obtain ⟨A,b⟩ := SigmaLinear.derivatives cubic
  exact ⟨A,fun _ h r => b _ _ (cubic_ne r h) (cubic_value r)⟩

#print axioms cubic_spec
#print axioms cubic_ne
#print axioms series_law
#print axioms cubic_value
#print axioms equations
end
end SigmaArc

/-! On a single residue class, traces are stable under division by a trace whose residue is a unit. A fixed inverse modulo the prime gains one digit at a time. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {t f u v : α → ℤ}

lemma Trace.limit (e : ∀ n : ℕ,∃ F : α → ℤ,Trace p t F ∧
    ∀ j,(p:ℤ)^n∣F j-f j) : Trace p t f := by
  intro n
  obtain ⟨F,u,v⟩ := e n
  obtain ⟨P,h⟩ := u n
  exact ⟨P,fun j => (h j).trans (Int.modEq_iff_dvd.mpr (v j)).symm⟩

lemma Trace.fixed (a : Trace p t f) {i j : α} (h : (t i:ZMod p)=t j) :
    (f i:ZMod p)=f j := by
  obtain ⟨F,z⟩ := a 1
  have q (l : α) : (f l:ZMod p)=
      (F.map (Int.castRingHom (ZMod p))).eval (t l:ZMod p) := by
    refine Eq.trans ?_ (eval_map_apply (p:=F) (Int.castRingHom (ZMod p)) (t l)).symm
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by simpa using (z l).symm)
  rw [q,q,h]

lemma Trace.divide [Fact p.Prime] (a : Trace p t u) (b : Trace p t v)
    (e : ∀ j,u j*f j=v j) {c : ZMod p} (hc : c≠0) (r : ∀ j,(u j:ZMod p)=c) :
    Trace p t f := by
  obtain ⟨d,h⟩ := ZMod.intCast_surjective c⁻¹
  have unit (j : α) : (p:ℤ)∣1-d*u j := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,Int.cast_mul,h,r,
      inv_mul_cancel₀ hc,sub_self]
  apply Trace.limit
  intro m
  induction m with
  | zero => exact ⟨_,Trace.const p t 0,by simp⟩
  | succ m ih =>
    obtain ⟨F,g,z⟩ := ih
    refine ⟨_,g.add ((Trace.const p t d).mul (b.sub (a.mul g))),fun j => ?_⟩
    rw [←e,pow_succ,show F j+d*(u j*f j-u j*F j)-f j=
        (F j-f j)*(1-d*u j) by ring]
    exact mul_dvd_mul (z j) (unit j)

lemma Trace.divide_const [Fact p.Prime] (b : Trace p t v)
    (e : ∀ j,k*f j=v j) (n : ¬(p:ℤ)∣k) : Trace p t f :=
  (Trace.const p t k).divide b e (c:=(k:ZMod p))
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp n) (fun _ => rfl)

#print axioms Trace.limit
#print axioms Trace.fixed
#print axioms Trace.divide
#print axioms Trace.divide_const
end
end SigmaArc

/-! An affine sample coordinate is a trace away from primes dividing one common interpolation denominator. The initial base is then an implicit trace on any simple root class. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {t f u v : α → ℤ}

lemma Straight.trace [Fact p.Prime] (h : Straight t f) {a b : α}
    (n : ¬(p:ℤ)∣t b-t a) : Trace p t f := by
  let m := t b-t a
  apply Trace.divide_const (f:=f) (k:=m)
    ((((Trace.param p t).sub (Trace.const p t (t a))).mul
      (Trace.const p t (f b-f a))).add (Trace.const p t (m*f a))) _ n
  intro j
  unfold m
  linear_combination h.cross a b j

lemma trace_eval {W : α → Fin d → ℤ} (h : ∀ i,Trace p t (fun j => W j i))
    (P : Param d) : Trace p t (fun j => MvPolynomial.eval (W j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using Trace.const p t a
  | add a b u v => simpa only [map_add] using u.add v
  | mul_X a i u => simpa only [map_mul,MvPolynomial.eval_X] using u.mul (h i)

lemma implicit_trace [Fact p.Prime] {W : α → Fin d → ℤ} (Q : Family d)
    (h : ∀ i,Trace p t (fun j => W j i))
    (r : Fin d → ZMod p) (s : ZMod p)
    (k : ∀ j i,(W j i:ZMod p)=r i)
    (b : ∀ j,(f j:ZMod p)=s) (e : ∀ j,value Q (W j) (f j)=0)
    (n : (residue Q r).derivative.eval s≠0) : Trace p t f := by
  apply Trace.limit
  intro m
  obtain ⟨F,a⟩ := SigmaLinear.lift Q r s n m
  refine ⟨_,trace_eval h F,fun j => ?_⟩
  exact (pow_dvd_pow _ (Nat.le_succ _)).trans (a _ _ (k j) (b j) (e j))

#print axioms Straight.trace
#print axioms trace_eval
#print axioms implicit_trace
end
end SigmaArc

/-! In a finite family with affine differences, one interpolation denominator suffices for all coordinates. For each admissible prime, the four input residues are determined by the parameter residue. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {t f u v : α → ℤ}

structure Stream (B N : ℕ) (α : Type) where
  r : α → Series N
  t : α → ℤ
  size : ∀ j,Size B 75 (t j)
  inject : Function.Injective t
  pairs : ∀ i<3,Function.Injective (stepPair i ∘ r)
  h : ∀ i<3,Straight t (delta i ∘ r)
  k : ∀ i<3,Straight t (changeA i ∘ r)

lemma Straight.pull {β : Type} (q : Straight t f) (e : β → α) :
    Straight (t ∘ e) (f ∘ e) := by
  obtain ⟨u,v,s⟩ := q
  exact ⟨u,v,fun j => s (e j)⟩

namespace Stream

variable {S : Stream B N α} {a b : α}

def sub {β : Type} (S : Stream B N α) (e : β → α) (inj : Function.Injective e) :
    Stream B N β where
  r := S.r ∘ e
  t := S.t ∘ e
  size j := S.size (e j)
  inject := S.inject.comp inj
  pairs i hi := (S.pairs i hi).comp inj
  h i hi := (S.h i hi).pull e
  k i hi := (S.k i hi).pull e

def Ready (S : Stream B N α) (p : ℕ) : Prop :=
  (∀ i<3,Trace p S.t (delta i ∘ S.r)) ∧
  (∀ i<3,Trace p S.t (changeA i ∘ S.r))

lemma ready [Fact p.Prime] (e : ¬(p:ℤ)∣S.t b-S.t a) : S.Ready p :=
  ⟨fun i h => (S.h i h).trace e,fun i h => (S.k i h).trace e⟩

lemma Ready.pull {β : Type} (h : S.Ready p) (e : β → α) (j : Function.Injective e) :
    (S.sub e j).Ready p :=
  ⟨fun i r => (h.1 i r).pull e,fun i r => (h.2 i r).pull e⟩

lemma Ready.tracked (h : S.Ready p) (i : Fin 4) :
    Trace p S.t (fun j => vars (S.r j) i) := by
  fin_cases i
  · exact h.1 0 (by decide)
  · exact h.2 0 (by decide)
  · exact h.1 1 (by decide)
  exact h.2 1 (by decide)

lemma Ready.residues (h : S.Ready p) (c : ZMod p) :
    ∃ v : Fin 4 → ZMod p,∀ j,(S.t j:ZMod p)=c → ∀ i,(vars (S.r j) i:ZMod p)=v i := by
  by_cases a : ∃ j,(S.t j:ZMod p)=c
  · obtain ⟨j,e⟩ := a
    exact ⟨fun i => vars (S.r j) i,fun _ g i => (h.tracked i).fixed (g.trans e.symm)⟩
  exact ⟨0,fun j e => (a ⟨j,e⟩).elim⟩

end Stream

#print axioms Straight.pull
#print axioms Stream.ready
#print axioms Stream.Ready.pull
#print axioms Stream.Ready.tracked
#print axioms Stream.Ready.residues
end
end SigmaArc

/-! Propagate the implicit trace of the first base. The initial cofactor is obtained by a division at a unit, then all later cofactors by addition. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {S : Stream B N α} {Q : Family 4}

def unitD (r : Series N) := rowD (delta 0 r) (base 0 r)

lemma unitD_ne (r : Series N) : unitD r≠0 := by
  unfold unitD delta base
  exact row_nonzero (by exact_mod_cast (point r (i:=0) (by decide)).px.pos)
    (by exact_mod_cast (point r (i:=1) (by decide)).px.pos)

lemma Stream.Ready.bases (h : S.Ready p) (v : Trace p S.t (base 0 ∘ S.r)) (e : i≤3) :
    Trace p S.t (base i ∘ S.r) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    have a := (h.1 i e).add (ih (by omega))
    simpa only [Function.comp_def,delta,sub_add_cancel] using a

lemma Stream.Ready.cofacs (h : S.Ready p) (v : Trace p S.t (cofac 0 ∘ S.r)) (e : i≤3) :
    Trace p S.t (cofac i ∘ S.r) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    have a := (h.2 i e).add (ih (by omega))
    simpa only [Function.comp_def,changeA,sub_add_cancel] using a

lemma Stream.Ready.den (h : S.Ready p) (v : Trace p S.t (base 0 ∘ S.r)) :
    Trace p S.t (unitD ∘ S.r) := by
  have d := h.1 0 (by decide)
  have one := Trace.const p S.t 1
  exact ((((Trace.const p S.t 2).mul d).sub one).mul v |>.add (d.power 2)).sub one

lemma Stream.Ready.start [Fact p.Prime] (h : S.Ready p) (v : Trace p S.t (base 0 ∘ S.r))
    (a : α) (u : ∀ j,(S.t j:ZMod p)=S.t a)
    (b : ¬(p:ℤ)∣unitD (S.r a)) : Trace p S.t (cofac 0 ∘ S.r) := by
  have D := h.den v
  have W := ((v.power 2).add v).sub ((h.2 0 (by decide)).mul
    ((h.bases v (i:=1) (by decide)).power 2))
  apply D.divide W _ (c:=(unitD (S.r a):ZMod p))
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp b) (fun j => D.fixed (u j))
  intro j
  rw [mul_comm]
  exact (paired (series_law (S.r j) (i:=0) (by decide))).1

#print axioms unitD_ne
#print axioms Stream.Ready.bases
#print axioms Stream.Ready.cofacs
#print axioms Stream.Ready.den
#print axioms Stream.Ready.start
end
end SigmaArc

/-! For a fixed prime, polynomial, parameter residue and simple root, all remaining sample coordinates can be tracked to arbitrary precision. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {S : Stream B N α} {Q : Family 4}

structure Valid (Q : Family 4) (p : ℕ) (r : Series N) : Prop where
  root : value Q (vars r) (base 0 r)=0
  slope : ¬(p:ℤ)∣SigmaLinear.slope Q (vars r) (base 0 r)
  unit : ¬(p:ℤ)∣unitD r

lemma Valid.simple {r : Series N} {u : Fin 4 → ZMod p} {v : ZMod p} (e : Valid Q p r)
    (h : ∀ i,(vars r i:ZMod p)=u i) (j : (base 0 r:ZMod p)=v) :
    (residue Q u).eval v=0 ∧ (residue Q u).derivative.eval v≠0 := by
  obtain ⟨a,b⟩ := SigmaLinear.reduce_pair Q h j
  rw [←a,e.root,Int.cast_zero,←b]
  exact ⟨rfl,mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e.slope⟩

lemma Valid.mem [Fact p.Prime] {r : Series N} {u : Fin 4 → ZMod p} (e : Valid Q p r)
    (h : ∀ i,(vars r i:ZMod p)=u i) :
    (base 0 r:ZMod p)∈(residue Q u).roots.toFinset := by
  obtain ⟨a,b⟩ := e.simple h rfl
  have z : residue Q u≠0 := by intro z;rw [z,map_zero,eval_zero] at b;exact b rfl
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots z).mpr a)

def Room (B N : ℕ) : Prop := ∀ n : ℕ,Packet B N n → n^2< B

lemma one_root [Fact p.Prime] {S : Stream B N (Fin n)} {c y : ZMod p}
    (h : S.Ready p) (b : 1< B) (f : Nat.factorial 120< B) (l : B^22≤ p)
    (a : ∀ j,Valid Q p (S.r j))
    (u : ∀ j,(S.t j:ZMod p)=c) (e : ∀ j,(base 0 (S.r j):ZMod p)=y)
    (k : Room B N) : n^2< B := by
  by_cases m : n=0
  · rw [m]
    norm_num
    omega
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero m⟩
  obtain ⟨v,d⟩ := h.residues c
  have q : Trace p S.t (base 0 ∘ S.r) :=
    implicit_trace Q h.tracked v y (fun j => d j (u j)) e (fun j => (a j).root)
      ((a i).simple (d i (u i)) (e i)).2
  have same (j : Fin n) := (u j).trans (u i).symm
  have r := h.start q i same (a i).unit
  have patch : Patch B p S.t := ⟨b,f,l,S.t i,fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (same j).symm⟩
  exact k n ⟨S.r,S.t,p,S.size,S.inject,S.pairs,S.h,S.k,patch,
    fun _ => h.bases q,fun _ => h.cofacs r⟩

#print axioms Valid.simple
#print axioms Valid.mem
#print axioms one_root
end
end SigmaArc

/-! The three quantities that must remain nonzero modulo the chosen prime have polynomial size. The degree of the derivative estimate depends only on the fixed collection of equations. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {S : Stream B N α} {Q : Family 4}

lemma unitD_size (r : Series N) (hn : N≤ B^25) (hb : 2≤ B) : Size B 103 (unitD r) := by
  have u := (box_sizes r hn (i:=0) (by decide)).1
  have v := (box_sizes r hn (i:=1) (by decide)).1
  have e : unitD r=(base 1 r)^2-((base 0 r)^2+base 0 r+1) := by
    unfold unitD delta rowD
    ring
  rw [e]
  exact (v.power 2).sub (((u.power 2).add u hb).add (show Size B 0 1 by simp [Size]) hb) hb

lemma vars_size (r : Series N) (hn : N≤ B^25) (hb : 2≤ B) :
    SigmaLinear.Box (B^76) (vars r) := by
  have e (i : ℕ) (h : i<3) : Size B 76 (delta i r) ∧ Size B 76 (changeA i r) := by
    have u := box_sizes r hn h.le
    have v := box_sizes r hn h
    exact ⟨(v.1.sub u.1 hb).weaken hb (by decide),v.2.sub u.2 hb⟩
  intro j
  rw [Nat.cast_pow]
  fin_cases j
  · exact (e 0 (by decide)).1
  · exact (e 0 (by decide)).2
  · exact (e 1 (by decide)).1
  exact (e 1 (by decide)).2

lemma derivative_bound (A : Finset (Family 4)) :
    ∃ l : ℕ,∀ {B N : ℕ},N≤ B^25 → 2≤ B → ∀ Q∈A,∀ r : Series N,
      Size B l (slope Q (vars r) (base 0 r)) := by
  obtain ⟨l,g⟩ := SigmaLinear.slope_cost A
  refine ⟨76*l,?_⟩
  intro B N h b Q a r
  rw [size_iff,pow_mul]
  apply g a (Nat.one_lt_pow (by decide) b) (vars_size r h b)
  rw [Nat.cast_pow]
  exact (box_sizes r h (i:=0) (by decide)).1.weaken b (by decide)

lemma select_prime {J : Finset ℕ} (h : SigmaLinear.Batch J (B^22) (d+1)) (b : 2≤ B)
    (n : x≠0) (s : Size B d x) : ∃ p∈J,¬(p:ℤ)∣x := by
  obtain ⟨p,a,e⟩ := SigmaLinear.avoid h (Nat.one_lt_pow (by decide) b)
    (Int.natAbs_pos.mpr n) ((size_iff.mp s).trans
      (Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) d))
  exact ⟨p,a,fun f => e (by simpa using Int.natAbs_dvd_natAbs.mpr f)⟩

#print axioms unitD_size
#print axioms vars_size
#print axioms derivative_bound
#print axioms select_prime
end
end SigmaArc

/-! The same finite set of equations and the same number of candidate primes work uniformly for every scale, line and pair of anchors. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {S : Stream B N α} {Q : Family 4}

theorem choices :
    ∃ (A : Finset (Family 4)) (d : ℕ),∀ {B N : ℕ},N≤ B^25 → 2≤ N → 2≤ B →
    ∀ J,SigmaLinear.Batch J (B^22) d →
    ∀ {α : Type} (S : Stream B N α) (a b : α),a≠b → ∀ j,
      ∃ p∈J,S.Ready p ∧ ∃ Q∈A,Valid Q p (S.r j) := by
  obtain ⟨A,e⟩ := equations
  obtain ⟨k,f⟩ := derivative_bound A
  refine ⟨A,k+103+76+1,?_⟩
  intro B N h n l J g α S a b u j
  obtain ⟨Q,m,y,v⟩ := e N n (S.r j)
  have z := mul_ne_zero (mul_ne_zero v (unitD_ne (S.r j)))
    (sub_ne_zero.mpr (S.inject.ne u.symm))
  have r := ((f h l Q m (S.r j)).mul (unitD_size (S.r j) h l)).mul ((S.size b).sub (S.size a) l)
  obtain ⟨p,w,t⟩ := select_prime g l z r
  have _ : Fact p.Prime := ⟨(g.2 p w).1⟩
  exact ⟨p,w,Stream.ready (a:=a) (b:=b) (fun i => t (dvd_mul_of_dvd_right i _)),Q,m,y,
    fun i => t (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left i _) _),
    fun i => t (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right i _) _)⟩

lemma cover_count {β : Type} (s : Finset α) (T : Finset β)
    (R : α → β → Prop) (m : ℕ) (h : ∀ i∈s,∃ j∈T,R i j)
    (e : ∀ j∈T,∀ u : Finset α,u⊆s → (∀ i∈u,R i j) → u.card≤ m) :
    s.card≤ T.card*m := by
  let f (j : β) := s.filter (fun i => R i j)
  have inc : s⊆T.biUnion f := by
    intro i a
    obtain ⟨j,b,c⟩ := h i a
    exact mem_biUnion.mpr ⟨j,b,mem_filter.mpr ⟨a,c⟩⟩
  exact (card_le_card inc).trans (card_biUnion_le_card_mul _ _ _
    fun j k => e j k _ (filter_subset _ _) (fun _ p => (mem_filter.mp p).2))

#print axioms choices
#print axioms cover_count
end
end SigmaArc

/-! For a fixed good prime and one of the implicit equations, there are at most p parameter residues and at most the polynomial degree many possible initial base residues for each. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {S : Stream B N α} {Q : Family 4}

structure RangeOK (B N : ℕ) : Prop where
  large : 2≤ B
  fact : Nat.factorial 120< B
  room : Room B N

lemma root_count [Fact p.Prime] (r : RangeOK B N) (l : B^22≤ p)
    (h : S.Ready p) (s : Finset α) (a : ∀ j∈s,Valid Q p (S.r j)) (c y : ZMod p)
    (u : ∀ j∈s,(S.t j:ZMod p)=c) (e : ∀ j∈s,(base 0 (S.r j):ZMod p)=y) :
    s.card≤ Nat.sqrt B := by
  let f : Fin s.card → α := fun i => (s.equivFin.symm i).val
  have m (i : Fin s.card) : f i∈s := (s.equivFin.symm i).property
  have b : Function.Injective f := Subtype.val_injective.comp s.equivFin.symm.injective
  apply Nat.le_sqrt.mpr
  rw [←sq]
  exact (one_root (S:=S.sub f b) (Q:=Q) (c:=c) (y:=y) (h.pull f b) r.large r.fact l
    (fun i => a _ (m i)) (fun i => u _ (m i)) (fun i => e _ (m i)) r.room).le

lemma class_count [Fact p.Prime] (r : RangeOK B N) (l : B^22≤ p)
    (h : S.Ready p) (s : Finset α) (a : ∀ j∈s,Valid Q p (S.r j)) (c : ZMod p)
    (u : ∀ j∈s,(S.t j:ZMod p)=c) :
    s.card≤ Q.natDegree*Nat.sqrt B := by
  obtain ⟨v,g⟩ := h.residues c
  let R := (residue Q v).roots.toFinset
  have b : R.card≤ Q.natDegree := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  refine le_trans (cover_count s R (fun j t => (base 0 (S.r j):ZMod p)=t)
    (Nat.sqrt B) ?_ ?_) (Nat.mul_le_mul_right _ b)
  · exact fun j e => ⟨_,(a j e).mem (g j (u j e)),rfl⟩
  exact fun y _ z i => root_count r l h z (fun j e => a j (i e)) c y (fun j e => u j (i e))

lemma poly_count [Fact p.Prime] (r : RangeOK B N) (l : B^22≤ p)
    (h : S.Ready p) (s : Finset α) (a : ∀ j∈s,Valid Q p (S.r j)) :
    s.card≤ p*(Q.natDegree*Nat.sqrt B) := by
  have b : (univ : Finset (ZMod p)).card=p := by rw [card_univ,ZMod.card]
  refine le_trans (cover_count s univ (fun j c => (S.t j:ZMod p)=c)
    (Q.natDegree*Nat.sqrt B) (fun j _ => ⟨_,mem_univ _,rfl⟩) ?_) (by rw [b])
  exact fun c _ z i => class_count r l h z (fun j e => a j (i e)) c

#print axioms root_count
#print axioms class_count
#print axioms poly_count
end
end SigmaArc

/-! Sum over parameter classes, equations and candidate primes. The resulting bound with a square root saving is uniform over all lines and all choices of anchors. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {h k g l x y z a b c : ℤ} {N B n p i d : ℕ}
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {S : Stream B N α} {Q : Family 4}

def price (A : Finset (Family 4)) (d : ℕ) :=
  d*A.card*2^d*(A.sup natDegree)

lemma total_count {A : Finset (Family 4)} {J : Finset ℕ} (s : Finset α)
    (r : RangeOK B N) (e : SigmaLinear.Batch J (B^22) d)
    (u : ∀ j,∃ p∈J,S.Ready p ∧ ∃ Q∈A,Valid Q p (S.r j)) :
    s.card≤ price A d*B^22*Nat.sqrt B := by
  let m := A.sup natDegree
  let l := A.card*((2^d*B^22)*(m*Nat.sqrt B))
  have eq : J.card*l=price A d*B^22*Nat.sqrt B := by
    rw [e.1]
    unfold l price m
    ring
  refine le_trans (cover_count s J (fun j p => S.Ready p ∧ ∃ Q∈A,Valid Q p (S.r j))
    l (fun j _ => u j) ?_) eq.le
  intro p a z _ k
  obtain ⟨t,g,b⟩ := e.2 p a
  have _ : Fact p.Prime := ⟨t⟩
  refine cover_count z A (fun j Q => Valid Q p (S.r j)) _
    (fun j i => (k j i).2) ?_
  intro Q h y f v
  rcases y.eq_empty_or_nonempty with x|⟨i,j⟩
  · simp [x]
  exact (poly_count r g.le (k _ (f j)).1 y v).trans
    (Nat.mul_le_mul b (Nat.mul_le_mul_right _ (le_sup (f:=natDegree) h)))

lemma absorb (c : ℕ) (b : c^2≤ B) : c*B^22*Nat.sqrt B≤ B^23 := by
  have g : c≤ Nat.sqrt B := Nat.le_sqrt.mpr (by rwa [←sq])
  have f := (Nat.mul_le_mul_right (Nat.sqrt B) g).trans (Nat.le_sqrt.mp le_rfl)
  rw [mul_comm c,mul_assoc,pow_succ B 22]
  exact Nat.mul_le_mul_left _ f

theorem stream_bound :
    ∃ C : ℕ,∀ B≥ C,∀ N≥2,N≤ B^25 →
    ∀ {α : Type} (_ : Stream B N α) (s : Finset α),s.card≤ B^23 := by
  obtain ⟨A,d,f⟩ := choices
  obtain ⟨M,g⟩ := packet_bound
  refine ⟨2+M+Nat.factorial 120+(price A d)^2,?_⟩
  intro B b N h k α S s
  have hb : 2≤ B := by omega
  have u : RangeOK B N := ⟨hb,by omega,g B (by omega) N h k⟩
  by_cases m : s.card≤1
  · exact m.trans (Nat.one_le_pow _ _ (by omega))
  obtain ⟨a,_,z,_,j⟩ := one_lt_card.mp (lt_of_not_ge m)
  obtain ⟨J,e⟩ := SigmaLinear.batch d (show 0< B^22 by positivity)
  exact (total_count s u e (f k h hb J e S a z j)).trans (absorb _ (by omega))

#print axioms total_count
#print axioms absorb
#print axioms stream_bound
end
end SigmaArc

/-! A record now consists solely of the three successive signed difference pairs. Both starting primes are free. Parameterize the rational line by any moving component of the record. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {N B n i j : ℕ} {α : Type}

abbrev Axis := Fin 3 × Bool
abbrev Record := Axis → ℤ
abbrev Dir := Axis → ℚ

def dataOf (a q : ℕ → ℕ) (e : Axis) : ℤ :=
  if e.2 then (a (e.1.val+1):ℤ)-a e.1 else (q (e.1.val+1):ℤ)-q e.1

def record (r : Series N) : Record := dataOf r.a r.q

def OnLine (U V : Dir) (z : Record) : Prop :=
  ∃ t : ℚ,∀ e,(z e:ℚ)=U e+t*V e

def Covered (U V : Dir) (r : Series N) := OnLine U V (record r)

def Moving (V : Dir) (i : Fin 3) := V (i,false)≠0 ∨ V (i,true)≠0

variable {U V : Dir} {e : Axis} {r s : Series N}

lemma pair_of_record (r : Series N) (i : Fin 3) :
    stepPair i r=(record r (i,false),record r (i,true)) := rfl

lemma record_eq (h : Covered U V r) (k : Covered U V s) (u : V e≠0)
    (v : record r e=record s e) : record r=record s := by
  obtain ⟨a,f⟩ := h
  obtain ⟨b,g⟩ := k
  have q : U e+a*V e=U e+b*V e := (f e).symm.trans ((congrArg Int.cast v).trans (g e))
  have l := mul_right_cancel₀ u (add_left_cancel q)
  funext j
  apply Int.cast_injective (α:=ℚ)
  rw [f,g,l]

lemma record_straight (F : α → Series N) (h : ∀ a,Covered U V (F a)) (u : V e≠0)
    (j : Axis) : Straight (fun a => record (F a) e) (fun a => record (F a) j) := by
  refine ⟨V j/V e,U j-V j/V e*U e,fun a => ?_⟩
  obtain ⟨t,f⟩ := h a
  rw [f,f]
  field_simp
  ring

lemma record_pair (F : α → Series N) (h : ∀ a,Covered U V (F a))
    (inj : Function.Injective (record ∘ F)) (i : Fin 3) (m : Moving V i) :
    Function.Injective (stepPair i ∘ F) := by
  intro a b p
  apply inj
  change stepPair i _=stepPair i _ at p
  rw [pair_of_record,pair_of_record] at p
  rcases m with l|l
  · exact record_eq (h a) (h b) l (Prod.mk.inj p).1
  exact record_eq (h a) (h b) l (Prod.mk.inj p).2

lemma record_size (r : Series N) (e : Axis) (h : N≤ B^25) (b : 2≤ B) :
    Size B 75 (record r e) := by
  have t := box_sizes r h (i:=e.1.val+1) e.1.isLt
  have s := box_sizes r h (i:=e.1.val) e.1.isLt.le
  have u := t.1.weaken b (show 50≤75 by decide)
  have v := s.1.weaken b (show 50≤75 by decide)
  unfold Size base at u v
  have x := s.2
  have y := t.2
  unfold Size cofac at x y
  unfold Size record dataOf
  split <;> rw [abs_le] <;> simp only [abs_of_nonneg (Int.natCast_nonneg _)] at * <;> omega

#print axioms pair_of_record
#print axioms record_eq
#print axioms record_straight
#print axioms record_pair
#print axioms record_size
end
end SigmaArc

/-! Every finite set of distinct records on a line with three moving projections is a stream. The finite-set bound applies also to the set of all realized records. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {N B n i j : ℕ} {α : Type}
variable {U V : Dir} {r s : Series N}
lemma finite_list {P : α → Prop}
    (h : ∀ s : Finset α,(∀ x∈s,P x) → s.card≤ n) :
    ∃ s : Finset α,s.card≤ n ∧ ∀ x,P x → x∈s := by
  have k : {x | P x}.Finite := by
    by_contra e
    obtain ⟨s,a,b⟩ := Set.Infinite.exists_subset_card_eq e (n+1)
    exact (Nat.lt_succ_self n).not_ge (b.ge.trans (h s (fun _ t => a t)))
  exact ⟨k.toFinset,h _ (fun _ e => k.mem_toFinset.mp e),fun _ e => k.mem_toFinset.mpr e⟩

def Lists (U V : Dir) (N : ℕ) (T : Finset Record) :=
  ∀ r : Series N,Covered U V r → record r∈T

lemma moving_list (m : ∀ i,Moving V i) (b : 2≤ B) (l : N≤ B^25)
    (v : ∀ {α : Type} (_ : Stream B N α) (s : Finset α),s.card≤ B^23) :
    ∃ T : Finset Record,T.card≤ B^23 ∧ Lists U V N T := by
  let P := fun z => ∃ r : Series N,Covered U V r ∧ record r=z
  have k (s : Finset Record) (h : ∀ z∈s,P z) : s.card≤ B^23 := by
    choose F p q using fun z : s => (show ∃ r : Series N,Covered U V r ∧ record r=z.val
      from h _ z.property)
    have f : Function.Injective (record ∘ F) := fun a d e =>
      Subtype.ext ((q a).symm.trans (e.trans (q d)))
    have z : ∃ e,V e≠0 := by
      rcases m 0 with k|k
      · exact ⟨_,k⟩
      exact ⟨_,k⟩
    obtain ⟨e,a⟩ := z
    let S : Stream B N s :=
      ⟨F,fun x => record (F x) e,fun x => record_size _ _ l b,
      fun x y j => f (record_eq (p x) (p y) a j),
      fun i g => record_pair F p f ⟨i,g⟩ (m _),
      fun i g => record_straight F p a (⟨i,g⟩,false),
      fun i g => record_straight F p a (⟨i,g⟩,true)⟩
    simpa using v S univ
  obtain ⟨T,e,g⟩ := finite_list k
  exact ⟨T,e,fun r h => g _ ⟨r,h,rfl⟩⟩

#print axioms finite_list
#print axioms moving_list
end
end SigmaArc

/-! When an edge is fixed, its incoming prime base has only a negligible number of possibilities. Use the signed divisors of the nonzero value obtained by clearing the first pole. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {N B n i j : ℕ} {α : Type}
variable {U V : Dir} {r s : Series N}

def resVal (h k : ℤ) := (1-k)*(h^2-h+1)^2-(2*h-1)^2

lemma fixed_divisor {x y a b : ℤ} (e : b*y^2+1=(a+1)*(x^2+x+1)) :
    rowD (y-x) x ∣ resVal (y-x) (b-a) := by
  let h := y-x
  let k := b-a
  refine ⟨(2*h-1)^2*a-(1-k)*rowD h x+2*(1-k)*(h^2-1)-(1-2*k*h)*(2*h-1),?_⟩
  unfold resVal rowD h k
  linear_combination -(2*(y-x)-1)^2*e

lemma fixed_height (r : Series N) (h : i<3) (b : 2≤ N) :
    Size N 256 (resVal (delta i r) (changeA i r)) := by
  have u := r.sizes b h.le
  have v := r.sizes b h
  have x : Size N 4 (delta i r) := v.1.sub u.1 b
  have y : Size N 6 (changeA i r) := v.2.sub u.2 b
  have o : Size N 0 1 := by simp [Size]
  have w := (o.sub y b).mul ((((x.power 2).sub x b).add o b).power 2)
  have k := (((SigmaGraph.twoSize b).mul x).sub o b).power 2
  exact (w.sub k b).weaken b (by decide)

lemma fixed_base (r : Series N) (h : i<3) (b : 2≤ N) :
    ∃ L : Finset ℤ,SigmaGraph.Small N L.card ∧
      ∀ s : Series N,stepPair i s=stepPair i r → base i s∈L := by
  let x := delta i r
  let y := changeA i r
  let z := resVal x y
  have n : z≠0 := residual_ne _ _ ((by decide : (3:ℤ)≤6).trans (steps r h b).1)
  let F (d : ℤ) := (d-x^2+1)/(2*x-1)
  refine ⟨(signed z).image F,Or.inr ⟨z.natAbs,(fixed_height r h b).small,?_⟩,?_⟩
  · have p : (signed z).card≤ z.natAbs.divisors.card+z.natAbs.divisors.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    exact card_image_le.trans (p.trans (by omega))
  intro s e
  obtain ⟨f,g⟩ := Prod.mk.inj e
  have p : rowD (delta i s) (base i s) ∣ resVal (delta i s) (changeA i s) :=
    fixed_divisor (series_law s h)
  rw [f,g] at p
  refine mem_image.mpr ⟨_,signed_mem p n,?_⟩
  have l : 2*x-1≠0 := by omega
  change (rowD x (base i s)-x^2+1)/(2*x-1)=base i s
  rw [show rowD x (base i s)-x^2+1=(2*x-1)*base i s by unfold rowD;ring,
    Int.mul_ediv_cancel_left _ l]

#print axioms fixed_divisor
#print axioms fixed_height
#print axioms fixed_base
end
end SigmaArc

/-! Once a single base is fixed, cumulative sums of the signed differences give a line for the four bases and the cofactor displacements. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {N B n i j : ℕ} {α : Type}
variable {U V : Dir} {r s : Series N}
open SigmaGraph (Obs observe Lives Same)

def partialSum (U : Dir) (b : Bool) (n : ℕ) :=
  ∑ i∈range n,if h : i<3 then U (⟨i,h⟩,b) else 0

lemma partial_succ (U : Dir) (b : Bool) (h : i<3) :
    partialSum U b (i+1)=partialSum U b i+U (⟨i,h⟩,b) := by
  simp [partialSum,sum_range_succ,h]

lemma recover (t : ℚ) (e : ∀ j,(record r j:ℚ)=U j+t*V j) (h : i≤3) :
    (r.q i:ℚ)-r.q 0=partialSum U false i+t*partialSum V false i ∧
    (r.a i:ℚ)-r.a 0=partialSum U true i+t*partialSum V true i := by
  induction i with
  | zero => simp [partialSum]
  | succ i f =>
    have a := e (⟨i,h⟩,false)
    have b := e (⟨i,h⟩,true)
    simp [record,dataOf] at a b
    obtain ⟨u,v⟩ := f (by omega)
    rw [partial_succ _ _ h,partial_succ _ _ h,partial_succ _ _ h,partial_succ _ _ h]
    constructor
    · linear_combination a+u
    linear_combination b+v

def anchor (U : Dir) (i : ℕ) (x : ℚ) : Obs := fun e =>
  if e.2 then partialSum U true e.1 else x+partialSum U false e.1-partialSum U false i

lemma anchored {x : ℤ} (h : Covered U V r) (u : i≤3) (v : base i r=x) :
    Lives (anchor U i x) (anchor V i 0) r := by
  obtain ⟨t,f⟩ := h
  have p := (recover (r:=r) t f u).1
  subst x
  refine ⟨t,?_⟩
  funext j
  obtain ⟨j,k⟩ := j
  obtain ⟨a,b⟩ := recover (r:=r) t f (Nat.le_of_lt_succ j.isLt)
  cases k <;> simp [observe,anchor,base]
  · linear_combination a-p
  exact b

lemma same_record (h : Same r s) : record r=record s := by
  funext e
  have b := h e.1.val e.1.isLt.le
  have f := h (e.1.val+1) e.1.isLt
  simp [record,dataOf,b.1,b.2,f.1,f.2]

#print axioms partial_succ
#print axioms recover
#print axioms anchored
#print axioms same_record
end
end SigmaArc

/-! For a line with a stationary projection, two successive divisor bounds suffice. The first controls the anchored base and the second controls the records at fixed anchor. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {N B n i j : ℕ} {α : Type}
variable {U V : Dir} {r s : Series N}

lemma steady (i : Fin 3) (u : ¬Moving V i) (a : Covered U V r) (b : Covered U V s) :
    stepPair i r=stepPair i s := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,g⟩ := b
  unfold Moving at u
  push Not at u
  rw [pair_of_record,pair_of_record]
  apply Prod.ext
  · apply Int.cast_injective (α:=ℚ)
    simp [h,g,u.1]
  apply Int.cast_injective (α:=ℚ)
  simp [h,g,u.2]

theorem stationary_list (i : Fin 3) (e : ¬Moving V i) (h : 2≤ N)
    (d : ∀ m,SigmaGraph.Small N m → m≤ n) :
    ∃ T : Finset Record,T.card≤ n*n ∧ Lists U V N T := by
  by_cases q : ∃ s : Series N,Covered U V s
  case neg => exact ⟨∅,by simp,fun s k => (q ⟨s,k⟩).elim⟩
  obtain ⟨s,a⟩ := q
  obtain ⟨L,b,f⟩ := fixed_base s i.isLt h
  choose M p using fun x : ℤ => SigmaGraph.lines h (anchor U i x) (anchor V i 0)
  let R (x : ℤ) := (M x).image record
  have t : (L.biUnion R).card≤ L.card*n := card_biUnion_le_card_mul L R n
    fun x _ => card_image_le.trans (d _ (p x).1)
  refine ⟨L.biUnion R,t.trans (Nat.mul_le_mul_right _ (d _ b)),fun r u => ?_⟩
  have k := f r (steady i e u a)
  obtain ⟨w,v,j⟩ := (p (base i r)).2 r (anchored u i.isLt.le rfl)
  exact mem_biUnion.mpr ⟨_,k,mem_image.mpr ⟨w,v,(same_record j).symm⟩⟩

lemma stationary_bound :
    ∃ C : ℕ,∀ B≥ C,∀ N≥2,N≤ B^25 → ∀ m,SigmaGraph.Small N m → m≤ B^2 := by
  obtain ⟨C,g⟩ := SigmaGraph.uniform (d:=25) (by decide)
  refine ⟨C+2,fun B a N b l m p => ?_⟩
  by_contra! n
  have j := Nat.pow_lt_pow_left n (by decide : 25≠0)
  rw [←pow_mul] at j
  have k := (g N m b p).trans (Nat.mul_le_mul (by omega : C≤ B) l)
  rw [←pow_succ'] at k
  exact j.not_ge (k.trans (Nat.pow_le_pow_right (by omega) (by decide)))

#print axioms steady
#print axioms stationary_list
#print axioms stationary_bound
end
end SigmaArc

/-! All affine lines in the six signed differences, uniformly in the translating vector, the direction, and the two omitted initial primes. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {N B n i j : ℕ} {α : Type}
variable {U V : Dir} {r s : Series N}

theorem scaled :
    ∃ C : ℕ,∀ B≥ C,∀ N≥2,N≤ B^25 → ∀ U V : Dir,
      ∃ T : Finset Record,T.card≤ B^23 ∧ Lists U V N T := by
  obtain ⟨K,g⟩ := stream_bound
  obtain ⟨H,f⟩ := stationary_bound
  refine ⟨H+K+2,fun B b N h l U V => ?_⟩
  by_cases m : ∀ i,Moving V i
  · exact moving_list m (by omega) l (g B (by omega) N h l)
  push Not at m
  obtain ⟨i,e⟩ := m
  obtain ⟨T,a,w⟩ := stationary_list (U:=U) i e h (f B (by omega) N h l)
  rw [←pow_add] at a
  exact ⟨T,a.trans (Nat.pow_le_pow_right (by omega) (by decide)),w⟩

lemma choose_scale (b : 2^24≤ B) (l : B=Nat.nthRoot 24 N) :
    B^24≤ N ∧ N≤ B^25 := by
  have u : 1≤ B := (by decide : 1≤2^24).trans b
  constructor
  · rw [l]
    exact Nat.pow_nthRoot_le (.inl (by decide))
  have z : ¬(B+1)^24≤ N := mt (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr (by rw [←l];omega)
  refine (lt_of_not_ge z).le.trans ((Nat.pow_le_pow_left (show B+1≤2*B by omega) 24).trans ?_)
  rw [mul_pow,pow_succ' B 24]
  exact Nat.mul_le_mul_right _ b

theorem affine_records :
    ∃ C : ℕ,∀ N≥ C,∀ U V : Dir,∃ T : Finset Record,T.card^24≤ N^23 ∧
      ∀ r : Series N,OnLine U V (record r) → record r∈T := by
  obtain ⟨C,p⟩ := scaled
  refine ⟨(C+2^24)^24+2,fun N h U V => ?_⟩
  let B := Nat.nthRoot 24 N
  have b : C+2^24≤ B := (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr (by omega)
  obtain ⟨x,y⟩ := choose_scale (B:=B) (by omega) rfl
  obtain ⟨T,a,e⟩ := p B (by omega) N (by omega) y U V
  refine ⟨T,(Nat.pow_le_pow_left a 24).trans ?_,e⟩
  rw [←pow_mul,mul_comm 23 24,pow_mul]
  exact Nat.pow_le_pow_left x _

#print axioms scaled
#print axioms choose_scale
#print axioms affine_records
end
end SigmaArc

/-! The bound also counts records of the four prime pairs themselves, with a slightly smaller saving. A difference record needs only one further signed divisor to recover all four pairs. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {N B n i j : ℕ} {α : Type}
variable {U V : Dir} {r s : Series N}

abbrev Quad := Fin 4 → ℕ × ℕ
def full (r : Series N) : Quad := fun i => (r.q i,r.a i)

lemma full_unique (p : record r=record s) (h : base 0 r=base 0 s) : full r=full s := by
  have g : SigmaGraph.Same r s := by
    apply SigmaGraph.recover_all
    intro i u
    induction i with
    | zero => unfold base at h;exact_mod_cast h
    | succ i ih =>
      have a := congrFun p (⟨i,u⟩,false)
      simp [record,dataOf,ih (by omega)] at a
      exact a
  funext i
  exact Prod.ext (g i (Nat.le_of_lt_succ i.isLt)).1 (g i (Nat.le_of_lt_succ i.isLt)).2

lemma extra_base (h : 2≤ N) (z : Record) :
    ∃ T : Finset Quad,SigmaGraph.Small N T.card ∧
      ∀ r : Series N,record r=z → full r∈T := by
  by_cases b : ∃ r : Series N,record r=z
  case neg => exact ⟨∅,Or.inl (by simp),fun r k => (b ⟨r,k⟩).elim⟩
  obtain ⟨r,rfl⟩ := b
  obtain ⟨L,k,e⟩ := fixed_base r (i:=0) (by decide) h
  have f (x : ℤ) :
      ∃ w : Quad,∀ s : Series N,record s=record r → base 0 s=x → full s=w := by
    by_cases p : ∃ s : Series N,record s=record r ∧ base 0 s=x
    · obtain ⟨s,a,t⟩ := p
      exact ⟨full s,fun _ v u => full_unique (v.trans a.symm) (u.trans t.symm)⟩
    exact ⟨full r,fun s v u => (p ⟨s,v,u⟩).elim⟩
  choose F a using f
  refine ⟨L.image F,k.mono card_image_le,fun s u => ?_⟩
  have j : stepPair 0 s=stepPair 0 r := by
    exact (pair_of_record s 0).trans ((congrArg (fun t : Record => (t (0,false),t (0,true))) u).trans
      (pair_of_record r 0).symm)
  exact mem_image.mpr ⟨_,e s j,(a _ s u rfl).symm⟩

theorem affine_primes :
    ∃ C : ℕ,∀ N≥ C,∀ U V : Dir,∃ T : Finset Quad,T.card^48≤ N^47 ∧
      ∀ r : Series N,OnLine U V (record r) → full r∈T := by
  obtain ⟨C,g⟩ := SigmaGraph.uniform (d:=96) (by decide)
  obtain ⟨H,f⟩ := affine_records
  refine ⟨H+C+2,fun N h U V => ?_⟩
  obtain ⟨L,a,e⟩ := f N (by omega) U V
  choose M m using extra_base (show 2≤ N by omega)
  let n := Nat.nthRoot 48 N
  have k (z : Record) : (M z).card≤ n := by
    apply (Nat.le_nthRoot_iff (show 48≠0 by decide)).mpr
    by_contra! u
    have v := Nat.pow_lt_pow_left u (by decide : 2≠0)
    rw [←pow_mul] at v
    exact v.not_ge ((g _ _ (by omega) (m z).1).trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega)))
  refine ⟨L.biUnion M,?_,fun r u => mem_biUnion.mpr ⟨_,e r u,(m _).2 r rfl⟩⟩
  apply (Nat.pow_le_pow_left (card_biUnion_le_card_mul L M n (fun z _ => k z)) 48).trans
  rw [mul_pow,show 48=24*2 from rfl,pow_mul L.card,show 47=23*2+1 from rfl,pow_succ N (23*2),
    pow_mul N]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left a 2) (Nat.pow_nthRoot_le (.inl (by decide)))

#print axioms full_unique
#print axioms extra_base
#print axioms affine_primes
end
end SigmaArc

/-! A union of affine lines gives one list of first pairs. In a longer chain the covered window of three transitions may depend on the chain. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size Series)
variable {N B n i j : ℕ} {α : Type}
variable {U V : Dir} {r s : Series N}
def Across (L : Finset (Dir × Dir)) (a q : ℕ → ℕ) :=
  ∃ l∈L,OnLine l.1 l.2 (dataOf a q)

def initPair (z : Record) := (z (0,false),z (0,true))

theorem line_family :
    ∃ C : ℕ,∀ N≥ C,∀ L : Finset (Dir × Dir),
      ∃ S : Finset (ℤ × ℤ),S.card^24≤ L.card^24*N^23 ∧
      ∀ a q,SigmaGraph.Box N a q → Across L a q → SigmaGraph.pair a q∈S := by
  obtain ⟨C,b⟩ := affine_records
  refine ⟨C,fun N h L => ?_⟩
  choose T f using fun l : Dir × Dir => b N h l.1 l.2
  let k := Nat.nthRoot 24 (N^23)
  have z : (L.biUnion T).card≤ L.card*k := card_biUnion_le_card_mul _ _ _
    fun l _ => (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr (f l).1
  refine ⟨(L.biUnion T).image initPair,?_,?_⟩
  · apply (Nat.pow_le_pow_left (card_image_le.trans z) 24).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le (.inl (by decide)))
  rintro a q h ⟨l,e,v⟩
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨l,e,(f l).2 ⟨a,q,h⟩ v⟩,rfl⟩

theorem affine_hit (h : ℕ) :
    ∃ C : ℕ,∀ N≥ C,∀ L : Finset (Dir × Dir),L.card^(24*(h+1))≤ N^h →
      ∃ S : Finset (ℤ × ℤ),S.card^(24*h+23+1)≤ N^(24*h+23) ∧
      ∀ k : ℕ,∀ a q : ℕ → ℕ,
      (∀ i≤ k+1,(a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
        a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) →
      (∀ i< k+1,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      (∃ j,j+3≤ k+1 ∧ Across L (fun i => a (j+i)) (fun i => q (j+i))) →
      ∃ i< k,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈S := by
  obtain ⟨C,t⟩ := line_family
  refine ⟨C,fun N n L l => ?_⟩
  obtain ⟨S,b,p⟩ := t N n L
  refine ⟨S,?_,?_⟩
  · rw [show 24*h+23+1=24*(h+1) by omega,pow_mul S.card]
    apply (Nat.pow_le_pow_left b (h+1)).trans
    rw [mul_pow,←pow_mul,←pow_mul,show 24*h+23=h+23*(h+1) by omega,pow_add N h]
    exact Nat.mul_le_mul_right _ l
  rintro k a q u v ⟨j,hj,g⟩
  have w : SigmaGraph.Box N (fun i => a (j+i)) (fun i => q (j+i)) := by
    refine ⟨fun i hi => u (j+i) (by omega),?_⟩
    intro i hi
    simpa only [Nat.add_assoc] using v (j+i) (by omega)
  exact ⟨j,by omega,p _ _ w g⟩

#print axioms line_family
#print axioms affine_hit
end
end SigmaArc
