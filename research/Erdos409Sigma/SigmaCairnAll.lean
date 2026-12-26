import SigmaRidgeAll
import SigmaForeshoreAll

/-! From connected components to listed positive evaluations for every admissible path. -/

/- Encode all the tests, the unit and one positive seed as the zero set of one positive semidefinite sextic. -/

namespace SigmaCairn
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaProbes (Cube tensor form sample Relations)
open SigmaForeshore (eval basis)
open SigmaWidePath (Tables)
open SigmaRidge (Form)
variable {I : Type} [Fintype I] {X o a x b r : I → ℚ}
variable {W : (Cube I → ℚ) → Prop} {t z : Option I → ℝ}

def coords (t : Option I → ℝ) (i : I) := t (some i)

def locus (W : (Cube I → ℚ) → Prop) (o a : I → ℚ) (t : Option I → ℝ) :=
  (realForm o (coords t)-1)^2 + (realForm a (coords t)*t none^2-1)^2 +
    ∑ j∈basis W,eval j (coords t)^2

lemma linear (o : I → ℚ) : Form 1 (fun t => realForm o (coords t)) := by
  unfold realForm coords
  exact Form.sum univ (fun i _ => (Form.var (some i)).smul (o i:ℝ))

lemma cubic (j : Cube I → ℚ) : Form 3 (fun t => eval j (coords t)) := by
  unfold eval coords
  exact Form.sum univ (fun i _ => (((Form.var (some i.1)).mul (Form.var (some i.2.1))).mul
    (Form.var (some i.2.2))).smul (j i:ℝ))

lemma sextic (W : (Cube I → ℚ) → Prop) (o a : I → ℚ) :
    Form 6 (locus W o a) := by
  have d : Form 3 (fun t => realForm a (coords t)*t none^2) :=
    (linear a).mul ((Form.var none).pow 2)
  exact ((((linear o).sub (Form.any 1 1)).pow 2).mono (by decide) |>.add
    ((d.sub (Form.any 3 1)).pow 2)).add (Form.sum (basis W) fun j _ => (cubic j).pow 2)

lemma nonneg (W : (Cube I → ℚ) → Prop) (o a : I → ℚ) (t : Option I → ℝ) :
    0≤ locus W o a t := by
  unfold locus
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

lemma zeros : locus W o a t=0 ↔ realForm o (coords t)=1 ∧
    realForm a (coords t)*t none^2=1 ∧ ∀ j,W j → eval j (coords t)=0 := by
  unfold locus
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _),add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff,sub_eq_zero,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨SigmaForeshore.test,fun h j q => h _ (SigmaForeshore.subset _ j q)⟩

#print axioms coords
#print axioms locus
#print axioms linear
#print axioms cubic
#print axioms sextic
#print axioms nonneg
#print axioms zeros

end
end SigmaCairn

/- Positivity of a continuous linear expression propagates along a component on which it cannot vanish. -/

namespace SigmaCairn
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaProbes (Cube tensor form sample Relations)
open SigmaForeshore (eval basis)
open SigmaWidePath (Tables)
open SigmaRidge (Form)
variable {I : Type} [Fintype I] {X o a x b r : I → ℚ}
variable {W : (Cube I → ℚ) → Prop} {t z : Option I → ℝ}

def origin (X a : I → ℚ) (i : Option I) : ℝ :=
  i.elim (Real.sqrt ((form a X:ℚ):ℝ))⁻¹ (fun j => (X j:ℝ))

lemma real_origin (e X a : I → ℚ) :
    realForm e (coords (origin X a))=((form e X:ℚ):ℝ) := by
  simp only [form,realForm,coords,origin,Option.elim_some,Rat.cast_sum,Rat.cast_mul]

lemma origin_zero (e : form o X=1) (d : 0< form a X)
    (h : ∀ j,W j → eval j (fun i => (X i:ℝ))=0) : locus W o a (origin X a)=0 := by
  rw [zeros,real_origin,real_origin,e,Rat.cast_one]
  refine ⟨rfl,?_,h⟩
  have v : (0:ℝ)<((form a X:ℚ):ℝ) := by exact_mod_cast d
  change ((form a X:ℚ):ℝ)*(Real.sqrt ((form a X:ℚ):ℝ))⁻¹^2=1
  rw [inv_pow,Real.sq_sqrt v.le,mul_inv_cancel₀ v.ne']

lemma seed (h : locus W o a t=0) : 0< realForm a (coords t) := by
  by_contra! d
  have c := mul_nonpos_of_nonpos_of_nonneg d (sq_nonneg (t none))
  rw [(zeros.mp h).2.1] at c
  norm_num at c

lemma equation (h : locus W o a t=0) (g : W (SigmaSwan.product o x b r)) :
    realForm b (coords t) * realForm r (coords t)=realForm x (coords t) := by
  obtain ⟨c,_,v⟩ := zeros.mp h
  have f := v _ g
  rw [SigmaForeshore.eval_product,c,mul_one,mul_one,mul_one,sub_eq_zero] at f
  exact f

lemma propagate {S : Set (Option I → ℝ)} (p : IsPreconnected S)
    (g : origin X a∈S) (h : 0< form b X)
    (w : ∀ t∈S,realForm b (coords t)≠0) :
    ∀ t∈S,0< realForm b (coords t) := by
  intro t m
  by_contra! e
  have l : 0≤ realForm b (coords (origin X a)) := by
    rw [real_origin];exact_mod_cast h.le
  obtain ⟨z,f,n⟩ := p.intermediate_value m g (linear b).continuous.continuousOn
    (show (0:ℝ)∈Set.Icc (realForm b (coords t)) (realForm b (coords (origin X a))) from ⟨e,l⟩)
  exact w _ f n

#print axioms origin
#print axioms real_origin
#print axioms origin_zero
#print axioms seed
#print axioms equation
#print axioms propagate

end
end SigmaCairn

/- One real point witnesses every permitted derivation, even with no uniform bound on its length. -/

namespace SigmaCairn
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaProbes (Cube tensor form sample Relations)
open SigmaForeshore (eval basis)
open SigmaWidePath (Tables)
open SigmaRidge (Form)
variable {I : Type} [Fintype I] {X o a x b r : I → ℚ}
variable {W : (Cube I → ℚ) → Prop} {t z : Option I → ℝ}

lemma plus (b r : I → ℚ) (Y : I → ℝ) :
    realForm (b+r) Y=realForm b Y+realForm r Y := by
  simp only [realForm,Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]

theorem preserve (h : locus W o a (origin X a)=0)
    (u : z∈connectedComponentIn {t | locus W o a t=0} (origin X a)) :
    Guard W X o a (coords z) := by
  let S := connectedComponentIn {t | locus W o a t=0} (origin X a)
  have m : origin X a∈S := mem_connectedComponentIn h
  have p : IsPreconnected S := isPreconnected_connectedComponentIn
  have l : ∀ t∈S,locus W o a t=0 := fun _ q => connectedComponentIn_subset {t | locus W o a t=0} (origin X a) q
  let T (e : I → ℚ) := e=0 ∨ ∀ t∈S,0< realForm e (coords t)
  refine ⟨T,Or.inr ?_,Or.inr (fun t q => seed (l t q)),Or.inl rfl,?_,?_,?_⟩
  · intro t q
    rw [(zeros.mp (l _ q)).1]
    exact zero_lt_one
  · intro e f v w
    rcases v with rfl|v
    · rwa [zero_add]
    rcases w with rfl|w
    · rw [add_zero];exact Or.inr v
    right
    intro t q
    rw [plus]
    exact add_pos (v t q) (w t q)
  · intro e v g
    rcases v with rfl|v
    · simp [form] at g
    exact v _ u
  intro x b r v _ d e j
  have w : ∀ t∈S,realForm b (coords t) * realForm r (coords t)=realForm x (coords t) :=
    fun t q => equation (l t q) j
  rcases v with rfl|v
  · have q := w _ m
    simp only [real_origin,form,Pi.zero_apply,zero_mul,sum_const_zero,Rat.cast_zero] at q
    have y : 0< realForm b (coords (origin X a)) * realForm r (coords (origin X a)) := by
      rw [real_origin,real_origin];exact_mod_cast mul_pos d e
    simp only [real_origin,form] at y
    exact ((ne_of_gt y) q).elim
  have c : ∀ t∈S,realForm b (coords t) * realForm r (coords t)≠0 :=
    fun t q => (w t q).trans_ne (v t q).ne'
  exact ⟨Or.inr (propagate p m d fun t q => left_ne_zero_of_mul (c t q)),
    Or.inr (propagate p m e fun t q => right_ne_zero_of_mul (c t q))⟩

#print axioms plus
#print axioms preserve

end
end SigmaCairn

/- A finite list of real evaluations depending only on the listed data suffices for all path signs. -/

namespace SigmaCairn
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaProbes (Cube tensor form sample Relations)
open SigmaForeshore (eval basis)
open SigmaWidePath (Tables)
open SigmaRidge (Form)
variable {I : Type} [Fintype I] {X o a x b r : I → ℚ}
variable {W : (Cube I → ℚ) → Prop} {t z : Option I → ℝ}

theorem choices (W : (Cube I → ℚ) → Prop) (o a : I → ℚ) :
    ∃ G : Fin (7^Fintype.card (Option I)) → I → ℝ,∀ X,form o X=1 → 0< form a X →
      (∀ j,W j → eval j (fun i => (X i:ℝ))=0) → ∃ k,Guard W X o a (G k) := by
  obtain ⟨Y,c,d⟩ := (sextic W o a).exists_reps (nonneg W o a)
  obtain ⟨A,b⟩ := SigmaWidePath.list Y c
  refine ⟨fun k => coords (A k),?_⟩
  intro X e p h
  have l := origin_zero e p h
  obtain ⟨z,m,f⟩ := d _ l
  obtain ⟨k,q⟩ := b z m
  exact ⟨k,by change Guard W X o a (coords (A k));rw [q];exact preserve l f⟩

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {Z : I → U u}
variable {V : ℕ → (Cube I → ℚ) → Prop} {E D : ℕ → I → ℚ}

theorem listed (s : Relations u N (tensor Z Z Z) V)
    (o : Small u N plain E) (a : Small u N plain D)
    (h₁ : ∀ᶠ i in u,form (E i) (sample Z i)=1)
    (h₂ : ∀ᶠ i in u,0< form (D i) (sample Z i)) :
    ∃ G : ℕ → I → ℝ,Small u N plain G ∧
      ∀ᶠ i in u,Guard (V i) (sample Z i) (E i) (D i) (G i) := by
  choose g v using choices (I:=I)
  have j : ∀ᶠ i in u,∃ k,Guard (V i) (sample Z i) (E i) (D i) (g (V i) (E i) (D i) k) := by
    filter_upwards [h₁,h₂,SigmaForeshore.sample_sound s] with i e p h
    exact v _ _ _ _ e p h
  obtain ⟨k,t⟩ := Ultrafilter.eventually_exists_iff.mp j
  exact ⟨_,(s.1.pair (o.pair a)).map (fun d => g d.1 d.2.1 d.2.2 k),t⟩

theorem universal (l : Tendsto N u atTop) (_v : LinearIndependent (Tables l) Z)
    (_b : ∀ᶠ i in u,SigmaMinor.Bounded (N i^5) (sample Z i))
    (s : Relations u N (tensor Z Z Z) V)
    (o : Small u N plain E) (a : Small u N plain D)
    (h₁ : ∀ᶠ i in u,form (E i) (sample Z i)=1)
    (h₂ : ∀ᶠ i in u,0< form (D i) (sample Z i)) :
    ∃ G : ℕ → I → ℝ,Small u N plain G ∧
      ∀ᶠ i in u,Guard (V i) (sample Z i) (E i) (D i) (G i) :=
  listed s o a h₁ h₂

#print axioms choices
#print axioms listed
#print axioms universal

end
end SigmaCairn
