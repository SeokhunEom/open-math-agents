import SigmaCairnPath

/-! Each family of rational cubic equations admits a finite test chosen
from the family itself. The bound on the size of this test works uniformly
over listed predicates. -/

namespace SigmaForeshore
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaProbes (Cube tensor form lift sample Relations form_lift lift_sample)
open SigmaCairn (realForm)
variable {I : Type} [Fintype I]

section
variable {W : (Cube I → ℚ) → Prop}

def basis (W : (Cube I → ℚ) → Prop) : Finset (Cube I → ℚ) :=
  (Submodule.exists_finset_span_eq_linearIndepOn ℚ {j|W j}).choose

lemma subset (W : (Cube I → ℚ) → Prop) : ∀ j∈basis W,W j :=
  fun _ t => (Submodule.exists_finset_span_eq_linearIndepOn ℚ {j|W j}).choose_spec.1 t

lemma card (W : (Cube I → ℚ) → Prop) :
    (basis W).card ≤ Module.finrank ℚ (Cube I → ℚ) :=
  (Submodule.exists_finset_span_eq_linearIndepOn ℚ {j|W j}).choose_spec.2.1.trans_le
    (Submodule.finrank_le _)

lemma covers {j : Cube I → ℚ} (e : W j) :
    j ∈ Submodule.span ℚ (basis W : Set (Cube I → ℚ)) := by
  have g := (Submodule.exists_finset_span_eq_linearIndepOn ℚ {j|W j}).choose_spec.2.2.1
  unfold basis
  rw [g]
  exact Submodule.subset_span e

def eval (j : Cube I → ℚ) (Y : I → ℝ) :=
  ∑ xyz : Cube I,(j xyz:ℝ)*(Y xyz.1 * Y xyz.2.1 * Y xyz.2.2)

lemma reduce {R : Type} [Field R] [CharZero R] (Z : Cube I → R)
    (h : ∀ j∈basis W,∑ t,(j t:R)*Z t=0) :
    ∀ j,W j → ∑ t,(j t:R)*Z t=0 := by
  intro j e
  have a := covers e
  clear e
  induction a using Submodule.span_induction with
  | mem j g => exact h j g
  | zero => simp
  | add x y _ _ a b =>
    simp only [Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib,a,b,add_zero]
  | smul c x _ a =>
    simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,←mul_sum,a,mul_zero]

lemma test {Y : I → ℝ} (h : ∀ j∈basis W,eval j Y=0) :
    ∀ j,W j → eval j Y=0 :=
  reduce (tensor Y Y Y) h

lemma rational {Y : Cube I → ℚ} (h : ∀ j∈basis W,form j Y=0) :
    ∀ j,W j → form j Y=0 := by
  unfold form at *
  simpa using reduce (W:=W) Y (by simpa using h)

lemma eval_product (o a b r : I → ℚ) (Y : I → ℝ) :
    eval (SigmaSwan.product o a b r) Y =
      realForm b Y * realForm r Y * realForm o Y - realForm a Y * realForm o Y * realForm o Y := by
  let f := fun v : I → ℚ => fun i => (v i:ℝ)
  have e : (fun t => (SigmaSwan.product (R:=ℚ) o a b r t:ℝ)) =
      SigmaSwan.product (f o) (f a) (f b) (f r) := by
    funext t
    simp only [SigmaSwan.product,Pi.sub_apply,tensor,Rat.cast_sub,Rat.cast_mul,f]
  change form (fun t => (SigmaSwan.product (R:=ℚ) o a b r t:ℝ)) (tensor Y Y Y) = _
  rw [e,SigmaSwan.product,SigmaProbes.form_sub,SigmaProbes.product,SigmaProbes.product]
  rfl

end

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {Z : I → U u}
variable {W : ℕ → (Cube I → ℚ) → Prop}

lemma sound_at {A : Cube I → U u} (s : Relations u N A W)
    (f : ℕ → Cube I → ℚ) (g : Small u N plain f) :
    ∀ᶠ i in u,W i (f i) → form (f i) (sample A i)=0 := by
  by_cases t : ∀ᶠ i in u,W i (f i)
  · have e := (s.2 f g).mpr t
    rw [←lift_sample A,form_lift] at e
    exact (mk_eq_zero.mp e).mono fun _ h _ => h
  exact (Ultrafilter.eventually_not.mpr t).mono fun _ h e => (h e).elim

theorem sound (s : Relations u N (tensor Z Z Z) W) :
    ∀ᶠ i in u,∀ j,W i j → form j (sample (tensor Z Z Z) i)=0 := by
  choose E g using fun B : (Cube I → ℚ) → Prop => SigmaWidePath.list (basis B) (card B)
  have h (n : Fin (Module.finrank ℚ (Cube I → ℚ))) :=
    sound_at s (fun i => E (W i) n) (s.1.map fun B => E B n)
  filter_upwards [eventually_all.mpr h] with i t
  apply rational
  intro j w
  obtain ⟨n,e⟩ := g _ _ w
  rw [←e]
  exact t n (e.symm ▸ subset _ _ w)

lemma tensor_sample (Z : I → U u) :
    ∀ᶠ i in u,sample (tensor Z Z Z) i=tensor (sample Z i) (sample Z i) (sample Z i) := by
  have h (t : Cube I) : ∀ᶠ i in u,
      sample (tensor Z Z Z) i t=tensor (sample Z i) (sample Z i) (sample Z i) t := by
    apply mk_eq_mk.mp
    let a := Z t.1
    let b := Z t.2.1
    let c := Z t.2.2
    change liftQ u (a*b*c).rep = liftQ u (a.rep*b.rep*c.rep)
    rw [mk_rep,map_mul,map_mul,mk_rep,mk_rep,mk_rep]
  exact (eventually_all.mpr h).mono fun _ t => funext t

lemma eval_sample (j : Cube I → ℚ) (X : I → ℚ) :
    eval j (fun a => (X a:ℝ)) = (form j (tensor X X X):ℚ) := by
  simp only [eval,form,tensor,Rat.cast_sum,Rat.cast_mul]

theorem sample_sound (s : Relations u N (tensor Z Z Z) W) :
    ∀ᶠ i in u,∀ j,W i j → eval j (fun a => (sample Z i a:ℝ))=0 := by
  filter_upwards [sound s,tensor_sample Z] with i h t j w
  rw [eval_sample,←t,h j w,Rat.cast_zero]

#print axioms basis
#print axioms subset
#print axioms card
#print axioms covers
#print axioms eval
#print axioms reduce
#print axioms test
#print axioms rational
#print axioms eval_product
#print axioms sound_at
#print axioms sound
#print axioms tensor_sample
#print axioms eval_sample
#print axioms sample_sound

end
end SigmaForeshore
