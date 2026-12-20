import SigmaCargoLimit

/-! A propagated state determines the remaining prime once the multiplier is known. -/

namespace SigmaCargo
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}
variable {T : Set (U u)} {x a c y b q : ℕ → ℕ}

structure Saturated (w : ℕ) (l : Tendsto V u atTop) (L : ℕ → ℕ) (T : Set (U u)) : Prop where
  stop : ¬Extension w l L T

lemma spaces (l : Tendsto V u atTop) (h : Scale w u V L r) :
    ∃ T : Set (U u),T.Finite ∧ N u r∈field l T ∧ T.ncard≤2*w+1 ∧ Saturated w l L T := by
  obtain ⟨T,t,b,e,j⟩ := saturate l h
  exact ⟨T,t,le_acl _ (subset_adjoin _ _ b),e,⟨j⟩⟩

abbrev live (u : Ultrafilter ℕ) (V L : ℕ → ℕ) (w : ℕ) (x a c y b : ℕ → ℕ) :=
  ∀ᶠ i in u,Cell w (L (V i)) (x i) (a i) (c i) (y i) (b i)

lemma ready (g : live u V L w x a c y b)
    (h : N u a*(N u x)^2 ∈ field l T) (t : N u c ∈ field l T)
    (z : N u x ∉ field l T) :
    Ready w l L T ⟨x,a,c,y,b⟩ ∧ Paid u V L ⟨x,a,c,y,b⟩ := by
  refine ⟨⟨g.mono fun _ e => e.row,?_,h,t,z⟩,g.mono fun _ e => e.high.le⟩
  filter_upwards [g] with i e
  exact (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ e.ap).trans
    ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))

lemma capture (s : Saturated w l L T) (g : live u V L w x a c y b)
    (h : N u a*(N u x)^2 ∈ field l T) (t : N u c ∈ field l T) :
    N u x∈field l T := by
  by_contra z
  exact s.stop (.inl ⟨_,ready g h t z⟩)

lemma divide {x a : U u} (hx : x≠0) (h : a*x^2 ∈ field l T) (e : x ∈ field l T) :
    a∈field l T := by
  rw [←mul_div_cancel_right₀ a (pow_ne_zero 2 hx)]
  exact (field l T).div_mem h (pow_mem e _)

lemma one (u : Ultrafilter ℕ) : N u (fun _ => 1)=1 := by
  unfold N
  simp only [Nat.cast_one]
  exact map_one (liftQ u)

lemma advance (g : live u V L w x a c y b) :
    N u b*(N u y)^2=out (N u x) (N u a) (N u c) := by
  apply eq_sub_iff_add_eq.mpr
  have e := N_eq (g.mono fun _ z => z.eq)
  rw [N_add,SigmaRank.eval_state,one,N_mul,N_mul,N_add,N_add,N_add,one] at e
  simp only [sq,N_mul] at e ⊢
  exact e

lemma propagate (s : Saturated w l L T) (g : live u V L w x a c y b)
    (h : N u a*(N u x)^2 ∈ field l T) (t : N u c ∈ field l T) :
    N u x∈field l T ∧ N u a∈field l T ∧ N u b*(N u y)^2∈field l T := by
  have z := capture s g h t
  have v : N u x≠0 := mk_ne_zero.mpr (g.mono fun _ w => Nat.cast_ne_zero.mpr w.xp.ne')
  have e := divide v h z
  refine ⟨z,e,?_⟩
  rw [advance g,out]
  exact sub_mem (mul_mem (mul_mem t (add_mem e (one_mem _)))
    (add_mem (add_mem (pow_mem z _) z) (one_mem _))) (one_mem _)

#print axioms spaces
#print axioms capture
#print axioms advance
#print axioms propagate
end
end SigmaCargo
