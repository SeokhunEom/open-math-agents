import SigmaStrandAll
import SigmaSurfAll
import SigmaBankAll

/-! A single polynomial argument of level below five quarters represents every
positive integer of polynomially bounded height in the algebraic closure over
the table field.  Two coprime moduli and a simultaneous bound on the whole
family of successive derivatives force one of them to vanish. -/

namespace SigmaHeadland
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical Topology
open SigmaVojta
open Real (log)
open SigmaVolumeTest (away)
open IntermediateField
open SigmaTables (constantField)
open SigmaLookup (rate rate_top)
open SigmaDune (base)
open SigmaWalnut (Stock Direction toll)
open SigmaChestnut (level)
open SigmaGale (positive close primitive evaluates modAt)
open SigmaStrand (PaysMany)
open Polynomial
variable {u : Ultrafilter ℕ} {V a x : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)} {Y : U u} {k d : ℕ} {ε : ℝ}

lemma choose (ξ : ℝ) (g : ξ<5/4) (d : ℕ) :
    ∃ (ε : ℝ) (k : ℕ),0<ε ∧ 1≤((k:ℝ)+1)*ε ∧
      (d:ℝ)+4*(k:ℝ)*(ξ-1+4*ε)<(k:ℝ)*(1-ε) := by
  let ε := (5-4*ξ)/18
  have p : 0<ε := by unfold ε;linarith only [g]
  obtain ⟨k,j⟩ := exists_nat_gt (((d:ℝ)+1)/ε)
  have h := (div_lt_iff₀ p).mp j
  refine ⟨ε,k,p,?_,?_⟩
  · linarith only [h,p,Nat.cast_nonneg (α:=ℝ) d]
  unfold ε at *
  linarith only [h]

lemma budget (s : Stock l a) (g : level V (N u a)<5/4)
    (m : ∀ᶠ i in u,0< x i ∧ x i≤ V i^d) :
    ∃ (ε : ℝ) (k : ℕ),0<ε ∧ 1≤((k:ℝ)+1)*ε ∧
      ∀ᶠ i in u,log (x i)+4*(k:ℝ)*(toll V a i+3*(ε*rate V i)) <
        (k:ℝ)*log (modAt k 0 (V i)) := by
  obtain ⟨ε,k,p,b,f⟩ := choose _ g d
  let δ := level V (N u a)-1+ε
  have g₀ : level V (N u a)<1+δ := by unfold δ;linarith only [p]
  refine ⟨ε,k,p,b,?_⟩
  filter_upwards [m,SigmaBank.limit s g₀,l.eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_gt_atTop 0)] with i v t n y
  have h := log_le_nat v.1 v.2
  rw [Nat.cast_pow,Real.log_pow] at h
  have j := mul_le_mul_of_nonneg_left (close 0 b n) (show (0:ℝ)≤ k by positivity)
  have k₀ := mul_le_mul_of_nonneg_left t (show (0:ℝ)≤ k by positivity)
  have f₀ := mul_lt_mul_of_pos_right f y
  unfold δ at k₀
  unfold rate at k₀ f₀ ⊢
  linarith only [h,j,k₀,f₀]

lemma stable (h : Direction l a P) (e : Y∈base l a) (k : ℕ) :
    P^[k] Y∈base l a := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact SigmaBank.closed h ih

lemma integrate (h : Direction l a P) (e : Y∈base l a) (z : P^[k] Y=0) :
    ∃ f : Polynomial (constantField l),aeval (N u a) f=Y := by
  induction k generalizing Y with
  | zero => exact ⟨0,by rw [map_zero];exact z.symm⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at z
    obtain ⟨f,j⟩ := ih (SigmaBank.closed h e) z
    obtain ⟨F,r⟩ := primitive f
    have t : Y-aeval (N u a) F∈constantField l :=
      SigmaBank.constant h (sub_mem e (evaluates l a F))
        (by rw [map_sub,SigmaBank.chain h,r,j,sub_self])
    refine ⟨C (⟨_,t⟩ : constantField l)+F,?_⟩
    rw [map_add,aeval_C]
    exact sub_add_cancel _ _

lemma vanish (h : Direction l a P) (g : level V (N u a)<5/4) (z : N u x∈base l a)
    (m : ∀ᶠ i in u,0< x i ∧ x i≤ V i^d) : ∃ j : ℕ,P^[j] (N u x)=0 := by
  by_contra! n
  obtain ⟨ε,k,p,b,t⟩ := budget h.seed g m
  let Y : ℕ → U u := fun j => P^[j] (N u x)
  have shift (j : ℕ) : Y (j+1)=P (Y j) := Function.iterate_succ_apply' ..
  have y (j : Fin k) : Y j.val∈base l a := stable h z _
  have r (j : Fin k) : P (Y j.val)≠0 := by rw [←shift];exact n _
  have e (b₀ : ℕ) := SigmaStrand.barrier h y r p b b₀
  have w : ∀ᶠ i in u,∀ j : Fin (k+1),(Y j.val).rep i≠0 :=
    eventually_all.mpr (fun j => away (show Y j.val≠0 from n _))
  have o : ∀ᶠ i in u,(Y 0).rep i=(x i:ℚ) := eventually_rep_mk _ _
  obtain ⟨i,t₀,w₀,o₀,e₀,e₁⟩ := (t.and (w.and (o.and ((e 0).and (e 1))))).exists
  let f j := (Y j).rep i
  have n₀ (j : ℕ) (h : j≤ k) : f j≠0 := w₀ ⟨j,Nat.lt_succ_of_le h⟩
  have j : log (f 0:ℝ)+4*(k:ℝ)*(toll V a i+3*(ε*rate V i)) <
      (k:ℝ)*log (modAt k 0 (V i)) := by
    rw [show f 0=(x i:ℚ) from o₀,Rat.cast_natCast]
    exact t₀
  have q := SigmaSound.either (y:=f) (a:=x i) o₀ n₀ (positive k 0 _) (positive k 1 (V i))
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)) j
  simp only [f,shift] at q
  exact q.elim e₀ e₁

theorem represent_of (s : Stock l a) (g : level V (N u a)<5/4)
    (h : N u x∈base l a) (m : ∀ᶠ i in u,0< x i ∧ x i≤ V i^d) :
    ∃ f : Polynomial (constantField l),aeval (N u a) f=N u x := by
  obtain ⟨P,r⟩ := SigmaWalnut.direction_exists s
  obtain ⟨_,v⟩ := vanish r g h m
  exact integrate r h v

theorem represent (s : Stock l a) (g : level V (N u a)<5/4)
    (h : N u x∈base l a) (m : ∀ᶠ i in u,0< x i ∧ x i≤ V i^7) :
    ∃ f : Polynomial (constantField l),aeval (N u a) f=N u x :=
  represent_of s g h m

#print axioms choose
#print axioms budget
#print axioms stable
#print axioms integrate
#print axioms vanish
#print axioms represent_of
#print axioms represent

end
end SigmaHeadland

