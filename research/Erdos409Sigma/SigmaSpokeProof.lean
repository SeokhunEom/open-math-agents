import SigmaSpokeAll
import OAI.NumberTheory.ABC.Main

/-!
Supply the support bound for SigmaSpoke from the abc theorem.
The only Sigma dependency is the Mathlib-only SigmaSpokeAll.
-/

-- OpenAI, The abc conjecture, classical version, December 2026.
-- Source https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean
namespace SigmaSpoke.Lift
open ArithmeticFunction Finset
open OAI.NumberTheory.ABC (radical)
open scoped ArithmeticFunction.sigma
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos393.erdos_393.R1.H1.R1.H2.lean#L61-L71 (via LTS Wiki)
lemma pairwise_of_sum (A B : ℕ) (hAB : A.Coprime B) :
    ({A, B, A + B} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : A.Coprime (A + B) := Nat.coprime_self_add_right.mpr hAB
  have h2 : B.Coprime (A + B) := Nat.coprime_add_self_right.mpr hAB.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def Packet (X R : ℕ) : Prop :=
  ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ X ≤ g*(a+b) ∧
    g * rad (a*b*(a+b)) ≤ R

def PowerBound (d K : ℕ) :=
  ∀ a b : ℕ, 0<a → 0<b → a.Coprime b → (a+b)^d ≤ K*(rad (a*b*(a+b)))^(d+1)

theorem power_bound {d : ℕ} (dp : 0 < d) : ∃ K, PowerBound d K := by
  have d0 : (0:ℝ)<d := by exact_mod_cast dp
  obtain ⟨K,hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
    (1/(d:ℝ)) (by positivity)
  obtain ⟨T,t⟩ := exists_nat_gt K
  refine ⟨T^d,?_⟩
  intro a b ap bp cop
  have h := hK a b (a+b) ap bp (by omega) (pairwise_of_sum a b cop) rfl
  have l := h.le.trans (mul_le_mul_of_nonneg_right t.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have u := pow_le_pow_left₀ (Nat.cast_nonneg _) l d
  have e : (1+1/(d:ℝ))*d=((d+1:ℕ):ℝ) := by
    push_cast
    field_simp
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _),e,Real.rpow_natCast] at u
  change (a+b)^d ≤ T^d * (radical (a*b*(a+b)))^(d+1)
  exact_mod_cast u

lemma packet_power {K X R d : ℕ} (abc : PowerBound d K)
    (h : Packet X R) : X^d ≤ K*R^(d+1) := by
  obtain ⟨a,b,g,ap,bp,cp,gp,high,low⟩ := h
  calc
    _ ≤ (g*(a+b))^d := Nat.pow_le_pow_left high _
    _ ≤ g^(d+1)*(K*rad (a*b*(a+b))^(d+1)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right gp (by omega)) (abc a b ap bp cp)
    _ = K*(g*rad (a*b*(a+b)))^(d+1) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)

lemma loose {A B X Y : ℕ} (first : ∀ r : ℕ, r.Prime → r ∣ X → r ∣ A)
    (last : ∀ r : ℕ, r.Prime → r ∣ Y → r ∣ B) (aa : 0< A) (bb : 0< B)
    (yp : 0< Y) (lt : Y< X) : Packet X (A*B*(X-Y)) := by
  let g := X.gcd Y
  let a := Y/g
  let t := X/g
  let b := t-a
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (yp.trans lt)
  have ga : g*a=Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  have gt : g*t=X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have ap : 0 < a := Nat.pos_of_mul_pos_left (ga.symm ▸ yp : 0 < g*a)
  have al : a < t := lt_of_mul_lt_mul_left (by rw [ga,gt]; exact lt) (Nat.zero_le g)
  have bp : 0 < b := Nat.sub_pos_of_lt al
  have ab : a+b=t := Nat.add_sub_of_le al.le
  have cp : a.Coprime b := (Nat.coprime_sub_self_right al.le).mpr
    (Nat.coprime_div_gcd_div_gcd gp).symm
  refine ⟨a,b,g,ap,bp,cp,gp,by rw [ab,gt],?_⟩
  have gb : g*b=X-Y := by rw [←gt,←ga,←Nat.mul_sub_left_distrib]
  have pos : 0 < A*B*b := by positivity
  have dv : rad (a*b*(a+b)) ∣ A*B*b := by
    apply (Nat.prod_primeFactors_dvd_iff pos.ne').mpr
    intro r hr
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,pos.ne'⟩
    rw [ab] at d
    rcases pr.dvd_mul.mp d with k|k
    · rcases pr.dvd_mul.mp k with u|u
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (last r pr (ga ▸ dvd_mul_of_dvd_right u _)) _) _
      · exact dvd_mul_of_dvd_right u _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (first r pr (gt ▸ dvd_mul_of_dvd_right k _)) _) _
  exact (Nat.mul_le_mul_left g (Nat.le_of_dvd pos dv)).trans_eq (by rw [←gb]; ring)

theorem law : ∃ K, Law K := by
  obtain ⟨K,v⟩ := power_bound (by decide : 0 < (21:ℕ))
  refine ⟨K,?_⟩
  intro X Y A B xp lt ap bp h j
  have a := loose j h bp ap xp lt
  rw [mul_comm B A] at a
  exact packet_power v a

theorem absolute : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 < n →
    (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    let X := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (X i)) ∨ Claim C X := by
  obtain ⟨K,w⟩ := law
  refine ⟨K*48^22+1, Nat.succ_pos _, ?_⟩
  intro n hn ok X
  rcases direct w n hn ok with e|e
  · exact Or.inl e
  right
  intro i k q r a b c h l
  exact (e i k q r a b c h l).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

#print axioms power_bound
#print axioms law
#print axioms absolute
end
end SigmaSpoke.Lift
