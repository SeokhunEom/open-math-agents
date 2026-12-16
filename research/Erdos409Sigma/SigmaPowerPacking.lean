import SigmaPowerStarts

/-! The first hypothesis of the reduction to counts in dyadic boxes. The proof uses the six-transition estimate without imposing a separate cap on the following terms. -/

namespace SigmaPowerStarts
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaPairTarget (unique_pair)
open SigmaPowerFamily (Family Bound)
variable {d m N X T b k i j L : ℕ} {a q r c : ℕ → ℕ}
variable {Q A : ℕ → ℕ → ℕ} {S : Finset ℕ}

/-- Near the cubic lower edge, six transitions have fewer than N distinct
states at index four, uniformly in the level. -/
def H1 : Prop :=
  ∃ e T : ℕ, 0 < e ∧ ∀ N ≥ T, ∀ S : Finset ℕ,
    (∀ x ∈ S, ∃ a q : ℕ → ℕ,
      (∀ i ≤ 6, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i) ∧
      (∀ i < 6, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧
      (a 0 * q 0^2)^e ≤ N^(3*e+1) ∧ a 4 * q 4^2 = x) →
    S.card < N

lemma growth (x₀ : ∀ i≤6,(a i).Prime ∧ (q i).Prime) (y₀ : ∀ i<6,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) (u : j≤6) :
    a j*q j^2≤6^6*(a 0*q 0^2) := by
  suffices a j*q j^2≤6^j*(a 0*q 0^2) from
    this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u))
  induction j with
  | zero => simp
  | succ j ih =>
    have x := (x₀ j (by omega)).1.pos
    have y := (x₀ j (by omega)).2.pos
    have l : q j≤q j^2 := Nat.le_self_pow (by decide) _
    have v : q j^2+q j+1≤3*q j^2 := by omega
    have f := Nat.mul_le_mul (show a j+1≤2*a j by omega) v
    rw [←y₀ _ u,show 2*a j*(3*q j^2)=6*(a j*q j^2) by ring] at f
    rw [pow_succ' 6 j,mul_assoc]
    exact (Nat.le_succ _).trans (f.trans (Nat.mul_le_mul_left _ (ih (by omega))))


theorem packing : H1 := by
  obtain ⟨d,T,p,t⟩ := SigmaPowerFamily.uniform 1
  obtain ⟨B,z⟩ := eventually_atTop.mp (fourth p t)
  refine ⟨20*d,max B (6^6),by omega,?_⟩
  intro N h S w
  have v : 6^6 ≤ N := (le_max_right ..).trans h
  have n : 1<N := by omega
  have b : S ⊆ col N d 4 := by
    intro x hx
    obtain ⟨a,q,u,f,s,rfl⟩ := w x hx
    have e : a 0*q 0^2≤N^4 := by
      apply (Nat.pow_le_pow_iff_left (show 20*d≠0 by positivity)).mp
      rw [←pow_mul]
      exact s.trans (Nat.pow_le_pow_right n.le (by omega))
    refine mem_col ⟨?_,f⟩ s (by decide)
    intro i hi
    obtain ⟨o,r,a',g,j,y,l⟩ := u i hi
    refine ⟨o,r,a',g,j,y,l,?_⟩
    apply (growth (fun _ b => ⟨(u _ b).1,(u _ b).2.1⟩) f hi).trans
    rw [pow_succ' N 4]
    exact Nat.mul_le_mul v e
  have r := (Nat.pow_le_pow_left (card_le_card b) _).trans (z N ((le_max_left ..).trans h))
  apply lt_of_not_ge
  intro j
  exact (Nat.pow_lt_pow_right n (Nat.lt_succ_self (10*d))).not_ge ((Nat.pow_le_pow_left j _).trans r)

#print axioms growth
#print axioms packing
end
end SigmaPowerStarts
