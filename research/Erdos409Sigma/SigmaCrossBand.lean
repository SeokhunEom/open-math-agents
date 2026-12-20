import SigmaCrossStrips
import SigmaCrossRange

/-! Bound the number of partners in one band of successor primes in either orientation. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}

def Bands (N e : ℕ) :=
  ∀ M ≥ N, ∀ t z : ℕ, ∀ T : Finset ℕ,
    ((∀ i ∈ T, t ≤ i ∧ i ≤ t+M ∧ Next N M i z) ∨
     (∀ i ∈ T, t ≤ i ∧ i ≤ t+M ∧ Next N M z i)) → T.card^(16*e) ≤ M

lemma strip (v : 0 < e) (p : 0 < N) (u : Bands N e)
    (l : N≤ M) (f : Bool) (z : ℕ) (s : ∀ x∈S,Pass N M e z x f) :
    S.card≤2*limit (2*e) N := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,w⟩
  · simp
  obtain ⟨r,_,a,d⟩ := (s x w).2
  have top := d.le.trans a.dst.base
  have t : ∀ i∈S,i/M∈range (high (2*e) N/N+1) :=
    fun _ b => mem_range.mpr (Nat.lt_succ_of_le (s _ b).1)
  let m := Nat.nthRoot (16*e) M
  refine le_trans (card_le_mul_card_image_of_maps_to t m ?_) ?_
  · intro k _
    apply (Nat.le_nthRoot_iff (by omega : 16*e≠0)).mpr
    apply u M l (k*M) z
    have g (i) (h : i∈S.filter fun j => j/M=k) :
        k*M ≤ i ∧ i ≤ k*M+M ∧
          Next N M (oriented f z i).1 (oriented f z i).2 := by
      obtain ⟨y,j⟩ := mem_filter.mp h
      rw [←j]
      have a := Nat.mod_add_div i M
      rw [mul_comm] at a
      have b := Nat.mod_lt i (p.trans_le l)
      exact ⟨Nat.div_mul_le_self i M,by omega,(s _ y).2⟩
    cases f
    · exact .inr g
    exact .inl g
  rw [card_range]
  apply SigmaTall.bins (by omega) p
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,show 4*(2*e)*2=16*e by omega]
  exact ((Nat.le_nthRoot_iff (by omega : 16*e≠0)).mp le_rfl).trans top

#print axioms strip
end
end SigmaCross
