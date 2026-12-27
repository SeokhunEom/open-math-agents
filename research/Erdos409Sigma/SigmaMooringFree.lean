import SigmaMooringAll

/-! A coprime factor of a known integer can be adjoined without
reducing the remaining budget. The multiplicity may be any positive
integer coprime to the chosen factor. -/

namespace SigmaMooring
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Transcendence.FieldDerivation
open ArithmeticJacobian
open scoped Classical
open SigmaQuota (Slot Earns line enters)
open SigmaRank (unit_nat ord_strict ld ld_pow ld_mul)
open SigmaReef (Credit)
open SigmaLookup (rate_top)
open IntermediateField
open Real (log)
variable {u : Ultrafilter ℕ} {M A Q : ℕ → ℕ} {l : Tendsto M u atTop}
variable {E F : IntermediateField ℚ (U u)} {n D : ℕ} {ε : ℝ}

/-- At a finite prime where the first chart has nonzero cost,
the complementary factor and the multiplicity are both units. -/
lemma cover {q a : ℕ} (d : 0<n) (p : 0<q) (t : 0<a)
    (g : q.Coprime a) (k : q.Coprime n) (v : Place ℚ) :
    fee (q:ℚ) v≤log (v.abv 1) ∨ fee (a:ℚ) v≤log (v.abv (-(n:ℚ))) := by
  cases v with
  | inf v =>
    left
    rw [map_one,Real.log_one]
    exact penalty_le ..
  | fin v =>
    by_cases good : v.abv (q:ℚ)=1
    · left
      rw [map_one,Real.log_one,fee_zero (v:=v.place) good]
    have e := ord_strict (by exact_mod_cast p.ne' : (q:ℤ)≠0)
      (by rw [Int.cast_natCast];exact good : v.abv (((q:ℤ):ℚ))≠1)
    right
    rw [fee_zero (v:=v.place) (unit_nat e t g),Place.abv_fin,map_neg_eq_map,
      unit_nat e d k,Real.log_one]

structure Part (u : Ultrafilter ℕ) (A Q : ℕ → ℕ) (n : ℕ) : Prop where
  pos : 0<n
  rows : ∀ᶠ i in u,0< Q i ∧ 0< A i ∧ (Q i).Coprime (A i) ∧ (Q i).Coprime n

lemma Part.credit (p : Part u A Q n) (s : N u Q∈small (rate_top l))
    (m : N u A*N u Q^n∈E.acl) (x : N u Q∉E.acl) : Credit l E (N u Q) 0 := by
  obtain ⟨D,k,r⟩ := SigmaReef.locate x
  have a : N u A≠0 := mk_ne_zero.mpr (p.rows.mono fun _ h => Nat.cast_ne_zero.mpr h.2.1.ne')
  have q : N u Q≠0 := mk_ne_zero.mpr (p.rows.mono fun _ h => Nat.cast_ne_zero.mpr h.1.ne')
  have b : ld D (N u Q)=1 := by rw [ld,r,div_self q]
  have c : ld D (N u A)=-(n:U u) := by
    have e : D (N u A*N u Q^n)=0 := deriv_zero_of_isAlgebraic (SigmaPitch.based D k) (mem_acl.mp m)
    have g : ld D (N u A*N u Q^n)=0 := by rw [ld,e,zero_div]
    rw [ld_mul D (pow_ne_zero _ q) a,ld_pow D q,b,mul_one] at g
    exact eq_neg_of_add_eq_zero_left g
  have ma : N u A∈line E (N u Q) := by
    have w : E.acl≤line E (N u Q) := acl_mono (le_adjoinSet E _)
    have t := (line E (N u Q)).div_mem (w m) (pow_mem (enters E _) n)
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ q)] at t
  let f : Slot → U u
    | none => N u Q
    | some _ => N u A
  refine ⟨s,q,le_rfl,D,k,r,f,?_,?_,?_,?_⟩
  · rintro (_|_)
    · exact enters E _
    exact ma
  · rintro (_|_)
    · exact q
    exact a
  · rintro (_|_)
    · exact b.trans_ne one_ne_zero
    exact c.trans_ne (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr p.pos.ne'))
  have e : ∀ᶠ i in u,(ld D (N u Q)).rep i=1 := by
    rw [b]
    exact eventually_rep_mk u (fun _ => (1:ℚ))
  have t : ∀ᶠ i in u,(ld D (N u A)).rep i=-(n:ℚ) := by
    rw [c]
    have h : liftQ u (fun _ => -(n:ℚ))=-(n:U u) := by
      change liftQ u (-(n:ℕ → ℚ))=_
      rw [map_neg,map_natCast]
    rw [←h]
    exact eventually_rep_mk u (fun _ => -(n:ℚ))
  filter_upwards [p.rows,e,t,eventually_rep_mk u (fun i => (Q i:ℚ)),
    eventually_rep_mk u (fun i => (A i:ℚ))] with i j d b₀ q₀ a₀
  refine ⟨0,by rw [zero_mul],0,hasMean_zero,?_⟩
  intro v
  rcases cover p.pos j.1 j.2.1 j.2.2.1 j.2.2.2 v with h|h
  · refine ⟨none,?_⟩
    change 0+fee ((N u Q).rep i) v≤log (v.abv ((ld D (N u Q)).rep i))
    rwa [zero_add,show (N u Q).rep i=(Q i:ℚ) from q₀,d]
  refine ⟨some .base,?_⟩
  change 0+fee ((N u A).rep i) v≤log (v.abv ((ld D (N u A)).rep i))
  rwa [zero_add,show (N u A).rep i=(A i:ℚ) from a₀,b₀]

lemma Part.small_of (p : Part u A Q n) (l : Tendsto M u atTop) {k : ℕ}
    (b : ∀ᶠ i in u,A i*Q i^n≤ M i^k) : N u Q∈small (rate_top l) := by
  apply SigmaDouble.nat_small (k:=k) l
  filter_upwards [b,p.rows] with i h v
  exact (Nat.le_self_pow p.pos.ne' _).trans ((Nat.le_mul_of_pos_left _ v.2.1).trans h)

lemma Safe.factor (b : Safe l ε (D+1) E) {k : ℕ} (p : Part u A Q n)
    (v : ∀ᶠ i in u,A i*Q i^n≤ M i^k) (m : N u A*N u Q^n∈E.acl) :
    ∃ F : IntermediateField ℚ (U u),E≤ F ∧ N u Q∈F.acl ∧ Safe l ε D F :=
  b.include_of (p.credit (p.small_of l v) m)

lemma Part.prime (p : 0<n) (r : ∀ᶠ i in u,(Q i).Prime ∧ n< Q i ∧
    0< A i ∧ (Q i).Coprime (A i)) : Part u A Q n := by
  refine ⟨p,?_⟩
  filter_upwards [r] with i e
  exact ⟨e.1.pos,e.2.2.1,e.2.2.2,e.1.coprime_iff_not_dvd.mpr
    (fun h => e.2.1.not_ge (Nat.le_of_dvd p h))⟩

theorem Safe.prime (b : Safe l ε (D+1) E) {k : ℕ} (p : 0<n)
    (r : ∀ᶠ i in u,(Q i).Prime ∧ n< Q i ∧ 0< A i ∧ (Q i).Coprime (A i))
    (v : ∀ᶠ i in u,A i*Q i^n≤ M i^k) (m : N u A*N u Q^n∈E.acl) :
    ∃ F : IntermediateField ℚ (U u),E≤ F ∧ N u Q∈F.acl ∧ Safe l ε D F :=
  b.factor (Part.prime p r) v m

#print axioms cover
#print axioms Part.credit
#print axioms Part.small_of
#print axioms Safe.factor
#print axioms Part.prime
#print axioms Safe.prime

end
end SigmaMooring
