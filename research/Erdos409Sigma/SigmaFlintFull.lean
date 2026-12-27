import SigmaFlintData

/-! A polynomial product transition over an algebraic coefficient.
An exceptional local witness suffices for the same full-unit credit as
in the single polynomial case. -/

namespace SigmaFlint
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVojta SigmaUltralog
open scoped Classical
open SigmaRank (ld ld_pow)
open SigmaPlace (prime_nz place invertible)
open SigmaSpin (Vanishes)
open SigmaLookup (rate rate_top)
open IntermediateField Polynomial
variable {u : Ultrafilter ℕ} {M q a c y b : ℕ → ℕ}
variable {w k : ℕ} {P Q : ℚ[X]}
open Real (log)
open SigmaQuota (Slot line Earns enters)
open SigmaIncline (Admits)
open SigmaReef (Full)
open SigmaPitch (Pays due at_infinity at_prime earnings)
open SigmaWake (charts offer)
variable {H E : IntermediateField ℚ (U u)} {D : Derivation ℚ (U u) (U u)}
variable {z s : U u}
variable (g : Transition u M w k P Q q a c y b)
include g

lemma Transition.fixed (t : N u a*N u q^k∈E.acl) (f : ∀ v∈E,D v=0) :
    N u a∈line E (N u q) ∧ D (N u a*N u q^k)=0 := by
  have v := (line E (N u q)).div_mem ((acl_mono (le_adjoinSet E {N u q})) t)
    (pow_mem (enters E _) k)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.qnz)] at v
  exact ⟨v,deriv_zero_of_isAlgebraic (SigmaPitch.based D f) (mem_acl.mp t)⟩

lemma Transition.motion (e : D (N u a*N u q^k)=0) (z : D (N u q)=N u q) :
    D (N u a)=-(k:U u)*N u a := by
  have h := ld_pow D g.qnz k
  rw [ld,ld,z,div_self g.qnz,mul_one] at h
  have w := (div_eq_iff (pow_ne_zero k g.qnz)).mp h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,w] at e
  apply mul_right_cancel₀ (pow_ne_zero k g.qnz)
  linear_combination e

lemma Transition.out (a₀ : N u a∈H) (q₀ : N u q∈H) (c₀ : N u c∈H) :
    N u b*N u y^2∈H := by
  have eval {x : U u} (h : x∈H) (f : ℚ[X]) : aeval x f∈H := by
    let t : H := ⟨x,h⟩
    rw [show x=H.val t from rfl,aeval_algHom_apply]
    exact (aeval t f).property
  rw [←g.eq]
  exact sub_mem (mul_mem (mul_mem c₀ (eval a₀ P)) (eval q₀ Q)) (one_mem _)

lemma Transition.assemble (r : Pays u y z s) :
    ∀ᶠ i in u,Admits (charts (N u q) (N u a) z)
      (charts (1:U u) (-k) s) i (log (y i:ℝ)) := by
  have h : ∀ᶠ i in u,(1:ℚ)=(1:U u).rep i := mk_eq_iff.mp (map_one (liftQ u))
  have t : ∀ᶠ i in u,-(k:ℚ)=(-(k:U u)).rep i := mk_eq_iff.mp (by
    let j := (liftQ u).comp (Pi.constRingHom ℕ ℚ)
    exact (map_neg j (k:ℚ)).trans (congrArg Neg.neg (map_natCast j k)))
  have e (x : ℕ → ℕ) : ∀ᶠ n in u,(x n:ℚ)=(N u x).rep n := mk_eq_iff.mp rfl
  unfold Pays at r
  filter_upwards [r,g.cop,g.unit,h,t,e a,e q] with i m b d j u₀ x₀ q₀
  have cp (v : Slot) : (charts (N u q) (N u a) z v).rep i=
      charts (q i:ℚ) (a i) (z.rep i) v := by
    rcases v with _|(_|_|_) <;> simp only [charts,x₀,q₀]
  have cr (v : Slot) : (charts (1:U u) (-k) s v).rep i=
      charts (1:ℚ) (-k) (s.rep i) v := by
    rcases v with _|(_|_|_) <;> simp only [charts,j,u₀]
  refine ⟨_,earnings _,fun v => ?_⟩
  by_cases c : 0< due (y i) v
  · cases v with
    | inf P => rw [at_infinity] at c; exact (lt_irrefl _ c).elim
    | fin P =>
      rw [at_prime] at c ⊢
      exact ⟨some .base,m P c⟩
  obtain ⟨v',g'⟩ := offer b.1 b.2.1 g.power b.2.2 d v (le_of_not_gt c) (z.rep i) (s.rep i)
  exact ⟨v',by rw [cp,cr];exact g'⟩

lemma Transition.gain (hExc : Exceptional u k q a c y b)
    (a₀ : N u a∈H) (q₀ : N u q∈H) (c₀ : N u c∈H)
    (f : D (N u a*N u q^k)=0) (z : D (N u q)=N u q) (d : D (N u c)=0) :
    ∃ v∈H,v≠0 ∧ ld D v≠0 ∧ Pays u y v (ld D v) := by
  by_cases t : Vanishes u y (D (N u b*N u y^2))
  · obtain ⟨v,r,m,h⟩ := hExc H D a₀ q₀ c₀ (g.motion f z) z d t
    exact ⟨v,r,m.1,SigmaPitch.nonzero h,SigmaPitch.unit_price g.py m h⟩
  have e : N u b*N u y^2≠0 :=
    mul_ne_zero (mk_ne_zero.mpr (g.pos.mono fun _ r => Nat.cast_ne_zero.mpr r.ne'))
      (pow_ne_zero 2 (prime_nz g.py))
  have p : ld D (N u b*N u y^2)∉place u y := by
    intro r
    have v := SigmaSpin.vanish_mul (SigmaEcho.zero_at (b:=b) g.py rfl) r
    rw [ld,mul_div_cancel₀ _ e] at v
    exact t v
  exact ⟨_,g.out a₀ q₀ c₀,e,SigmaPitch.nonzero p,SigmaPitch.regular_price g.py g.pos t p⟩

lemma Transition.earns (l : Tendsto M u atTop) (hExc : Exceptional u k q a c y b)
    (a₀ : N u a∈H) (q₀ : N u q∈H) (c₀ : N u c∈H)
    (f : D (N u a*N u q^k)=0) (z : D (N u q)=N u q) (d₀ : D (N u c)=0) :
    Earns M H D 1 := by
  obtain ⟨t,d,j,n,p⟩ := g.gain hExc a₀ q₀ c₀ f z d₀
  have h : ld D (N u q)=1 := by rw [ld,z,div_self g.qnz]
  have e : ld D (N u a)=-(k:U u) := by rw [ld,g.motion f z,mul_div_cancel_right₀ _ g.anz]
  have k₀ : -(k:U u)≠0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr g.power.ne')
  let y₀ := charts (N u q) (N u a) t
  have eq : (fun i => ld D (y₀ i))=charts (1:U u) (-k) (ld D t) := by
    funext i
    rcases i with _|(_|_|_) <;> simp only [y₀,charts,h,e]
  refine ⟨y₀,?_,?_,?_,?_⟩
  · rintro (_|(_|_|_)) <;> simp only [y₀,charts] <;> assumption
  · rintro (_|(_|_|_)) <;> simp only [y₀,charts] <;> first | exact j | exact g.qnz | exact g.anz
  · rintro (_|(_|_|_)) <;> simp only [y₀,charts,h,e] <;> first | exact n | exact one_ne_zero | exact k₀
  rw [eq]
  filter_upwards [g.assemble p,g.high,l.eventually (eventually_gt_atTop 0)] with i b o m
  refine ⟨_,?_,b⟩
  rw [one_mul]
  exact Real.log_le_log (by exact_mod_cast m) (by exact_mod_cast o)

theorem Transition.full_of (l : Tendsto M u atTop) (hExc : Exceptional u k q a c y b)
    (c₀ : N u c∈E.acl) (e : N u a*N u q^k∈E.acl) (t : N u q∉E.acl) : Full l E := by
  obtain ⟨D,f,z⟩ := SigmaReef.locate t
  obtain ⟨i,j⟩ := g.fixed e f
  have m : N u c∈line E (N u q) := acl_mono (le_adjoinSet E {N u q}) c₀
  have d := deriv_zero_of_isAlgebraic (SigmaPitch.based D f) (mem_acl.mp c₀)
  exact ⟨_,(g.sizes l).1,g.qnz,zero_le_one,D,f,z,g.earns l hExc i (enters E _) m j z d⟩

theorem Transition.forward (l : Tendsto M u atTop) (hExc : Exceptional u k q a c y b)
    (h : ¬Full l E) (c₀ : N u c∈E.acl) (e : N u a*N u q^k∈E.acl) :
    N u a∈E.acl ∧ N u q∈E.acl ∧ N u b*N u y^2∈E.acl := by
  have m : N u q∈E.acl := by
    by_contra t
    exact h (g.full_of l hExc c₀ e t)
  have v := E.acl.div_mem e (pow_mem m k)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.qnz)] at v
  exact ⟨v,m,g.out v m c₀⟩

#print axioms Transition.fixed
#print axioms Transition.motion
#print axioms Transition.out
#print axioms Transition.assemble
#print axioms Transition.gain
#print axioms Transition.earns
#print axioms Transition.full_of
#print axioms Transition.forward

end
end SigmaFlint

