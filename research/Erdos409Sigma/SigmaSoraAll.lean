import SigmaDipperAll
import SigmaTealAll

/-! From prime support on pairs of integers to uniform separation from every rational function. The only arithmetic input is Escape. -/

/- Clearing denominators, using the least positive multiplier as in SigmaAtlas. -/

namespace SigmaSora
noncomputable section
open Filter Polynomial SigmaTeal
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p q r d : ℕ}

def Clears (P : ℚ[X]) (d : ℕ) (G : ℤ[X]) : Prop :=
  G.map (Int.castRingHom ℚ) = C (d:ℚ)*P

lemma denominator (P : ℚ[X]) : ∃ d : ℕ,0< d ∧ ∃ G,Clears P d G := by
  let J := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨b,h,k⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have w : b ≠ (0:ℤ) := nonZeroDivisors.ne_zero h
  have z : J.map (Int.castRingHom ℚ)=C (b:ℚ)*P := by
    change J.map (algebraMap ℤ ℚ)=_
    rw [show J.map _ = b • P from k, zsmul_eq_mul]
    simp
  have p : 0< b*b := mul_self_pos.mpr w
  refine ⟨(b*b).toNat,by omega,C b*J,?_⟩
  unfold Clears
  rw [Polynomial.map_mul, map_C,z,← mul_assoc,← map_mul]
  congr 2
  change (b:ℚ)*b = _
  exact_mod_cast (Int.toNat_of_nonneg p.le).symm

lemma least (P : ℚ[X]) : ∃ d : ℕ,∃ G,0< d ∧ Clears P d G ∧
    ∀ e : ℕ,0< e → ∀ H,Clears P e H → d≤ e := by
  have h := denominator P
  obtain ⟨u,G,v⟩ := Nat.find_spec h
  exact ⟨_,G,u,v,fun e w H a => Nat.find_min' h ⟨w,H,a⟩⟩

lemma choose_num (B : ℚ[X]) : ∃ d : ℕ, ∃ G, 0< d ∧ Clears B d G ∧ Reduced G d := by
  obtain ⟨d,G,h,z,minimal⟩ := least B
  refine ⟨d,G,h,z,?_⟩
  intro p hp hd hc
  obtain ⟨e,rfl⟩ := Int.natCast_dvd_natCast.mp hd
  obtain ⟨H,rfl⟩ := hc
  have he : 0< e := Nat.pos_of_ne_zero fun a => by simp [a] at h
  have hx : Clears B e H := by
    unfold Clears at *
    rw [Polynomial.map_mul,map_C] at z
    change C ((p:ℤ):ℚ)*_=_ at z
    push_cast at z
    rw [map_mul,mul_assoc] at z
    exact mul_left_cancel₀ (by simpa using (show (p:ℚ)≠0 by exact_mod_cast hp.ne_zero)) z
  exact (not_lt_of_ge (minimal e he H hx)) (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt he)

lemma Clears.eval {B : ℚ[X]} (h : Clears B d P) (q : ℕ) :
    ((P.eval (q:ℤ) : ℤ) : ℚ) = d * B.eval (q:ℚ) := by
  have he := eval_map_apply (p:=P) (Int.castRingHom ℚ) (q:ℤ)
  unfold Clears at h
  rw [h,eval_mul,eval_C] at he
  simpa using he.symm

#print axioms denominator
#print axioms least
#print axioms choose_num
#print axioms Clears.eval
end
end SigmaSora

/- Passing from integral factors back to a rational power divisibility. -/

namespace SigmaSora
noncomputable section
open Filter Polynomial SigmaTeal
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p q r d : ℕ}

local notation "ι" => Int.castRingHom ℚ

lemma injected : Function.Injective ι := Int.cast_injective

lemma bezout (h : IsCoprime (P.map ι) (Q.map ι)) :
    ∃ (d : ℕ) (U V : ℤ[X]), 0< d ∧ U*P+V*Q=C (d:ℤ) := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨u,hu,A,hA⟩ := denominator a
  obtain ⟨v,hv,B,hB⟩ := denominator b
  refine ⟨u*v,C (v:ℤ)*A,C (u:ℤ)*B,by positivity,?_⟩
  apply Polynomial.map_injective ι injected
  unfold Clears at hA hB
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,hA,hB,Int.coe_castRingHom,
    Int.cast_natCast,Nat.cast_mul,_root_.map_mul]
  linear_combination C (u:ℚ)*C (v:ℚ)*he

lemma prime_power (h : ∀ J : ℤ[X], J ∣ P → Irreducible (J.map ι) → J.map ι ∣ Q.map ι)
    (hp : P≠0) : Captured P Q := by
  have aux (R : ℤ[X]) : R ∣ P.primPart → Captured R Q := by
    induction R using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro hz
      exact (P.isPrimitive_primPart.ne_zero (zero_dvd_iff.mp hz)).elim
    | h₂ x hx =>
      intro _
      exact ⟨1,(hx.map (Polynomial.mapRingHom ι)).dvd⟩
    | h₃ x p _ hp' ih =>
      intro hd
      have hd1 := (dvd_mul_right p x).trans hd
      have hd2 := (dvd_mul_left x p).trans hd
      have hv := isPrimitive_of_dvd P.isPrimitive_primPart hd1
      obtain ⟨n,hn⟩ := ih hd2
      refine ⟨n+1,?_⟩
      rw [Polynomial.map_mul,pow_succ']
      exact mul_dvd_mul
        (h p (hd1.trans P.primPart_dvd)
          ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hv).mp hp'.irreducible)) hn
  obtain ⟨n,hn⟩ := aux _ dvd_rfl
  have he := congrArg (Polynomial.map ι) P.eq_C_content_mul_primPart
  rw [Polynomial.map_mul,map_C] at he
  have hu : IsUnit (C (ι P.content)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      rw [map_ne_zero_iff ι injected, Ne, content_eq_zero_iff]
      exact hp))
  refine ⟨n,?_⟩
  rw [he]
  exact (mul_dvd_mul hu.dvd hn).trans (by rw [one_mul])

#print axioms injected
#print axioms bezout
#print axioms prime_power
end
end SigmaSora

/- Rational roots cannot account for an exceptional factor. -/

namespace SigmaSora
noncomputable section
open Filter Polynomial SigmaTeal
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p q r d : ℕ}
local notation "ι" => Int.castRingHom ℚ

def Covers (P Q : ℤ[X]) : Prop :=
  ∀ x : ℚ, (P.map ι).eval x = 0 → (Q.map ι).eval x = 0

lemma degree_ge (h : Covers P Q) (hd : R ∣ P)
    (hr : Irreducible (R.map ι)) (hc : IsCoprime (R.map ι) (Q.map ι)) :
    2≤ R.natDegree := by
  rw [← natDegree_map_eq_of_injective injected R]
  have hp : (R.map ι).degree ≠ 0 := mt Polynomial.isUnit_iff_degree_eq_zero.mpr hr.not_isUnit
  rw [degree_eq_natDegree hr.ne_zero] at hp
  by_contra! e
  have hn : (R.map ι).natDegree≠0 := fun he => hp (by rw [he];rfl)
  have hdeg : (R.map ι).degree=1 := by
    rw [degree_eq_natDegree hr.ne_zero, show (R.map ι).natDegree=1 by omega]
    rfl
  obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one hdeg
  have hq := h x (hx.dvd (Polynomial.map_dvd ι hd))
  obtain ⟨a,b,he⟩ := hc
  have hx' := congrArg (eval x) he
  rw [IsRoot.def] at hx
  simp [hx,hq] at hx'

lemma paired_roots (P : ℤ[X]) (hk : 0< k) {x : ℚ}
    (h : ((plane P k).map ι).eval x=0) :
    x= -1 ∧ (P.map ι).eval x = -(ι k) := by
  have hk' : ι k≠0 := fun e => hk.ne' (injected (by rw [e,map_zero]))
  rw [map_plane,eval_plane] at h
  have he := (SigmaDipper.rational_zero x ((P.map ι).eval x / ι k)).mp
    (by field_simp; linear_combination h)
  exact ⟨he.1,by simpa using (div_eq_iff hk').mp he.2⟩

lemma cover_eighth (P : ℤ[X]) (hk : 0< k) : Covers (plane P k) (X^8-1) := by
  intro x hx
  obtain ⟨rfl,_⟩ := paired_roots P hk hx
  norm_num

lemma cover_control (P : ℤ[X]) (hk : 0< k) : Covers (plane P k) (control P k) := by
  intro x hx
  obtain ⟨rfl,he⟩ := paired_roots P hk hx
  unfold SigmaTeal.control
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
    eval_sub,eval_mul,eval_pow,eval_X,eval_C,he,_root_.map_pow]
  ring

#print axioms degree_ge
#print axioms paired_roots
#print axioms cover_eighth
#print axioms cover_control
end
end SigmaSora

/- From numerical prime support at large arguments to polynomial divisibility. -/

namespace SigmaSora
noncomputable section
open Filter Polynomial SigmaTeal
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p q r d : ℕ}
local notation "ι" => Int.castRingHom ℚ

/-- The Thue--Mahler input restricted to one integral variable. -/
def Escape : Prop := ∀ R : ℤ[X], Irreducible (R.map ι) → 2≤ R.natDegree →
  ∀ m : ℕ, 0< m → ∃ N : ℕ, ∀ q ≥ N, R.eval (q:ℤ)≠0 →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ R.eval (q:ℤ) → p ∣ m) → False

def Detected (P Q : ℤ[X]) (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ q ≥ N, P.eval (q:ℤ) ≠ 0 ∧
    ∀ p : ℕ, p.Prime → (p:ℤ) ∣ P.eval (q:ℤ) → p ∣ d ∨ (p:ℤ) ∣ Q.eval (q:ℤ)

theorem capture (he : Escape) (hc : Covers P Q) (hd : 0< d) (h : Detected P Q d) :
    Captured P Q := by
  have hp : P≠0 := by
    intro eh
    obtain ⟨q,_,hq,_⟩ := h 0
    simp [eh] at hq
  apply prime_power _ hp
  intro R hr hi
  rcases hi.isCoprime_or_dvd (Q.map ι) with hu | hu
  · exfalso
    obtain ⟨m,U,V,hm,hb⟩ := bezout hu
    obtain ⟨N,hN⟩ := he R hi (degree_ge hc hr hi hu) (d*m) (by positivity)
    obtain ⟨q,hq,hn,hv⟩ := h N
    have hx : R.eval (q:ℤ) ∣ P.eval (q:ℤ) := _root_.map_dvd (evalRingHom (q:ℤ)) hr
    apply hN q hq (ne_zero_of_dvd_ne_zero hn hx)
    intro p pr e
    rcases hv p pr (e.trans hx) with ht|ht
    · exact dvd_mul_of_dvd_left ht _
    apply dvd_mul_of_dvd_right
    have hy := congrArg (eval (q:ℤ)) hb
    rw [eval_add,eval_mul,eval_mul,eval_C] at hy
    exact Int.natCast_dvd_natCast.mp (hy ▸ dvd_add (dvd_mul_of_dvd_right e _)
      (dvd_mul_of_dvd_right ht _))
  · exact hu

#print axioms capture
end
end SigmaSora

/- Numerical prime support on coprime integer pairs. The flip identity is from SigmaSpoke. -/

namespace SigmaSora
noncomputable section
open Filter Polynomial SigmaTeal
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p q r d : ℕ}
local notation "ι" => Int.castRingHom ℚ

def gap (q r : ℕ) := (q+1)*r^2+(q^2+q+1)*(r+1)

structure Pair (q r : ℕ) : Prop where
  first : 1< q
  last : 1< r
  rel : q.Coprime r
  ok : ∀ p : ℕ, p.Prime → p ∣ gap q r → q^2*r^2 ≡ 1 [MOD p]

lemma flip {F : Type*} [Field F] {x y : F} (a : x^2*y^2=1)
    (b : (x^2+x+1)*(y^2+y+1)=1) : y=x^3 := by
  have h : (x+1)*(y-x^3)=0 := by
    linear_combination x^2*(y-1)*b - (x^2+x+1)*y*a
  rcases mul_eq_zero.mp h with f|f
  · have s : x = -1 := eq_neg_of_add_eq_zero_left f
    rw [s] at a b ⊢
    linear_combination b - a
  · exact sub_eq_zero.mp f

lemma Pair.eighth (h : Pair q r) (pr : p.Prime) (hd : p ∣ gap q r) :
    (p:ℤ) ∣ (q:ℤ)^8-1 := by
  let _ : Fact (Nat.Prime p) := ⟨pr⟩
  have ht : (q:ZMod p)^2*r^2=1 := by exact_mod_cast
    ((ZMod.natCast_eq_natCast_iff ..).mpr (h.ok p pr hd))
  have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  unfold gap at hv
  push_cast at hv
  have hu := flip ht (by linear_combination ht + hv)
  rw [hu] at ht
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  linear_combination ht

lemma point_eval (h : P.eval (q:ℤ)=(d:ℤ)*r) :
    (plane P d).eval (q:ℤ)=(d:ℤ)^2*gap q r ∧
    (SigmaTeal.control P d).eval (q:ℤ)=(d:ℤ)^2*((q:ℤ)^2*r^2-1) := by
  constructor
  · rw [eval_plane,h]
    unfold gap
    push_cast
    ring
  · unfold SigmaTeal.control
    rw [eval_sub,eval_mul,eval_pow,eval_X,eval_pow,h,eval_C]
    ring

lemma support (hp : Pair q r) (he : P.eval (q:ℤ)=(d:ℤ)*r)
    (pr : p.Prime) (hv : (p:ℤ) ∣ (plane P d).eval (q:ℤ)) :
    p ∣ d ∨ (p:ℤ) ∣ (X^8-1:ℤ[X]).eval (q:ℤ) ∧
              (p:ℤ) ∣ (SigmaTeal.control P d).eval (q:ℤ) := by
  obtain ⟨h1,h2⟩ := point_eval he
  rw [h1] at hv
  have hl : p ∣ d^2 * gap q r := by exact_mod_cast hv
  rcases pr.dvd_mul.mp hl with hy|hy
  · exact Or.inl (pr.dvd_of_dvd_pow hy)
  right
  rw [h2,eval_sub,eval_pow,eval_X,eval_one]
  refine ⟨hp.eighth pr hy,dvd_mul_of_dvd_right ?_ _⟩
  have hn := Nat.modEq_iff_dvd.mp (hp.ok p pr hy).symm
  push_cast at hn
  exact hn

#print axioms flip
#print axioms Pair.eighth
#print axioms point_eval
#print axioms support
end
end SigmaSora

/- Graph obstruction from bounded support of one-variable irreducibles. -/

namespace SigmaSora
noncomputable section
open Filter Polynomial SigmaTeal
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p q r d : ℕ}
local notation "ι" => Int.castRingHom ℚ

lemma large_pair (h : ∀ N : ℕ, ∃ q ≥ N, ∃ r : ℕ,
      Pair q r ∧ P.eval (q:ℤ)=(d:ℤ)*r) (hd : 0< d) :
    Detected (plane P d) (X^8-1) d ∧ Detected (plane P d) (SigmaTeal.control P d) d := by
  have together (N : ℕ) : ∃ q ≥ N, (plane P d).eval (q:ℤ)≠0 ∧
      ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (plane P d).eval (q:ℤ) →
      p ∣ d ∨ (p:ℤ) ∣ (X^8-1:ℤ[X]).eval (q:ℤ) ∧
        (p:ℤ) ∣ (SigmaTeal.control P d).eval (q:ℤ) := by
    obtain ⟨q,hq,r,hr,he⟩ := h N
    refine ⟨q,hq,?_,fun _ => support hr he⟩
    rw [(point_eval he).1]
    have hv : 0< gap q r := by unfold gap; positivity
    positivity
  constructor
  · intro N
    obtain ⟨q,hq,hn,hh⟩ := together N
    exact ⟨q,hq,hn,fun p hp ht => (hh p hp ht).imp_right And.left⟩
  · intro N
    obtain ⟨q,hq,hn,hh⟩ := together N
    exact ⟨q,hq,hn,fun p hp ht => (hh p hp ht).imp_right And.right⟩

theorem coprime_graph (he : Escape) (B : ℚ[X]) :
    ∃ N : ℕ, ∀ q ≥ N, ∀ r : ℕ, Pair q r → B.eval (q:ℚ) ≠ (r:ℚ) := by
  obtain ⟨d,P,hd,hP,hR⟩ := choose_num B
  by_contra! h
  have hu (N : ℕ) : ∃ q ≥ N, ∃ r : ℕ, Pair q r ∧ P.eval (q:ℤ)=(d:ℤ)*r := by
    obtain ⟨q,hq,r,hr,ht⟩ := h N
    refine ⟨q,hq,r,hr,?_⟩
    have hm := hP.eval q
    rw [ht] at hm
    exact_mod_cast hm
  obtain ⟨ha,hb⟩ := large_pair hu hd
  have hk : (0:ℤ)< d := by exact_mod_cast hd
  have hf := capture he (cover_eighth P hk) hd ha
  have hg := capture he (cover_control P hk) hd hb
  obtain ⟨q,hq,r,hr,ht⟩ := hu ((P.eval 0).natAbs+1)
  have hv := SigmaTeal.graph hk hR hf hg hr.first hr.last hr.rel ht
  omega

#print axioms large_pair
#print axioms coprime_graph
end
end SigmaSora

/- Uniform positive distance from any fixed rational function. -/

namespace SigmaSora
noncomputable section
open Filter Polynomial SigmaTeal
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p q r d : ℕ}
local notation "ι" => Int.castRingHom ℚ

theorem separated_poly (he : Escape) (B : ℚ[X]) :
    ∃ ε : ℚ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ r : ℕ, Pair q r → ε ≤ |B.eval (q:ℚ)-r| := by
  obtain ⟨d,hd,P,hP⟩ := denominator B
  obtain ⟨N,hN⟩ := coprime_graph he B
  refine ⟨1/d,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with q hq
  intro r hr
  have hm := hP.eval q
  have hu : P.eval (q:ℤ)-(d:ℤ)*r≠0 := by
    intro e
    have ht : (d:ℚ)*B.eval (q:ℚ)=(d:ℚ)*r :=
      hm.symm.trans (by exact_mod_cast sub_eq_zero.mp e)
    exact hN _ hq _ hr (mul_left_cancel₀ (by positivity) ht)
  have hv : 1 ≤ |(d:ℚ)*(B.eval (q:ℚ)-r)| := by
    rw [mul_sub,←hm]
    exact_mod_cast Int.one_le_abs hu
  rwa [div_le_iff₀ (by positivity),mul_comm,←abs_of_pos (show 0<(d:ℚ) by positivity),
    ←abs_mul]

theorem separated (he : Escape) (A B : ℚ[X]) (ha : A≠0) :
    ∃ ε : ℚ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ r : ℕ, Pair q r →
      ε ≤ |B.eval (q:ℚ)/A.eval (q:ℚ)-r| := by
  obtain ⟨e,hp,hl⟩ := separated_poly he (B/A)
  have hv := (B%A).div_tendsto_atTop_zero_of_degree_lt A (degree_mod_lt B ha)
  have ht : ∀ᶠ t : ℚ in atTop, |(B%A).eval t/A.eval t| < e/2 := by
    simpa using hv.abs.eventually_lt_const (show |(0:ℚ)|< e/2 by rw [abs_zero]; positivity)
  refine ⟨e/2,by positivity,?_⟩
  filter_upwards [hl,tendsto_natCast_atTop_atTop.eventually ht,
    tendsto_natCast_atTop_atTop.eventually (A.eventually_atTop_not_isRoot ha)] with q hq hs hh
  intro r hr
  have hx : A.eval (q:ℚ)≠0 := hh
  have hy := congrArg (eval (q:ℚ)) (EuclideanDomain.div_add_mod B A)
  rw [eval_add,eval_mul] at hy
  have hz : (B/A).eval (q:ℚ)-r =
      B.eval (q:ℚ)/A.eval (q:ℚ)-r - (B%A).eval (q:ℚ)/A.eval (q:ℚ) := by
    rw [←hy,add_div,mul_div_cancel_left₀ _ hx]
    ring
  have hu := hq r hr
  rw [hz] at hu
  linarith [hu.trans (abs_sub _ _)]

#print axioms separated_poly
#print axioms separated
end
end SigmaSora
