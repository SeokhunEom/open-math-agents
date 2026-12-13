import Mathlib
import OAI.NumberTheory.ABC.Main

-- OpenAI, The abc conjecture, classical version, December 2026.
-- Source https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean

namespace SigmaABC
open Finset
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
end
end SigmaABC

namespace SigmaFlux
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262853
theorem sigma_sq_bound (u : ℕ) : σ 1 u ≤ u^2 := by
  have sub : u.divisors ⊆ Icc 1 u :=
    fun _ hp => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp, Nat.divisor_le hp⟩
  have cnt := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at cnt
  rw [sigma_one_apply, pow_two]
  have h := sum_le_card_nsmul u.divisors id u fun _ hp => Nat.divisor_le hp
  simpa only [id, smul_eq_mul] using le_trans h (show u.divisors.card • u ≤ u*u by
    simpa only [smul_eq_mul] using Nat.mul_le_mul_right u cnt)
end SigmaFlux
namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

-- Adapted from the square step in PR #262203. Odd inputs suffice here.
lemma square_parity {n : ℕ} (odd : Odd n) (hs : IsSquare n) : Odd (σ 1 n) := by
  have nz := odd.pos.ne'
  have t : (σ 1 n : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul nz, Nat.cast_prod]
    apply prod_eq_one
    intro p hp
    have po : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have pc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, Nat.odd_iff.mp po]; rfl
    obtain ⟨u,h⟩ := hs
    rw [←pow_two] at h
    simp [pc,h,Nat.factorization_pow,show (2 : ZMod 2) = 0 by decide]
  exact Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff (σ 1 n) 1 2).mp t)

end
end SigmaFlux

namespace SigmaTriple
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def label (r : ℕ) : Prop := r = 5 ∨ r = 11 ∨ r = 17

def rank (r s : ℕ) : ℕ :=
  if r = 5 ∨ s = 5 then (if r = 17 ∨ s = 17 then 0 else 1) else 2

def Holds (x r : ℕ) : Prop :=
  label r ∧ ∃ p : ℕ, p.Prime ∧ 977 < p ∧ x = r^2 * p

def Move (r x y : ℕ) : Prop := r^2 * (y+1) = (r^2+r+1)*(x+r^2)

lemma is_prime {r : ℕ} (h : label r) : r.Prime ∧ r ≤ 17 := by
  rcases h with rfl|rfl|rfl <;> decide

lemma facts {x r : ℕ} (h : Holds x r) {q : ℕ} (pr : q.Prime) (bd : q ≤ 977) :
    q ∣ x ↔ q = r := by
  obtain ⟨a,p,hp,pg,rfl⟩ := h
  constructor
  · intro d
    rcases pr.dvd_mul.mp d with v|v
    · exact (Nat.prime_dvd_prime_iff_eq pr (is_prime a).1).mp (pr.dvd_of_dvd_pow v)
    · have := (Nat.prime_dvd_prime_iff_eq pr hp).mp v
      omega
  · rintro rfl
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _

lemma data {x y r : ℕ} (h : Holds x r) (t : y+1 = σ 1 x) :
    ∃ p : ℕ, p.Prime ∧ 977 < p ∧ x = r^2*p ∧ y+1 = (r^2+r+1)*(p+1) := by
  obtain ⟨a,p,pr,b,rfl⟩ := h
  obtain ⟨rp,rb⟩ := is_prime a
  have cp := ((Nat.coprime_primes rp pr).mpr (by omega)).pow_left 2
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,sigma_one_apply_prime_pow rp] at t
  have pp : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  refine ⟨p,pr,b,rfl,?_⟩
  rw [t,pp]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,pow_one]
  ring

lemma move {x y r : ℕ} (h : Holds x r) (t : y+1 = σ 1 x) : Move r x y := by
  obtain ⟨p,_,_,v,w⟩ := data h t
  unfold Move
  rw [v,w]
  ring

lemma distinct {x y r s : ℕ} (h : Holds x r) (g : Holds y s) (t : y+1 = σ 1 x) : r ≠ s := by
  obtain ⟨rp,rb⟩ := is_prime h.1
  rintro rfl
  obtain ⟨p,pr,bd,_,w⟩ := data h t
  have d := (facts g rp (by omega)).mpr rfl
  have eq : (r:ZMod r) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  have u := congrArg (fun n : ℕ => (n : ZMod r)) w
  push_cast at u
  rw [eq,(ZMod.natCast_eq_zero_iff ..).mpr d] at u
  have hit : (p:ZMod r) = 0 := by linear_combination -u
  have := (Nat.prime_dvd_prime_iff_eq rp pr).mp ((ZMod.natCast_eq_zero_iff ..).mp hit)
  omega

lemma Move.modulo {r x y : ℕ} (m : Move r x y) (q : ℕ) :
    (r:ZMod q)^2 * ((y:ZMod q)+1) = ((r:ZMod q)^2+r+1)*((x:ZMod q)+r^2) := by
  unfold Move at m
  have a := congrArg (fun n : ℕ => (n:ZMod q)) m
  push_cast at a
  exact a

lemma avoid7 {x y z u r s : ℕ} (h : Holds u r) (t : y+1 = σ 1 x) (hx : Holds x 11)
    (m : Move s y z) (n : Move (if s = 5 then 17 else 5) z u) (hs : s=5 ∨ s=17) : False := by
  obtain ⟨p,_,_,_,w⟩ := data hx t
  have no : ¬7 ∣ u := by
    rw [facts h (by decide : Nat.Prime 7) (by decide)]
    rcases h.1 with h|h|h <;> omega
  apply no
  apply (ZMod.natCast_eq_zero_iff ..).mp
  have h₁ : (y:ZMod 7)+1 = (11^2+11+1)*((p:ZMod 7)+1) := by
    have a := congrArg (fun n : ℕ => (n:ZMod 7)) w
    push_cast at a
    exact a
  have ye : (y:ZMod 7) = -1 := (by
    decide : ∀ a b : ZMod 7, a+1=(11^2+11+1)*(b+1) → a = -1) _ _ h₁
  have a := m.modulo 7
  have b := n.modulo 7
  rw [ye] at a
  rcases hs with rfl|rfl
  · have l : ∀ z u : ZMod 7, 5^2*(z+1)=(5^2+5+1)*(-1+5^2) →
        17^2*(u+1)=(17^2+17+1)*(z+17^2) → u=0 := by decide
    exact l _ _ a b
  · have l : ∀ z u : ZMod 7, 17^2*(z+1)=(17^2+17+1)*(-1+17^2) →
        5^2*(u+1)=(5^2+5+1)*(z+5^2) → u=0 := by decide
    exact l _ _ a b

lemma avoid5 {x y z : ℕ} (hx : Holds x 17) (hz : Holds z 5)
    (m : Move 17 x y) (n : Move 11 y z) : False := by
  have no : ¬ 5 ∣ x := by rw [facts hx (by decide : Nat.Prime 5) (by decide)]; decide
  have yes := (facts hz (by decide : Nat.Prime 5) (by decide)).mpr rfl
  have a := m.modulo 5
  have b := n.modulo 5
  rw [(ZMod.natCast_eq_zero_iff ..).mpr yes] at b
  have l : ∀ x y : ZMod 5, 17^2*(y+1)=(17^2+17+1)*(x+17^2) →
      11^2*(0+1)=(11^2+11+1)*(y+11^2) → x=0 := by decide
  exact no ((ZMod.natCast_eq_zero_iff ..).mp (l _ _ a b))

end SigmaTriple

namespace SigmaTriple

lemma order {x y z u a b c r : ℕ}
    (hx : Holds x a) (hy : Holds y b) (hz : Holds z c) (hu : Holds u r)
    (f : y+1 = ArithmeticFunction.sigma 1 x) (g : z+1 = ArithmeticFunction.sigma 1 y)
    (h : u+1 = ArithmeticFunction.sigma 1 z) : rank a b ≤ rank b c := by
  have ab := distinct hx hy f
  have bc := distinct hy hz g
  have stop : a = 11 → ((b=5 ∧ c=17) ∨ (b=17 ∧ c=5)) → False := by
    rintro rfl (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact avoid7 hu f hx (move hy g) (move hz h) (Or.inl rfl)
    · exact avoid7 hu f hx (move hy g) (move hz h) (Or.inr rfl)
  have other : a = 17 → b=11 → c=5 → False := by
    rintro rfl rfl rfl
    exact avoid5 hx hz (move hx f) (move hy g)
  have a₁ := hx.1
  have b₁ := hy.1
  have c₁ := hz.1
  unfold label at a₁ b₁ c₁
  have ex : ¬ (a = 11 ∧ ((b=5 ∧ c=17) ∨ (b=17 ∧ c=5))) := fun v => stop v.1 v.2
  have ey : ¬ (a=17 ∧ b=11 ∧ c=5) := fun v => other v.1 v.2.1 v.2.2
  unfold rank
  split_ifs <;> omega

lemma equal_rank {a b c : ℕ}
    (aa : label a) (bb : label b) (cc : label c) (ab : a ≠ b) (bc : b ≠ c)
    (same : rank a b = rank b c) : a = c := by
  unfold label at aa bb cc
  unfold rank at same
  split_ifs at same <;> omega

lemma flat (u : ℕ → ℕ) (L : ℕ) (bound : u (3*L) ≤ 2)
    (mon : ∀ i < 3*L, u i ≤ u (i+1)) :
    ∃ i, i+L ≤ 3*L ∧ ∀ j ∈ Finset.Icc i (i+L), u j = u i := by
  have grow (i j : ℕ) (ij : i ≤ j) (hi : j ≤ 3*L) : u i ≤ u j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (mon j hi)
  have pair : ∃ i, i+L ≤ 3*L ∧ u i = u (i+L) := by
    have p := grow 0 L (by omega) (by omega)
    have q := grow L (L+L) (by omega) (by omega)
    have r := grow (L+L) (3*L) (by omega) (by omega)
    by_cases a : u 0 = u L
    · exact ⟨0,by omega,by simpa using a⟩
    by_cases b : u L = u (L+L)
    · exact ⟨L,by omega,b⟩
    exact ⟨L+L,by omega,by rw [show L+L+L=3*L by omega]; omega⟩
  obtain ⟨i,il,h⟩ := pair
  refine ⟨i,il,?_⟩
  intro j hj
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
  exact le_antisymm ((grow j _ r il).trans h.ge) (grow i _ l (r.trans il))

end SigmaTriple

namespace SigmaTriple

def Test (r s k t : ℕ) : Prop :=
  let a := (r:ZMod k)
  let b := (s:ZMod k)
  a^2 * b^2 ≠ 0 ∧ (t:ZMod k) ≠ 0 ∧
    (a^2+a+1)*(b^2+b+1) = a^2*b^2 ∧
    a^2*(b^2+b+1)*(a^2+a) + a^2*b^2*(b^2+b) = a^2*b^2*t

set_option maxRecDepth 4096 in
lemma modulus {r s : ℕ} (ra : label r) (sa : label s) (ne : r ≠ s) :
    ∃ k t : ℕ, Nat.Prime k ∧ 17 < k ∧ k ≤ 977 ∧ Test r s k t := by
  rcases ra with rfl | rfl | rfl <;> rcases sa with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact ⟨61,46,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨191,170,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨61,18,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact (ne rfl).elim
  · exact ⟨977,764,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨191,58,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨977,105,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact (ne rfl).elim

lemma drift {x y z r s k t : ℕ} [Fact (Nat.Prime k)] (cert : Test r s k t)
    (h : Move r x y) (g : Move s y z) : (z:ZMod k) = x + (t:ZMod k) := by
  obtain ⟨nz,_,same,add⟩ := cert
  have h₁ := h.modulo k
  have h₂ := g.modulo k
  apply mul_left_cancel₀ nz
  linear_combination ((s:ZMod k)^2+(s:ZMod k)+1) * h₁ + (r:ZMod k)^2 * h₂ +
    (x:ZMod k) * same + add

theorem alternating {x : ℕ → ℕ} {r s : ℕ} (ra : label r) (sa : label s) (ne : r ≠ s)
    (holds : ∀ i ≤ 977, Holds (x i) r)
    (edges : ∀ i < 977, ∃ y, Move r (x i) y ∧ Move s y (x (i+1))) : False := by
  obtain ⟨k,t,pr,lo,hi,cert⟩ := modulus ra sa ne
  let _ : Fact (Nat.Prime k) := ⟨pr⟩
  have formula (i : ℕ) (ib : i ≤ 977) : (x i:ZMod k) = x 0 + (i:ZMod k)*t := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨y,a,b⟩ := edges i ib
      rw [drift cert a b, ih (by omega)]
      push_cast
      ring
  let v : ZMod k := -(x 0:ZMod k) / t
  have lg := (ZMod.val_lt v).le.trans hi
  have z : (x v.val:ZMod k) = 0 := by
    rw [formula _ lg,ZMod.natCast_zmod_val]
    dsimp [v]
    rw [div_mul_cancel₀ _ cert.2.1, add_neg_cancel]
  have eq := (facts (holds _ lg) pr hi).mp ((ZMod.natCast_eq_zero_iff ..).mp z)
  have := (is_prime ra).2
  omega

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem no_block {x q : ℕ → ℕ}
    (h : ∀ i ≤ 5864, Holds (x i) (q i)) (step : ∀ i < 5864, x (i+1)+1 = σ 1 (x i)) :
    False := by
  let u (i : ℕ) := rank (q i) (q (i+1))
  have ub (i : ℕ) : u i ≤ 2 := by unfold u rank; split_ifs <;> decide
  have mon (i : ℕ) (hi : i < 3*1954) : u i ≤ u (i+1) :=
    order (h _ (by omega : i ≤ 5864)) (h _ (by omega : i+1 ≤ 5864))
      (h _ (by omega : i+1+1 ≤ 5864)) (h _ (by omega : i+1+1+1 ≤ 5864))
      (step _ (by omega)) (step _ (by omega)) (step _ (by omega))
  obtain ⟨a,al,same⟩ := flat u 1954 (ub _) mon
  have sep (i : ℕ) (hi : i < 5864) : q i ≠ q (i+1) :=
    distinct (h i hi.le) (h _ hi) (step i hi)
  have repeat2 (j : ℕ) (aj : a ≤ j) (ja : j < a+1954) : q j = q (j+2) := by
    apply equal_rank (h j (by omega)).1 (h (j+1) (by omega)).1 (h (j+2) (by omega)).1
      (sep j (by omega)) (sep (j+1) (by omega))
    exact (same j (Finset.mem_Icc.mpr ⟨aj,ja.le⟩)).trans
      (same (j+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).symm
  have even (i : ℕ) (hi : i ≤ 977) : q (a+2*i) = q a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show a+2*(i+1) = a+2*i+2 by omega,← repeat2 _ (by omega) (by omega)]
      exact ih (by omega)
  have odd (i : ℕ) (hi : i < 977) : q (a+2*i+1) = q (a+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show a+2*(i+1)+1 = a+2*i+1+2 by omega,← repeat2 _ (by omega) (by omega)]
      exact ih (by omega)
  apply alternating (x:=fun i => x (a+2*i)) (h a (by omega)).1 (h (a+1) (by omega)).1
    (sep a (by omega))
  · intro i hi
    simpa only [even i hi] using h (a+2*i) (by omega)
  · intro i hi
    refine ⟨x (a+2*i+1),?_,?_⟩
    · simpa only [even i hi.le] using move (h (a+2*i) (by omega)) (step _ (by omega))
    · rw [show a+2*(i+1) = a+2*i+1+1 by omega]
      simpa only [odd i hi] using move (h (a+2*i+1) (by omega)) (step _ (by omega))

lemma odd_root_table {u : ℕ} (lo : 1 < u) (hi : u ≤ 22)
    (odd : u % 2 = 1) (h : ¬ 3 ∣ σ 1 (u^2)) :
    σ 1 (u^2) % 3 = 1 ∧ (¬ 3 ∣ u → label u) := by
  have e : u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 ∨ u=15 ∨ u=17 ∨ u=19 ∨ u=21 := by omega
  have n : σ 1 (9^2) = 121 := by
    rw [show 9^2 = (3:ℕ)^4 by decide,sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  have f : σ 1 (15^2) = 403 := by
    rw [show 15^2 = (3:ℕ)^2 * 5^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have g : σ 1 (21^2) = 741 := by
    rw [show 21^2 = (3:ℕ)^2 * 7^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    decide
  unfold label
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rw [n] at h ⊢ | rw [f] at h ⊢ | rw [g] at h ⊢ |
      rw [sigma_one_apply_prime_pow (by decide)] at h ⊢
  all_goals first | decide | exact (h (by decide)).elim

lemma root_odd {u p x : ℕ} (odd : x%2=1) (v : x=u^2*p) : u%2=1 := by
  by_contra! h
  have two : 2 ∣ u := by omega
  have div : 2 ∣ x := v ▸ dvd_mul_of_dvd_left (two.trans (dvd_pow_self _ (by decide : 2≠0))) _
  omega
end SigmaTriple

namespace SigmaFinite
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction
open SigmaTriple (label Holds root_odd odd_root_table no_block)

def Row (x : ℕ) := ∃ u p : ℕ, 1 < u ∧ u ≤ 22 ∧ u % 2 = 1 ∧ p.Prime ∧
  977 < p ∧ p%3=1 ∧ (u^2).Coprime p ∧ x=u^2*p

lemma row {x c p : ℕ} (cl : 1<c) (cb : c≤528) (sq : IsSquare c)
    (odd : Odd x) (pr : p.Prime) (lg : 977 < p) (r : p%3=1)
    (cp : c.Coprime p) (eq : x=c*p) : Row x := by
  obtain ⟨u,hu⟩ := sq
  rw [← pow_two] at hu
  subst c
  refine ⟨u,p,?_,?_,root_odd (Nat.odd_iff.mp odd) eq,pr,lg,r,cp,eq⟩
  · by_contra! bad
    nlinarith
  by_contra! bad
  nlinarith

lemma next {x y : ℕ} (h : Row x) (g : Row y) (st : y+1=σ 1 x) :
    y%3=1 ∧ (x%3=1 → ∃ u, Holds x u) := by
  obtain ⟨u,p,lo,hi,o,pr,lg,r,cp,eq⟩ := h
  have good : y%3 ≠ 2 := by
    obtain ⟨v,q,_,_,_,_,_,r',_,eq'⟩ := g
    rw [eq',sq,Nat.mul_mod,Nat.mul_mod v v,r']
    have := Nat.mod_lt v (by decide : 0<3)
    interval_cases (v%3) <;> decide
  have f : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime cp,f] at st
  have h3 : ¬3 ∣ σ 1 (u^2) := by
    intro dv
    have g : 3 ∣ y+1 := st ▸ dvd_mul_of_dvd_left dv _
    omega
  obtain ⟨a,b⟩ := odd_root_table lo hi o h3
  have v : (y+1)%3 = 2 := by rw [st,Nat.mul_mod,a,show (p+1)%3=2 by omega]
  refine ⟨by omega,?_⟩
  intro val
  have no : ¬3 ∣ u := by
    intro dv
    have g : 3 ∣ x := eq ▸ dvd_mul_of_dvd_left (dv.trans (dvd_pow_self _ (by decide : 2≠0))) _
    omega
  exact ⟨u,b no,p,pr,lg,eq⟩

theorem stop {x : ℕ → ℕ} (r : ∀ i≤5866, Row (x i))
    (st : ∀ i<5866, x (i+1)+1=σ 1 (x i)) : False := by
  have lab (i : ℕ) (hi : i ≤ 5864) : ∃ u, Holds (x (i+1)) u := by
    apply (next (r _ (by omega : i+1≤5866)) (r _ (by omega)) (st _ (by omega))).2
    exact (next (r i (by omega)) (r _ (by omega)) (st i (by omega))).1
  choose! u h using lab
  exact no_block (x:=fun i => x (i+1)) (q:=u) h (fun i hi => st (i+1) (by omega))

end
end SigmaFinite

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def Packet (X R : ℕ) : Prop :=
  ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ X ≤ g*(a+b) ∧
    g * rad (a*b*(a+b)) ≤ R

lemma Packet.mono {X R X' R' : ℕ} (h : Packet X R) (x : X' ≤ X) (r : R ≤ R') :
    Packet X' R' := by
  obtain ⟨a,b,g,ap,bp,cp,gp,big,low⟩ := h
  exact ⟨a,b,g,ap,bp,cp,gp,x.trans big,low.trans r⟩

lemma support {a g C p e h : ℕ} (eq : g*a = C*p^e) (pr : h.Prime)
    (d : h ∣ a) : h ∣ C*p := by
  have k : h ∣ C*p^e := eq ▸ dvd_mul_of_dvd_right d _
  exact pr.dvd_mul.mpr ((pr.dvd_mul.mp k).imp_right pr.dvd_of_dvd_pow)

theorem packet {A B p q e f X Y : ℕ} (first : X=A*p^e) (last : Y=B*q^f)
    (pp : 0<p) (qp : 0<q) (yp : 0<Y) (lt : Y<X) :
    Packet X (A*p*(B*q)*(X-Y)) := by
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
  have aa := Nat.pos_of_mul_pos_right (first ▸ yp.trans lt : 0<A*p^e)
  have bb := Nat.pos_of_mul_pos_right (last ▸ yp : 0<B*q^f)
  have pos : 0 < A*p*(B*q)*b := by positivity
  have dv : rad (a*b*(a+b)) ∣ A*p*(B*q)*b := by
    apply (Nat.prod_primeFactors_dvd_iff pos.ne').mpr
    intro r hr
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,pos.ne'⟩
    rw [ab] at d
    rcases pr.dvd_mul.mp d with k|k
    · rcases pr.dvd_mul.mp k with u|u
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (support (ga.trans last) pr u) _) _
      · exact dvd_mul_of_dvd_right u _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (support (gt.trans first) pr k) _) _
  exact (Nat.mul_le_mul_left g (Nat.le_of_dvd pos dv)).trans_eq (by rw [←gb]; ring)

def Arc (T y P : ℕ) : Prop :=
  1 < P ∧ ∃ U V W Z : ℕ, Odd U ∧ 0 < V ∧ U ≤ P^2 ∧ V ≤ P ∧ W ≤ P^2 ∧ Z ≤ P^3 ∧
    U*T+Z = V*y+W

lemma start {P S T y : ℕ} (big : 1 < P) (odd : Odd S) (low : S ≤ P^2)
    (eq : y+1=S*T) : Arc T y P :=
  ⟨big,S,1,1,0,odd,by decide,low,by omega,one_le_pow₀ (by omega),by omega,by simpa using eq.symm⟩

private lemma cost {P S V Z c : ℕ} (vp : V ≤ P) (zp : Z ≤ P^3)
    (pp : 1 < P) (cp : 1 < c) (sc : S ≤ c^2) :
    S*Z+V*c*(S-1) ≤ (P*c)^3 := by
  have p2 : 2*P ≤ P^3 := by nlinarith [Nat.mul_le_mul_left P (show 2 ≤ P^2 by nlinarith)]
  have c2 : 2*c^2 ≤ c^3 := by nlinarith [Nat.mul_le_mul_right (c^2) cp]
  calc
    _ ≤ c^2*P^3+P*c*c^2 := Nat.add_le_add (Nat.mul_le_mul sc zp)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ vp) (le_trans (Nat.sub_le S 1) sc))
    _ ≤ (P*c)^3 := by
      nlinarith only [Nat.mul_le_mul_left (P^3) c2,Nat.mul_le_mul_left (c^3) p2]

theorem Arc.extend {P S T y r c z : ℕ} (h : Arc T y P) (cp : 1<c) (odd : Odd S)
    (low : S ≤ c^2) (val : y=c*r) (eq : z+1=S*(r+1)) : Arc T z (P*c) := by
  obtain ⟨pp,U,V,W,Z,up,vp,ul,vl,wl,zl,h⟩ := h
  have sp := odd.pos
  have cp' := Nat.zero_lt_of_lt cp
  refine ⟨pp.trans_le (Nat.le_mul_of_pos_right P cp'),S*U,V*c,S*W,S*Z+V*c*(S-1),
    odd.mul up,Nat.mul_pos vp cp',?_,Nat.mul_le_mul_right _ vl,?_,cost vl zl pp cp low,?_⟩
  · rw [mul_pow,mul_comm S]
    exact Nat.mul_le_mul ul low
  · rw [mul_pow,mul_comm S]
    exact Nat.mul_le_mul wl low
  have st : S*r+(S-1)=z := by rw [mul_add,mul_one] at eq; omega
  rw [val] at h
  rw [←st]
  linear_combination S*h

theorem packet_both {A B p q e f X Y D : ℕ} (first : X=A*p^e) (last : Y=B*q^f)
    (pp : 0<p) (qp : 0<q) (xp : 0<X) (yp : 0<Y) (ne : X ≠ Y)
    (l : X ≤ Y+D) (r : Y ≤ X+D) : Packet Y (A*p*(B*q)*D) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · apply (packet last first qp pp xp lt).mono le_rfl
    rw [mul_comm (B*q)]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (packet first last pp qp yp lt).mono lt.le (Nat.mul_le_mul_left _ (by omega))

theorem Arc.both {T y P p e c q f : ℕ} (h : Arc T y P) (val : y=c*q^f)
    (yp : 0 < y) (qp : 0 < q) (po : Odd p) (pl : 1 < p)
    (geom : T*(p-1)+1=p^e) :
    ∃ U V : ℕ, U ≤ P^2 ∧ V ≤ P ∧ 0 < V ∧
      Packet (V*(p-1)*c*q^f) (U*p*(V*(p-1)*c*q)*(P^3*p)) := by
  obtain ⟨pp,U,V,W,Z,up,vp,ul,vl,wl,zl,h⟩ := h
  have mp : 0 < p-1 := by omega
  have pd : 2 ∣ p-1 := by have := Nat.odd_iff.mp po; omega
  have xp := up.pos
  have yy : 0 < V*(p-1)*c*q^f := by rw [mul_assoc,←val]; positivity
  have ne : U*p^e ≠ V*(p-1)*c*q^f := by
    intro eq
    have d : 2 ∣ U*p^e := eq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right pd _) _) _
    have o := Nat.odd_iff.mp (up.mul (po.pow (n:=e)))
    omega
  have cross : U*p^e+Z*(p-1)=V*(p-1)*c*q^f+(W*(p-1)+U) := by
    rw [←geom,← show V*(p-1)*y=V*(p-1)*c*q^f by rw [val]; ring]
    linear_combination (p-1)*h
  have u3 : P^2 ≤ P^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have w : W*(p-1)+U ≤ P^3*p := calc
    _ ≤ P^3*(p-1)+P^3 := Nat.add_le_add (Nat.mul_le_mul_right _ (wl.trans u3)) (ul.trans u3)
    _ = P^3*p := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have z := Nat.mul_le_mul zl (Nat.sub_le p 1)
  exact ⟨U,V,ul,vl,vp,packet_both rfl rfl po.pos qp (by positivity) yy ne (by omega) (by omega)⟩

theorem Arc.bridge {T y P p e c q f : ℕ} (h : Arc T y P) (val : y=c*q^f)
    (yp : 0 < y) (qp : 0 < q) (po : Odd p) (pl : 1 < p)
    (geom : T*(p-1)+1=p^e) : Packet y (P^6*c*p^3*q) := by
  obtain ⟨U,V,ul,vl,vp,k⟩ := h.both val yp qp po pl geom
  apply k.mono
  · rw [mul_assoc,←val]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos vp (by omega))
  calc
    _ ≤ P^2*p*(P*p*c*q)*(P^3*p) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right p ul)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul vl (Nat.sub_le _ _)))))
    _ = _ := by ring

open SigmaFlux (sigma_sq_bound)

structure Row (x c p e : ℕ) : Prop where
  co : Odd c
  sq : IsSquare c
  pr : p.Prime
  res : p%3=1
  cp : c.Coprime p
  ex : e=1 ∨ 9≤ e
  proper : e=1 → 1<c
  val : x=c*p^e

namespace Row

variable {x c p e y : ℕ} (h : Row x c p e)
include h

lemma odd : Odd p :=
  h.pr.odd_of_ne_two (by intro he; have := h.res; omega)

lemma xo : Odd x := h.val.symm ▸ h.co.mul (h.odd.pow (n:=e))

lemma sp : Odd (σ 1 c) := SigmaFlux.square_parity h.co h.sq

lemma product (st : y+1=σ 1 x) : y+1=σ 1 c * σ 1 (p^e) := by
  rwa [h.val,isMultiplicative_sigma.map_mul_of_coprime (h.cp.pow_right e)] at st

lemma begin_arc (st : y+1=σ 1 x) : Arc (σ 1 (p^e)) y (2*c) := by
  have := h.co.pos
  exact start (by omega) h.sp ((sigma_sq_bound c).trans (Nat.pow_le_pow_left (by omega) _)) (h.product st)

lemma next_arc {T P : ℕ} (old : Arc T x P) (one : e=1) (st : y+1=σ 1 x) :
    Arc T y (P*c) := by
  have f : σ 1 p=p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) h.pr
  apply old.extend (h.proper one) h.sp (sigma_sq_bound c) (r:=p)
  · rw [h.val,one,pow_one]
  · simpa only [one,pow_one,f] using h.product st

lemma geometric : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
  rw [sigma_one_apply_prime_pow h.pr,geom_sum_mul_of_one_le h.pr.pos,
    Nat.sub_add_cancel (show 1 ≤ p^(e+1) from pow_pos h.pr.pos _)]

end Row

structure Block (x c p e : ℕ → ℕ) (l r : ℕ) : Prop where
  row : ∀ i, l ≤ i → i ≤ r → Row (x i) (c i) (p i) (e i)
  step : ∀ i, l ≤ i → i < r → x (i+1)+1=σ 1 (x i)
  mono : ∀ i j, l ≤ i → i ≤ j → j ≤ r → x i ≤ x j

namespace Block
variable {x c p e : ℕ → ℕ} {l r i j : ℕ} (b : Block x c p e l r)

include b

lemma sub (li : l ≤ i) (jr : j ≤ r) : Block x c p e i j :=
  ⟨fun k ik kj => b.row k (li.trans ik) (kj.trans jr),
   fun k ik kj => b.step k (li.trans ik) (kj.trans_le jr),
   fun k u ik ku uj => b.mono k u (li.trans ik) ku (uj.trans jr)⟩

lemma segment (li : l ≤ i) (ij : i < j) (jr : j ≤ r)
    (mid : ∀ k, i < k → k < j → e k=1) :
    Arc (σ 1 (p i^e i)) (x j) (2*∏ k∈Ico i j, c k) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [prod_Ico_succ_top (by omega : i ≤ j),←mul_assoc]
    by_cases z : i=j
    · subst j
      rw [Ico_self,prod_empty,mul_one]
      exact (b.row i li (by omega)).begin_arc (b.step i li (by omega))
    exact (b.row j (by omega) (by omega)).next_arc
      (ih (by omega) (by omega) fun k ik kj => mid k ik (by omega))
      (mid j (by omega) (by omega)) (b.step j (by omega) (by omega))

theorem triple (li : l ≤ i) (ij : i < j) (jr : j ≤ r)
    (mid : ∀ k, i < k → k < j → e k=1) :
    Packet (x j) ((2*∏ k∈Ico i j, c k)^6 * c j * p i^3 * p j) := by
  have a := b.row i li (ij.le.trans jr)
  have d := b.row j (li.trans ij.le) jr
  exact (b.segment li ij jr mid).bridge d.val d.xo.pos d.pr.pos a.odd a.pr.one_lt a.geometric

end Block

def Limit (t : ℕ) (x c e : ℕ → ℕ) (l r : ℕ) : Prop :=
  ∀ i, l ≤ i → i ≤ r → (e i=1 → c i ≤ 528) ∧ (e i ≠ 1 → c i^(t*32) ≤ x i)

namespace Block
variable {x c p e : ℕ → ℕ} {l r s t : ℕ} (b : Block x c p e l r)

include b

lemma next (lim : Limit t x c e l r) (high : 528*977 < x l)
    (ls : l ≤ s) (room : s+5866 ≤ r) :
    ∃ i, s ≤ i ∧ i ≤ s+5866 ∧ e i ≠ 1 ∧ ∀ k, s ≤ k → k < i → e k=1 := by
  have exists_bad : ∃ i, s ≤ i ∧ i ≤ s+5866 ∧ e i ≠ 1 := by
    by_contra! none
    apply SigmaFinite.stop (x:=fun i => x (s+i)) _ (fun i hi => b.step (s+i) (by omega) (by omega))
    intro i hi
    have lo : l ≤ s+i := by omega
    have up : s+i ≤ r := by omega
    have h := b.row (s+i) lo up
    have one := none (s+i) (by omega) (by omega)
    have sm := (lim (s+i) lo up).1 one
    have eq : x (s+i)=c (s+i)*p (s+i) := by rw [h.val,one,pow_one]
    have large : 977 < p (s+i) := by
      by_contra! bad
      have v := high.trans_le (b.mono l _ le_rfl lo up)
      rw [eq] at v
      exact v.not_ge (Nat.mul_le_mul sm bad)
    exact SigmaFinite.row (h.proper one) sm h.sq h.xo h.pr large h.res h.cp eq
  obtain ⟨lo,hi,ne⟩ := Nat.find_spec exists_bad
  refine ⟨Nat.find exists_bad,lo,hi,ne,fun k sk ki => ?_⟩
  by_contra nk
  exact Nat.find_min exists_bad ki ⟨sk,by omega,nk⟩

end Block

theorem select : ∀ x c p e : ℕ → ℕ, Monotone x → 528*977 < x 0 →
    (∀ i < 11733, x (i+1)+1 = σ 1 (x i)) →
    (∀ i ≤ 11733, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 3 = 1 ∧
      (c i).Coprime (p i) ∧ (e i = 1 ∨ 9 ≤ e i) ∧ (e i = 1 → 1 < c i ∧ c i ≤ 528) ∧
      x i = c i*p i^e i) →
    ∃ i j : ℕ, i < j ∧ j ≤ 11733 ∧ j ≤ i+5867 ∧ 9 ≤ e i ∧ 9 ≤ e j ∧
      (∀ k, i < k → k < j → e k = 1) ∧
      ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ x j ≤ g*(a+b) ∧
        g*(∏ v ∈ (a*b*(a+b)).primeFactors, v) ≤
          (2*∏ k ∈ Ico i j, c k)^6 * c j * p i^3 * p j := by
  intro x c p e mx high st h
  have b : Block x c p e 0 11733 := by
    refine ⟨?_,fun i _ hi => st i hi,fun _ _ _ ij _ => mx ij⟩
    intro i _ hi
    obtain ⟨o,s,pr,r,cp,t,f,v⟩ := h i hi
    exact ⟨o,s,pr,r,cp,t,fun eq => (f eq).1,v⟩
  have lim : Limit 0 x c e 0 11733 := by
    intro i z h'
    refine ⟨fun eq => ((h i h').2.2.2.2.2.2.1 eq).2,fun _ => ?_⟩
    simpa using (show 1 ≤ x i from (b.row i z h').xo.pos)
  obtain ⟨i,li,il,hi,_⟩ := b.next lim high le_rfl (by decide)
  obtain ⟨j,ij,jl,hj,mid⟩ := b.next lim high (s:=i+1) (by omega) (by omega)
  have jr : j ≤ 11733 := by omega
  exact ⟨i,j,ij,jr,by omega,(b.row i li (by omega)).ex.resolve_left hi,
    (b.row j (by omega) jr).ex.resolve_left hj,mid,b.triple li ij jr mid⟩

end
end SigmaQuality

namespace SigmaABC
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma height {K Y P c p q : ℕ}
    (abc : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      a+b ≤ K*(∏ v ∈ (a*b*(a+b)).primeFactors, v)^2)
    (packet : ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ Y ≤ g*(a+b) ∧
        g*(∏ v ∈ (a*b*(a+b)).primeFactors, v) ≤ P^6*c*p^3*q)
    (yp : 0 < Y) (head : p^9 ≤ Y) (tail : c*q^9 ≤ Y) :
    Y ≤ K^9*P^108*c^16 := by
  obtain ⟨a,b,g,ap,bp,cp,gp,big,low⟩ := packet
  let R := ∏ v ∈ (a*b*(a+b)).primeFactors, v
  have st : Y ≤ K*(P^6*c*p^3*q)^2 := calc
    _ ≤ g*(K*R^2) := big.trans (Nat.mul_le_mul_left _ (abc a b ap bp cp))
    _ ≤ g^2*(K*R^2) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) g)
    _ = K*(g*R)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2)
  have bound : Y^9 ≤ (K^9*P^108*c^16) * Y^8 := calc
    _ ≤ (K*(P^6*c*p^3*q)^2)^9 := Nat.pow_le_pow_left st _
    _ = (K^9*P^108*c^16) * ((p^9)^6 * (c*q^9)^2) := by ring
    _ ≤ (K^9*P^108*c^16) * (Y^6 * Y^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left head 6) (Nat.pow_le_pow_left tail 2))
    _ = _ := by rw [← pow_add]
  rw [show 9 = 8+1 by decide, pow_succ' Y 8] at bound
  exact Nat.le_of_mul_le_mul_right bound (pow_pos yp 8)

lemma product {L i j : ℕ} {c : ℕ → ℕ} (ij : i<j) (jl : j ≤ i+1+L)
    (small : ∀ k, i<k → k<j → c k ≤ 528) :
    2*(∏ k∈Ico i j, c k) ≤ (2*528^L) * c i := by
  rw [prod_eq_prod_Ico_succ_bot ij]
  have lim : (∏ k∈Ico (i+1) j, c k) ≤ 528^L := calc
    _ ≤ ∏ _k∈Ico (i+1) j, (528:ℕ) :=
      by
        gcongr with k hk
        exact small k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
    _ ≤ _ := by
      rw [prod_const,Nat.card_Ico]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (c i) lim)).trans_eq (by ring)

lemma isolate {Y H D P a b B n m k t : ℕ} (bp : 0<B)
    (price : Y ≤ H*P^n*b^m) (prod : P ≤ D*a) (al : a ≤ B) (bl : b ≤ B)
    (eq : n+m=t*31) (cap : (B^t)^32 ≤ Y) (kdef : k=H*D^n) :
    Y ≤ k^32 := by
  have h : Y ≤ k * (B^t)^31 := calc
    _ ≤ H*(D*B)^n*B^m := price.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod.trans (Nat.mul_le_mul_left D al)) _))
      (Nat.pow_le_pow_left bl _))
    _ = k*(B^t)^31 := by rw [kdef,mul_pow,←pow_mul,←eq,pow_add]; ring
  have v : B^t ≤ k := by
    have u := cap.trans h
    rw [show 32=31+1 by decide,pow_succ'] at u
    exact Nat.le_of_mul_le_mul_right u (pow_pos (pow_pos bp _) _)
  exact h.trans ((Nat.mul_le_mul_left k (Nat.pow_le_pow_left v 31)).trans_eq (pow_succ' k 31).symm)

lemma window {K : ℕ} (abc : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      a+b ≤ K*(∏ v ∈ (a*b*(a+b)).primeFactors, v)^2) :
    ∀ x c p e : ℕ → ℕ, Monotone x →
    (∀ i < 11733, x (i+1)+1 = σ 1 (x i)) →
    (∀ i ≤ 11733, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 3 = 1 ∧
      (c i).Coprime (p i) ∧ (e i = 1 ∨ 9 ≤ e i) ∧ (e i = 1 → 1 < c i ∧ c i ≤ 528) ∧
      x i = c i*p i^e i) →
    (∀ i ≤ 11733, e i ≠ 1 → c i^128 ≤ x i) →
    x 0 ≤ max (528*977) ((K^9*(2*528^5866)^108)^32) := by
  intro x c p e mx st hrow cap
  by_contra! high
  obtain ⟨hi0,lo⟩ := max_lt_iff.mp high
  obtain ⟨i,j,ij,jr,jl,ei,ej,mid,w⟩ := SigmaQuality.select x c p e mx hi0 st hrow
  have ir : i ≤ 11733 := ij.le.trans jr
  obtain ⟨oi,_,pi,_,_,_,_,vi⟩ := hrow i ir
  obtain ⟨oj,_,pj,_,_,_,_,vj⟩ := hrow j jr
  have head : p i^9 ≤ x j := by
    apply le_trans _ (mx ij.le)
    rw [vi]
    exact (Nat.pow_le_pow_right pi.pos ei).trans (Nat.le_mul_of_pos_left _ oi.pos)
  have last : c j*p j^9 ≤ x j := by
    rw [vj]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pj.pos ej)
  have jp : 0 < x j := by rw [vj]; exact Nat.mul_pos oj.pos (pow_pos pj.pos _)
  have price := height abc w jp head last
  have sm (k : ℕ) (ik : i < k) (kj : k < j) : c k ≤ 528 :=
    ((hrow k (kj.le.trans jr)).2.2.2.2.2.2.1 (mid k ik kj)).2
  have lim : (max (c i) (c j))^128 ≤ x j := by
    rcases le_total (c i) (c j) with a|a
    · rw [max_eq_right a]; exact cap j jr (by omega)
    rw [max_eq_left a]
    exact (cap i ir (by omega)).trans (mx ij.le)
  rw [show 128=4*32 by decide,pow_mul] at lim
  have pos := oi.pos.trans_le (le_max_left (c i) (c j))
  have bound := isolate pos price (product (L:=5866) ij jl sm)
    (le_max_left ..) (le_max_right ..) (by decide) lim rfl
  exact (lo.trans_le (mx (Nat.zero_le j))).not_ge bound
end SigmaABC

namespace SigmaABC
open Finset SigmaQuality
open OAI.NumberTheory.ABC (radical)
noncomputable section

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

lemma square_height {K T y P p e : ℕ} (abc : PowerBound 11 K)
    (h : Arc T y P) (yp : 0 < y) (ys : IsSquare y)
    (po : Odd p) (pl : 1 < p) (geom : T*(p-1)+1=p^e) (head : p^9 ≤ y) :
    y ≤ K*P^72 := by
  obtain ⟨q,hq⟩ := ys
  rw [←pow_two] at hq
  have qp : 0 < q := Nat.pos_of_ne_zero fun z => by rw [z] at hq; norm_num at hq; omega
  have pkt := h.bridge (c:=1) (f:=2) (q:=q) (by rw [one_mul,hq]) yp qp po pl geom
  have price := packet_power abc pkt
  have u : (p^3)^12 ≤ y^4 := by
    rw [←pow_mul,show 3*12=9*4 by decide,pow_mul]
    exact Nat.pow_le_pow_left head _
  apply le_of_mul_le_mul_right _ (pow_pos yp 10)
  calc
    y*y^10 = y^11 := by ring
    _ ≤ _ := price
    _ = K*(P^72*(p^3)^12*y^6) := by rw [hq]; ring
    _ ≤ K*(P^72*y^4*y^6) := by gcongr
    _ = _ := by ring

end
end SigmaABC

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.lean#L43-L298 (via LTS Wiki)
namespace SigmaABC.Orbit
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

theorem odd_pow_same {m a e : ℕ} (h : a ^ 2 ≡ 1 [MOD m]) (he : Odd e) :
    a ^ e ≡ a [MOD m] := by
  obtain ⟨t, rfl⟩ := he
  rw [pow_succ, pow_mul]
  simpa using (h.pow t).mul_right a

theorem prime_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hp : p.Prime) (he : Odd (n.factorization p)) : p % 12 = 1 := by
  have hf := ha _ _ (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p))
  change p ^ (n.factorization p) % 12 ∈ ({0, 1, 4, 9} : Finset ℕ) at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have ht : p % 3 ≠ 2 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 3] := by
      change p ^ 2 % 3 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 3 = p % 3 at hpow
    omega
  have hq : p % 4 ≠ 3 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 4 = p % 4 at hpow
    omega
  have hodd := hp.eq_two_or_odd
  by_cases h3 : 3 ∣ p
  · have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  · omega

private theorem sigma_pow_mod {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) ≡ e + 1 [MOD 4] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, h]; rfl
  simp [hcast]

private theorem sigma_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 (ordCompl[p] n) := by
  have hc := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  exact (congrArg (fun x => σ 1 x) (Nat.ordProj_mul_ordCompl_eq_self n p).symm).trans
    (isMultiplicative_sigma.map_mul_of_coprime hc)

private theorem four_not_dvd {n : ℕ} (hn : n ≠ 0)
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) :
    ¬ 4 ∣ σ 1 n := by
  have h := hnxt (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem exponent_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (he : Odd (n.factorization p)) :
    n.factorization p % 4 = 1 := by
  have h := prime_residue hn ha hp he
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  have hnd : ¬ 4 ∣ σ 1 (p ^ n.factorization p) := by
    intro h4
    apply four_not_dvd hn hnxt
    rw [sigma_split hn hp]
    exact dvd_mul_of_dvd_left h4 _
  obtain ⟨t, ht⟩ := he
  omega

private theorem even_sigma_power {n p : ℕ} (hp : p.Prime) (h : p % 12 = 1)
    (he : Odd (n.factorization p)) : 2 ∣ σ 1 (p ^ n.factorization p) := by
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  rcases he with ⟨t, ht⟩
  omega

theorem unique_odd_exponent {n p q : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (hq : q.Prime)
    (hep : Odd (n.factorization p)) (heq : Odd (n.factorization q)) : p = q := by
  by_contra hpq
  have ep := even_sigma_power hp (prime_residue hn ha hp hep) hep
  have hfac : (ordCompl[p] n).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hpq)]
  have eq := even_sigma_power (n := ordCompl[p] n) hq (prime_residue hn ha hq heq) (hfac ▸ heq)
  have ec : 2 ∣ σ 1 (ordCompl[p] n) := by
    rw [sigma_split (Nat.ordCompl_pos p hn).ne' hq]
    exact dvd_mul_of_dvd_left eq _
  apply four_not_dvd hn hnxt
  rw [sigma_split hn hp]
  exact Nat.mul_dvd_mul ep ec

private theorem square_of_even_factors {m : ℕ} (hm : m ≠ 0)
    (he : ∀ q ∈ m.primeFactors, Even (m.factorization q)) : IsSquare m := by
  use ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
  rw [← pow_two, ← Finset.prod_pow]
  have prod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  refine prod.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  rw [← pow_mul]
  obtain ⟨j, hj⟩ := he q hq
  congr 1
  omega

theorem odd_sigma_of_two_power (e : ℕ) : σ 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (e+1)]
    omega

theorem even_step_not_square {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    ¬ IsSquare (σ 1 n - 1) := by
  let k := n.factorization 2
  let M := σ 1 (2 ^ k)
  have hk : 1 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using he)
  have hm : M + 1 = 2 ^ (k+1) := odd_sigma_of_two_power k
  have h4 : 4 ∣ 2 ^ (k+1) := by
    exact (pow_dvd_pow 2 (by omega : 2 ≤ k+1))
  have hr : M % 4 = 3 := by omega
  have hodd : Odd M := Nat.odd_iff.mpr (by omega)
  have hj := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := -1) (b := M)
    (by rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four hr])
  have hd : M ∣ σ 1 n := by rw [sigma_split hn.ne' Nat.prime_two]; exact dvd_mul_right _ _
  have hpos := sigma_pos 1 n hn.ne'
  rintro ⟨u, hu⟩
  have heq : u * u + 1 = σ 1 n := by omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [← heq, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hz
  apply hj
  refine ⟨(u : ZMod M), ?_⟩
  push_cast
  linear_combination -hz

theorem even_step_square {t : ℕ} (ht : 0 < t) : Even (σ 1 (t^2) - 1) := by
  have hn := (pow_pos ht 2).ne'
  have hs : ((σ 1 (t^2) : ℕ) : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      simp only [mul_one, ← sigma_one_apply_prime_pow Nat.prime_two]
      rw [← ZMod.natCast_mod _ 2]
      have h := odd_sigma_of_two_power ((t^2).factorization 2)
      have he : 2 ∣ 2 ^ ((t^2).factorization 2+1) := dvd_pow_self 2 (by omega)
      rw [show σ 1 (2^((t^2).factorization 2)) % 2 = 1 by omega]
      rfl
    · have hodd := hpr.eq_two_or_odd.resolve_left h2
      have hc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      simp [hc, Nat.factorization_pow, show (2 : ZMod 2) = 0 by decide]
  have hmod : σ 1 (t^2) % 2 = 1 := (ZMod.natCast_eq_natCast_iff (σ 1 (t^2)) 1 2).mp hs
  exact ⟨(σ 1 (t^2)) / 2, by omega⟩

theorem no_three {n : ℕ} (hn : n ≠ 0)
    (next : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) : ¬ 3 ∣ σ 1 n := by
  have h := next (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem normal_form {n : ℕ} (hn : n ≠ 0)
    (a : ∀ c d : ℕ, n = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (b : ∀ c d : ℕ, σ 1 n - 1 = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (ns : ¬ IsSquare n) :
    ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧ (e % 12 = 1 ∨ e % 12 = 9) ∧
      p.Coprime u ∧ n = p^e * u^2 ∧ n.factorization p = e ∧ Odd e := by
  obtain ⟨p, hp, he⟩ : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra! h
    exact ns (square_of_even_factors hn fun p hp => Nat.not_odd_iff_even.mp (h p hp))
  have pr := Nat.prime_of_mem_primeFactors hp
  have res := prime_residue hn a pr he
  have four := exponent_residue hn a b pr he
  have three : n.factorization p % 3 ≠ 2 := by
    intro bad
    have z : (σ 1 (p^n.factorization p) : ZMod 3) = 0 := by
      have one : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
        rfl
      have div : 3 ∣ n.factorization p + 1 := by omega
      rw [sigma_one_apply_prime_pow pr, Nat.cast_sum]
      simpa [one] using (ZMod.natCast_eq_zero_iff ..).mpr div
    apply no_three hn b
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff ..).mp z) _
  have sq : IsSquare (ordCompl[p] n) := by
    apply square_of_even_factors (Nat.ordCompl_pos p hn).ne'
    intro q hq
    have ne : q ≠ p := by
      rintro rfl
      exact pr.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl pr hn)
        (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne ne]
    exact Nat.not_odd_iff_even.mp fun h =>
      ne (unique_odd_exponent hn a b (Nat.prime_of_mem_primeFactors hq) pr h he)
  obtain ⟨u, hu⟩ := sq
  have cop := Nat.coprime_ordCompl pr hn
  rw [hu] at cop
  refine ⟨p, n.factorization p, u, pr, res, by omega, Nat.Coprime.of_dvd_right (dvd_mul_right u u) cop, ?_, rfl, he⟩
  rw [pow_two, ← hu]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

theorem successor_odd {n p : ℕ} (hn : n ≠ 0) (pr : p.Prime) (res : p % 12 = 1)
    (odd : Odd (n.factorization p)) : Odd (σ 1 n - 1) := by
  have div : 2 ∣ σ 1 n := by
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left (even_sigma_power pr res odd) _
  have := sigma_pos 1 _ hn
  exact Nat.odd_iff.mpr (by omega)

theorem strict_step {n : ℕ} (hn : 1 < n) (comp : ¬ n.Prime) : n < σ 1 n - 1 := by
  obtain ⟨d, hd, h1, h2⟩ := Nat.exists_dvd_of_not_prime2 hn comp
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n ≠ 0 by omega]
  have gain := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1 ≠ d by omega, show 1 ≠ n by omega, h2.ne, ← sigma_one_apply] at gain
  omega

end SigmaABC.Orbit

namespace SigmaABC.Orbit
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open SigmaTriple (odd_root_table label)
noncomputable section

lemma small_residue {u : ℕ} (lo : 1 < u) (hi : u ≤ 22) (nd : ¬ 3 ∣ σ 1 (u^2)) :
    σ 1 (u^2) % 3 = 1 := by
  by_cases o : u%2=1
  · exact (odd_root_table lo hi o nd).1
  have s : σ 1 ((3:ℕ)^4) = 121 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    decide
  have h : u=2 ∨ u=4 ∨ u=6 ∨ u=8 ∨ u=10 ∨ u=12 ∨ u=14 ∨ u=16 ∨ u=18 ∨ u=20 ∨ u=22 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show (2:ℕ)^2=2^2 by decide,sigma_one_apply_prime_pow Nat.prime_two]
    decide
  · rw [show (4:ℕ)^2=2^4 by decide,sigma_one_apply_prime_pow Nat.prime_two]
    decide
  · rw [show (6:ℕ)^2=2^2*3^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^2) (3^2)),
      sigma_one_apply_prime_pow Nat.prime_two,sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  · rw [show (8:ℕ)^2=2^6 by decide,sigma_one_apply_prime_pow Nat.prime_two]
    decide
  · rw [show (10:ℕ)^2=2^2*5^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^2) (5^2)),
      sigma_one_apply_prime_pow Nat.prime_two,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  · rw [show (12:ℕ)^2=2^4*3^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^4) (3^2)),
      sigma_one_apply_prime_pow Nat.prime_two,sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  · rw [show (14:ℕ)^2=2^2*7^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^2) (7^2)),
      sigma_one_apply_prime_pow Nat.prime_two,sigma_one_apply_prime_pow (by decide : Nat.Prime 7)] at nd
    exact (nd (by decide)).elim
  · rw [show (16:ℕ)^2=2^8 by decide,sigma_one_apply_prime_pow Nat.prime_two]
    decide
  · rw [show (18:ℕ)^2=2^2*3^4 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^2) (3^4)),
      sigma_one_apply_prime_pow Nat.prime_two,s]
    decide
  · rw [show (20:ℕ)^2=2^4*5^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^4) (5^2)),
      sigma_one_apply_prime_pow Nat.prime_two,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  · rw [show (22:ℕ)^2=2^2*11^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2^2) (11^2)),
      sigma_one_apply_prime_pow Nat.prime_two,sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    decide

lemma plus_nonsquare {y q : ℕ} (m : q%4=3) (d : q ∣ y+1) : ¬ IsSquare y := by
  have hj := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := -1) (b := q)
    (by rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four m])
  rintro ⟨t,rfl⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr d
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at h
  exact hj ⟨(t : ZMod q), by push_cast; linear_combination -h⟩

lemma bad_label {u : ℕ} (v : label u) : ∃ q, q%4=3 ∧ q ∣ σ 1 (u^2) := by
  rcases v with rfl|rfl|rfl
  · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    exact ⟨31,by decide,by decide⟩
  · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    exact ⟨7,by decide,by decide⟩
  · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
    exact ⟨307,by decide,by decide⟩

structure Factor (x p e u : ℕ) : Prop where
  pr : p.Prime
  r : p%12=1
  exp : e%12=1 ∨ e%12=9
  cp : p.Coprime u
  val : x=p^e*u^2
  up : 0 < u
  short : e=1 → 1<u ∧ u ≤ 22
  cap : e≠1 → (u^2)^128 ≤ x

namespace Factor
variable {x p e u y : ℕ} (h : Factor x p e u)
include h

lemma product (st : y+1=σ 1 x) : y+1=σ 1 (u^2)*σ 1 (p^e) := by
  rw [st,h.val,isMultiplicative_sigma.map_mul_of_coprime ((h.cp.pow_left _).pow_right _),mul_comm]

lemma simple (st : y+1=σ 1 x) (nd : ¬ 3 ∣ σ 1 x) (one : e=1) :
    y%3=1 ∧ (Odd x → x%3=1 → ¬ IsSquare y) := by
  obtain ⟨lo,hi⟩ := h.short one
  have t := h.product st
  have f : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) h.pr
  rw [one,pow_one,f] at t
  have good : ¬3 ∣ σ 1 (u^2) := fun a => nd (st ▸ t ▸ dvd_mul_of_dvd_left a _)
  have r := h.r
  have l : (y+1)%3 = 2 := by rw [t,Nat.mul_mod,small_residue lo hi good,show (p+1)%3=2 by omega]
  refine ⟨by omega,?_⟩
  intro odd xr
  have dv : u ∣ x := h.val ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  have o := Nat.odd_iff.mp (odd.of_dvd_nat dv)
  have n3 : ¬ 3 ∣ u := fun a => by have := a.trans dv; omega
  obtain ⟨q,m,d⟩ := bad_label ((odd_root_table lo hi o good).2 n3)
  exact plus_nonsquare m (t ▸ dvd_mul_of_dvd_left d _)

end Factor
open SigmaQuality

def Exit (x : ℕ) := ∃ p e u : ℕ, p.Prime ∧ p%12=1 ∧ (e%12=1 ∨ e%12=9) ∧
  p.Coprime u ∧ x=p^e*u^2 ∧ 23≤u ∧ (e=1 ∨ x<(u^2)^128)

def Allowed (x : ℕ) := ∀ a b : ℕ, x=a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)

lemma factor {x : ℕ} (composite : ¬ x.Prime) (ok : Allowed x)
    (next : Allowed (σ 1 x-1)) (ns : ¬ IsSquare x) (big : 528^128 ≤ x) (miss : ¬ Exit x) :
    ∃ p e u : ℕ, Factor x p e u := by
  obtain ⟨p,e,u,pr,r,h,cp,v,_,_⟩ := normal_form (by omega) ok next ns
  have up : 0 < u := by by_contra! a; rw [show u=0 by omega] at v; norm_num at v; omega
  have out : 23≤u → (e=1 ∨ x<(u^2)^128) → False := fun a b => miss ⟨p,e,u,pr,r,h,cp,v,a,b⟩
  refine ⟨p,e,u,pr,r,h,cp,v,up,?_,?_⟩
  · intro he
    have h1 : u≠1 := by intro g; rw [g,he,pow_one,one_pow,mul_one] at v; exact composite (v ▸ pr)
    exact ⟨by omega, Nat.lt_succ_iff.mp (lt_of_not_ge fun k => out k (.inl he))⟩
  intro _
  by_cases large : 23 ≤ u
  · exact le_of_not_gt fun k => out large (.inr k)
  exact (Nat.pow_le_pow_left (by nlinarith : u^2≤528) _).trans big

lemma absorb {K P c y : ℕ} (cp : 0<c) (yp : 0<y)
    (small : c^128 ≤ y) (coef : P ≤ 1056*c) (bound : y ≤ K*P^72) :
    y ≤ (K*1056^72)^3 := by
  apply le_of_mul_le_mul_right _ (pow_pos yp 2)
  have b : y ≤ K*1056^72*c^72 := by
    rw [mul_assoc,←mul_pow]
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left coef _))
  calc
    y*y^2 = y^3 := by ring
    _ ≤ (K*1056^72*c^72)^3 := Nat.pow_le_pow_left b _
    _ ≤ _ := by
      rw [mul_pow (K*1056^72),←pow_mul]
      apply Nat.mul_le_mul_left
      apply le_trans _ (Nat.pow_le_pow_left small 2)
      rw [←pow_mul]
      exact Nat.pow_le_pow_right cp (by decide)

namespace Factor
variable {x p e u y : ℕ} (h : Factor x p e u)
include h

lemma parity : Odd (σ 1 (u^2)) := by
  have t := even_step_square h.up
  have a := sigma_pos 1 _ (pow_pos h.up 2).ne'
  exact Nat.odd_iff.mpr (by have := Nat.even_iff.mp t; omega)

lemma begin_arc (st : y+1=σ 1 x) : Arc (σ 1 (p^e)) y (2*u^2) := by
  have up := pow_pos h.up 2
  exact start (by omega) h.parity
    ((SigmaFlux.sigma_sq_bound _).trans (Nat.pow_le_pow_left (by omega) _)) (h.product st)

lemma extend_arc {P T : ℕ} (a : Arc T x P) (one : e=1) (st : y+1=σ 1 x) :
    Arc T y (P*u^2) := by
  have f : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) h.pr
  apply a.extend (one_lt_pow₀ (h.short one).1 (by decide)) h.parity
    (SigmaFlux.sigma_sq_bound _) (r:=p)
  · rw [h.val,one,pow_one,mul_comm]
  rw [h.product st,one,pow_one,f]

lemma obstruct {K P : ℕ} (abc : PowerBound 11 K) (ne : e≠1)
    (a : Arc (σ 1 (p^e)) y P) (coef : P≤1056*u^2)
    (xy : x ≤ y) (high : (K*1056^72)^3 < y) : ¬ IsSquare y := by
  intro bad
  have po := h.pr.odd_of_ne_two (by have := h.r; omega)
  have geom : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
    rw [sigma_one_apply_prime_pow h.pr,geom_sum_mul_of_one_le h.pr.pos,
      Nat.sub_add_cancel (show 1 ≤ p^(e+1) from pow_pos h.pr.pos _)]
  have head : p^9 ≤ y := by
    apply le_trans _ xy
    rw [h.val]
    exact (Nat.pow_le_pow_right h.pr.pos (by have := h.exp; omega)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos h.up 2))
  have yp := Nat.zero_lt_of_lt high
  exact high.not_ge (absorb (pow_pos h.up 2) yp ((h.cap ne).trans xy) coef
    (square_height abc a yp bad po h.pr.one_lt geom head))

end Factor

theorem two_steps {K x y z p e u q f v : ℕ} (abc : PowerBound 11 K)
    (a : Factor x p e u) (b : Factor y q f v)
    (xy : x≤y) (yz : y≤z) (s : y+1=σ 1 x) (t : z+1=σ 1 y)
    (x3 : ¬3 ∣ σ 1 x) (y3 : ¬3 ∣ σ 1 y) (odd : Odd y)
    (high : (K*1056^72)^3 < z) : ¬ IsSquare z := by
  by_cases bf : f=1
  · by_cases ae : e=1
    · exact (b.simple t y3 bf).2 odd (a.simple s x3 ae).1
    have small : v^2 ≤ 528 := by have := (b.short bf).2; nlinarith
    have c : 2*u^2*v^2 ≤ 1056*u^2 := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    exact a.obstruct abc ae (b.extend_arc (a.begin_arc s) bf t) c (xy.trans yz) high
  exact b.obstruct abc bf (b.begin_arc t) (Nat.mul_le_mul_right _ (by decide)) yz high

structure Chain (x : ℕ → ℕ) : Prop where
  inc : StrictMono x
  gt : ∀ i, 1<x i
  st : ∀ i, x (i+1)+1=σ 1 (x i)
  ok : ∀ i, Allowed (x i)
  comp : ∀ i, ¬ (x i).Prime

namespace Chain
variable {x : ℕ → ℕ} (s : Chain x)
include s

lemma nz (i : ℕ) : x i ≠ 0 := (Nat.zero_lt_of_lt (s.gt i)).ne'

lemma next (i : ℕ) : Allowed (σ 1 (x i)-1) := by
  rw [←s.st,Nat.add_sub_cancel]
  exact s.ok _

lemma odd_after (i : ℕ) (ns : ¬ IsSquare (x i)) : Odd (x (i+1)) := by
  obtain ⟨p,_,_,pr,r,_,_,_,v,oe⟩ := normal_form (s.nz i) (s.ok i) (s.next i) ns
  have a := successor_odd (s.nz i) pr r (v ▸ oe)
  rwa [←s.st,Nat.add_sub_cancel] at a

lemma even_after (i : ℕ) (sq : IsSquare (x i)) : Even (x (i+1)) := by
  obtain ⟨u,hu⟩ := sq
  rw [←pow_two] at hu
  have up : 0<u := by
    by_contra! h
    apply s.nz i
    rw [hu,show u=0 by omega]
    decide
  have st : x (i+1)=σ 1 (x i)-1 := by rw [←s.st,Nat.add_sub_cancel]
  rw [st,hu]
  exact even_step_square up

lemma before (i : ℕ) (sq : IsSquare (x (i+1))) : Odd (x i) := by
  by_contra h
  apply even_step_not_square (Nat.zero_lt_of_lt (s.gt i))
    (by have := Nat.odd_iff.not.mp h; omega)
  rwa [←s.st,Nat.add_sub_cancel]

lemma odd_square {K : ℕ} (abc : PowerBound 11 K) (i : ℕ)
    (lo : 528^128 ≤ x i) (hi : (K*1056^72)^3 < x (i+2))
    (odd : Odd (x (i+2))) (sq : IsSquare (x (i+2))) :
    Exit (x i) ∨ Exit (x (i+1)) := by
  by_contra! bad
  have o := s.before (i+1) sq
  have na : ¬ IsSquare (x i) := fun a => (Nat.not_even_iff_odd.mpr o) (s.even_after i a)
  have nb : ¬ IsSquare (x (i+1)) := fun b => (Nat.not_even_iff_odd.mpr odd) (s.even_after _ b)
  have xy := s.inc.monotone (Nat.le_succ i)
  obtain ⟨p,e,u,a⟩ := factor (s.comp _) (s.ok _) (s.next _) na lo bad.1
  obtain ⟨q,f,v,b⟩ := factor (s.comp _) (s.ok _) (s.next _) nb (lo.trans xy) bad.2
  exact two_steps abc a b xy (s.inc.monotone (Nat.le_succ _)) (s.st _) (s.st _)
    (no_three (s.nz _) (s.next _)) (no_three (s.nz _) (s.next _)) o hi sq

lemma no_square {K : ℕ} (abc : PowerBound 11 K) (i : ℕ)
    (lo : 528^128 ≤ x i) (hi : (K*1056^72)^3 < x i)
    (a : ¬ Exit (x i)) (b : ¬ Exit (x (i+1))) (c : ¬ Exit (x (i+2))) :
    ¬ IsSquare (x (i+3)) := by
  intro sq
  by_cases t : IsSquare (x (i+2))
  · exact (s.odd_square abc i lo (hi.trans_le (s.inc.monotone (by omega)))
      (s.before (i+2) sq) t).elim a b
  exact (s.odd_square abc (i+1) (lo.trans (s.inc.monotone (by omega)))
    (hi.trans_le (s.inc.monotone (by omega))) (s.odd_after _ t) sq).elim b c

lemma block {K B : ℕ} (abc : PowerBound 11 K)
    (weak : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      a+b ≤ B*(∏ v ∈ (a*b*(a+b)).primeFactors, v)^2)
    (k : ℕ) (lo : 528^128 ≤ x k) (hi : (K*1056^72)^3 < x k)
    (top : max (528*977) ((B^9*(2*528^5866)^108)^32) < x k) :
    ∃ i ≤ 11737, Exit (x (k+i)) := by
  by_contra! bad
  have ns (i : ℕ) (ik : k+3 ≤ i) (il : i ≤ k+11737) : ¬ IsSquare (x i) := by
    obtain ⟨a,rfl⟩ : ∃ a, i=k+a+3 := ⟨i-k-3,by omega⟩
    exact s.no_square abc _ (lo.trans (s.inc.monotone (by omega)))
      (hi.trans_le (s.inc.monotone (by omega))) (bad a (by omega))
      (bad (a+1) (by omega)) (bad (a+2) (by omega))
  let j := k+4
  have rows (i : ℕ) (li : i ≤ 11733) : ∃ p e u : ℕ, Factor (x (j+i)) p e u := by
    unfold j
    rw [Nat.add_assoc]
    exact factor (s.comp _) (s.ok _) (s.next _) (ns _ (by omega) (by omega))
      (lo.trans (s.inc.monotone (by omega))) (bad _ (by omega))
  choose! p e u h using rows
  have high := top.trans_le (s.inc.monotone (show k ≤ j+0 by unfold j; omega))
  apply high.not_ge
  apply window weak (fun i => x (j+i)) (fun i => u i^2) p e
    (fun _ _ ij => s.inc.monotone (Nat.add_le_add_left ij j))
    (fun i _ => s.st (j+i)) _ (fun i li => (h i li).cap)
  intro i li
  have q := h i li
  have odd : Odd (x (j+i)) := by
    rw [show j+i=k+3+i+1 by unfold j; omega]
    exact s.odd_after _ (ns _ (by omega) (by omega))
  have ex := q.exp
  have r := q.r
  refine ⟨odd.of_dvd_nat (q.val ▸ dvd_mul_of_dvd_right (dvd_refl _) _),
    ⟨u i,pow_two _⟩,q.pr,by omega,q.cp.symm.pow_left 2,by omega,?_,q.val.trans (mul_comm ..)⟩
  intro one
  obtain ⟨a,b⟩ := q.short one
  exact ⟨one_lt_pow₀ a (by decide),by nlinarith⟩

end Chain

theorem direct :
    ∃ N : ℕ, ∀ n : ℕ, 1 < n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n = a*b → a.Coprime b →
        a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
      (∃ i, Squarefree (x i)) ∨ ∀ k ≥ N, ∃ i ≤ 11737, Exit (x (k+i)) := by
  obtain ⟨K,hK⟩ := power_bound (d:=11) (by decide)
  obtain ⟨B,h⟩ := power_bound (d:=1) (by decide)
  have hB (a b : ℕ) (ap : 0<a) (bp : 0<b) (cp : a.Coprime b) :
      a+b ≤ B*(∏ v ∈ (a*b*(a+b)).primeFactors,v)^2 := by
    simpa only [pow_one,rad] using h a b ap bp cp
  let L := max (528*977) ((B^9*(2*528^5866)^108)^32)
  let N := max (528^128) (max ((K*1056^72)^3+1) (L+1))
  refine ⟨N,?_⟩
  intro n hn ok x
  by_cases done : ∃ i, Squarefree (x i)
  · exact Or.inl done
  have np (i : ℕ) : ¬ (x i).Prime := fun h => done ⟨i,h.squarefree⟩
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1<x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (np i))
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (gt i) (np i)
  have edge (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (Nat.zero_lt_of_lt (gt i)).ne')]
  have chain : Chain x := ⟨inc,gt,edge,ok,np⟩
  right
  intro k high
  obtain ⟨lo,t⟩ := max_le_iff.mp (show N ≤ x k from high.trans (inc.id_le k))
  obtain ⟨hi,top⟩ := max_le_iff.mp t
  exact chain.block hK hB k lo hi top

#print axioms direct

end
end SigmaABC.Orbit
