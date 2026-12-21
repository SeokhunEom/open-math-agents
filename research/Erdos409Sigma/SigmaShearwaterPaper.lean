import SigmaKittiwakePaper

/-! Uniform sparsity of long quartic paths subject to any fixed power saving relative to the square of the prime. -/

/-! Turn the quadratic coefficient into an estimate at the sampled prime without any hypothesis about its size relative to the slope. -/

namespace SigmaShearwater
noncomputable section
open Finset Filter Polynomial
open scoped Classical
open SigmaHazel (Contact)
open SigmaKittiwake (constant constant_pos)
variable {a b c d h s x y z u v L M X Y A B D H : ℤ}
variable {t i j k n N K q r : ℕ}

lemma evaluation (w : Contact c d h s x y a z u v)
    (l : 4*|d| ≤ x) (q : 0 < y) (e : 3 ≤ a) :
    |h| *x^2 ≤ 16*max a x*|c|^2 := by
  have m := w.modified l q.le
  have cp := abs_pos.mpr w.left
  have dp := abs_pos.mpr w.right
  have hp := abs_pos.mpr w.quad
  have xp : 0 < x := by omega
  have ap : 0 < a := by omega
  by_cases u₀ : |h| *x ≤ 16*|c|^2
  · calc
      _ = (|h| *x)*x := by ring
      _ ≤ (16*|c|^2)*max a x := by gcongr;exact le_max_right _ _
      _ = _ := by ring
  have u₁ : 8*|c| *|d| ≤ |h| *y := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*|c| by positivity)
    linarith only [mul_le_mul_of_nonneg_left m hp.le,
      mul_le_mul_of_nonneg_right (le_of_not_ge u₀) dp.le]
  have u₂ : |h| *y^2 ≤ 4*a*|d|^2 := by
    linarith only [w.coarse ap.le q.le,mul_le_mul_of_nonneg_right u₁ q.le,
      mul_le_mul_of_nonneg_right e (sq_nonneg |d|)]
  apply le_of_mul_le_mul_left _ (show 0 < |d|^2 by positivity)
  calc
    _ = |h| *(|d| *x)^2 := by ring
    _ ≤ |h| *(2*|c| *y)^2 := by gcongr
    _ = 4*|c|^2*(|h| *y^2) := by ring
    _ ≤ 4*|c|^2*(4*max a x*|d|^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact u₂.trans (by gcongr;exact le_max_left _ _)
    _ = _ := by ring

#print axioms evaluation
end
end SigmaShearwater

/-! Compare the evaluated inequality with a power saving in the cofactor. -/

namespace SigmaShearwater
noncomputable section
open Finset Filter Polynomial
open scoped Classical
open SigmaHazel (Contact)
open SigmaKittiwake (constant constant_pos)
variable {a b c d h s x y z u v L M X Y A B D H : ℤ}
variable {t i j k n N K q r : ℕ}

lemma tuned (p : 0 < x) (g : M≤ x)
    (l : 0 < k) (r : a^k*M ≤ (x^2)^k) :
    (max a x)^k*M ≤ (x^2)^k := by
  rcases le_total a x with z|z
  · rw [max_eq_right z,sq x,mul_pow]
    exact mul_le_mul_of_nonneg_left (g.trans (le_self_pow₀ (by omega : 1 ≤ x) l.ne')) (by positivity)
  · rw [max_eq_left z];exact r

lemma pressure {C : ℤ} (p : 0 < x) (m : 0 ≤ M) (u : 0 ≤ H)
    (r : A^k*M ≤ (x^2)^k) (h : H*x^2 ≤ 16*A*C^2) :
    H^k*M ≤ (16*C^2)^k := by
  apply le_of_mul_le_mul_right _ (show 0 < (x^2)^k by positivity)
  calc
    _ = (H*x^2)^k*M := by rw [mul_pow];ring
    _ ≤ (16*A*C^2)^k*M := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) m
    _ = (16*C^2)^k*(A^k*M) := by rw [mul_pow,mul_pow,mul_pow];ring
    _ ≤ (16*C^2)^k*(x^2)^k := mul_le_mul_of_nonneg_left r (by positivity)

lemma tension (p : 0 < x) (q : 0 < H) (m : 0 < M)
    (v : H*x^2=L) (a : H^k*M ≤ (16*x^2)^k)
    (b : x^(4*(4*k)) ≤ constant^(4*k)*L^(4*k+1)) :
    M^4 ≤ (16*constant)^(4*k)*L := by
  have r : (x^2)^(4*k) ≤ constant^(4*k)*H^(4*k)*L := by
    apply le_of_mul_le_mul_right _ (show 0 < (x^2)^(4*k) by positivity)
    rw [←mul_pow,show x^2*x^2=x^4 by ring,←pow_mul]
    rw [pow_succ,←v,mul_pow] at b
    rw [←v]
    exact b.trans (le_of_eq (by ring))
  apply le_of_mul_le_mul_left _ (show 0 < H^(4*k) by positivity)
  calc
    _ = (H^k*M)^4 := by rw [mul_pow,←pow_mul,Nat.mul_comm k 4]
    _ ≤ ((16*x^2)^k)^4 := pow_le_pow_left₀ (by positivity) a _
    _ = 16^(4*k)*(x^2)^(4*k) := by rw [←pow_mul,Nat.mul_comm k 4,mul_pow]
    _ ≤ 16^(4*k)*(constant^(4*k)*H^(4*k)*L) :=
      mul_le_mul_of_nonneg_left r (by positivity)
    _ = _ := by rw [mul_pow];ring

#print axioms tuned
#print axioms pressure
#print axioms tension
end
end SigmaShearwater

/-! A long quartic path with uniformly small cofactors forces an upper bound on the size parameter. -/

namespace SigmaShearwater
noncomputable section
open Finset Filter
open SigmaPetrel (Path Point C)
open SigmaFern (h height)
open SigmaGannet (edge)
open scoped Classical
open SigmaHazel (Contact)
open SigmaKittiwake (constant constant_pos)
variable {a b c d h₀ s x y z u v L M Y A B D H : ℤ}
variable {t i j k n N K q r : ℕ}
variable {X : ℕ → Point L t}

theorem forced (g : Path X (14400*k+1)) (q : 0 < k) (p : 0 < N) (z : L≠0)
    (s : 16*L.natAbs ≤ N^2) (low : ∀ i ≤ 14400*k+1,N < (X i).site.q)
    (u : ∀ i ≤ 14400*k,(X i).site.a^k*N ≤ ((X i).site.q^2)^k) :
    N^4 ≤ (16*constant.natAbs)^(4*k)*L.natAbs := by
  obtain ⟨i,_,j,b⟩ := SigmaKittiwake.fourth (X:=X) (k:=4*k) (by rwa [←mul_assoc]) (by omega)
  obtain ⟨⟨_,w⟩,_⟩ := edge g (i:=i) (by omega)
  have v : 4*(C (X (i+1))).natAbs ≤ N := SigmaHazel.tiny s z (height (X (i+1)).site)
  have l := low i (by omega)
  have r := low (i+1) (by omega)
  have x : 0 < ((X i).site.q:ℤ) := by omega
  have e := evaluation w (by rw [←Int.natCast_natAbs];omega) (by omega)
    (by exact_mod_cast (X i).site.large)
  have f := tuned (M:=(N:ℤ)) (a:=((X i).site.a:ℤ)) x (by omega) q
    (by exact_mod_cast u i (by omega))
  have d := pressure x (by omega : (0:ℤ) ≤ N) (abs_nonneg _) f e
  have hh : |h (X i).site| *|C (X i)|^2=|L| := by
    rw [←abs_pow,←abs_mul,C,height]
  have o := tension (abs_pos.mpr w.left) (abs_pos.mpr w.quad) (by omega : (0:ℤ) < N) hh d b
  rw [←abs_of_pos constant_pos,←Int.natCast_natAbs,←Int.natCast_natAbs] at o
  exact_mod_cast o

#print axioms forced
end
end SigmaShearwater

/-! Obtain integral sites from rows with a power saving compared with the square of the prime. -/

namespace SigmaShearwater
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Realized IntegralRow IntegralPath adjust within initial keep)
open SigmaLattice (IntegralAt)
open SigmaQuartic (Quartic)
open SigmaHazel (leading tiny prime_unit quartic)
open SigmaPetrel (Point)
open SigmaKittiwake (constant)
variable {f g : Frame} {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

def Fits (k N : ℕ) (f : Frame) (S : Finset ℕ) : Prop :=
  ∀ t∈S,∃ q a : ℕ,Row N q a ∧ Record f t q a ∧ a^k*N ≤ (q^2)^k ∧ q%3=2 ∧ a%3=1

lemma Fits.adjusted {b c : ℕ} (w : Fits k N f S) (u : ∀ t∈T,b+c*t∈S) :
    Fits k N (adjust b c f) T := by
  intro t e
  obtain ⟨q,a,r,⟨g,h⟩,l⟩ := w _ (u t e)
  refine ⟨q,a,r,?_,l⟩
  simp only [Record,adjust,SigmaIntegralPaths.within_eval,g,h,and_self]

lemma safe (s : 16*L.natAbs ≤ N^2) (q : N < t) : |L| < (t:ℤ)^2 := by
  rw [←Int.natCast_natAbs]
  exact_mod_cast Nat.lt_of_le_of_lt (by omega : L.natAbs≤ N^2)
    (Nat.pow_lt_pow_left q (by decide : (2:ℕ)≠0))

lemma sample (l : L≠0) (s : 16*L.natAbs ≤ N^2) (e : 2 ≤ N) (u : Fits k N f T)
    (p : Quartic f) (r : ∃ F G,IntegralRow f L F G)
    (m : t∈T) : ∃ x : Point L t,x.F=f ∧ N< x.site.q ∧ x.site.a^k*N ≤ (x.site.q^2)^k := by
  obtain ⟨F,G,d⟩ := r
  obtain ⟨q,a,h,j,b,y⟩ := u _ m
  have n := leading d.base (by rw [p.linear];decide)
  exact ⟨⟨f,⟨F,G,q,a,Nat.lt_of_le_of_lt e h.lowA,h.primeQ.ne_zero,
    prime_unit (tiny s l d.product) h.primeQ h.lowQ n,p,d,j⟩,y,
    h.primeA,h.primeQ,safe s h.lowA,safe s h.lowQ⟩,rfl,h.lowQ,b⟩

#print axioms Fits
#print axioms Fits.adjusted
#print axioms safe
#print axioms sample
end
end SigmaShearwater

/-! The coefficient bound excludes even one integral sample once the size parameter exceeds a fixed threshold. -/

namespace SigmaShearwater
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Realized IntegralRow IntegralPath adjust within initial keep)
open SigmaLattice (IntegralAt)
open SigmaQuartic (Quartic)
open SigmaHazel (leading tiny prime_unit quartic)
open SigmaPetrel (Point)
open SigmaKittiwake (constant)
variable {f g : Frame} {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

def threshold (k : ℕ) := (16*constant.natAbs)^(4*k)

lemma contradicts (n : 0 < N) (u : threshold k < N) (s : 16*L.natAbs ≤ N^2)
    (w : N^4 ≤ threshold k*L.natAbs) : False := by
  have a : N^4 ≤ N*N^2 := w.trans (Nat.mul_le_mul u.le (by omega))
  rw [←pow_succ'] at a
  have h : 1 < N := by
    have l : 0 < threshold k := by
      unfold threshold
      have v := SigmaKittiwake.constant_pos
      have : 0 < constant.natAbs := by omega
      positivity
    omega
  exact (Nat.pow_lt_pow_right h (by decide : 2+1<4)).not_ge a

lemma impossible (l : L≠0) (s : 16*L.natAbs ≤ N^2) (n : 2 ≤ N)
    (q : 0 < k) (u : threshold k < N) (w : Family 4 K Z)
    (a : IntegralPath K Z L) (e : 14400*k+1 ≤ K)
    (r : ∀ i≤14400*k+1,Fits k N (Z i) T) (m : t∈T) : False := by
  have c (i : ℕ) : ∃ x : Point L t,x.F=Z (min i (14400*k+1)) ∧
      N< x.site.q ∧ x.site.a^k*N ≤ (x.site.q^2)^k :=
    sample l s n (r _ (min_le_right _ _)) (quartic w (by omega)) (a _ (by omega)) m
  choose X f p d using c
  have b (i : ℕ) (v : i≤14400*k+1) : (X i).F=Z i := by
    simpa only [min_eq_left v] using f i
  have j : SigmaPetrel.Path X (14400*k+1) := by
    intro i z
    rw [b i (by omega),b (i+1) (by omega)]
    exact w.step i (by omega)
  exact contradicts (by omega) u s (forced j q (by omega) l s (fun i _ => p i) (fun i _ => d i))

#print axioms threshold
#print axioms contradicts
#print axioms impossible
end
end SigmaShearwater

/-! Apply the obstruction after restricting to an arithmetic progression with integral coefficients. -/

namespace SigmaShearwater
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Realized IntegralRow IntegralPath adjust within initial keep)
open SigmaLattice (IntegralAt)
open SigmaQuartic (Quartic)
open SigmaHazel (leading tiny prime_unit quartic)
open SigmaPetrel (Point)
open SigmaKittiwake (constant)
variable {f g : Frame} {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma transfer {b c : ℕ} (w : Family 4 K Z) (e : 14400*k+1 ≤ K)
    (a : Realized N K Z S) (r : ∀ i≤14400*k+1,Fits k N (Z i) S)
    (h : SigmaIntegralPaths.Kept (start (Z 0)) S T b c)
    (p : 16≤ T.card) (n : 2≤ N) (l : 256*SigmaLattice.cost 4^2≤ N)
    (u : N^7< T.card^8) (q : 0 < k) (v : threshold k < N) : False := by
  obtain ⟨F,g⟩ := h.integral
  have m : Models F (within (start (Z 0)) b c) := g
  have y := m.degree
  rw [SigmaIntegralPaths.within_deg _ _ h.pos,w.degree_start] at y
  have j : SigmaLattice.RangeBound F T 1 (N^5) := by
    intro i t
    obtain ⟨_,x,f,d⟩ := SigmaIntegralPaths.initial a (h.from_set i t)
    have z : (within (start (Z 0)) b c).eval (i:ℚ)=((x:ℤ):ℚ) := by
      rw [SigmaIntegralPaths.within_eval,f,Int.cast_natCast]
    rw [m.one.eval z,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,one_mul,one_mul]
    exact d
  have o := SigmaLattice.volume y p j
  rw [one_mul] at o
  have z : F.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr
    (by intro x;rw [x,natDegree_zero] at y;omega)
  obtain ⟨t,mt⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact impossible z (SigmaHazel.room (by omega) l u o) n q v (SigmaHazel.shifted w h.pos)
    (SigmaIntegralPaths.integral_path w a (by omega) h m.lc) e
    (fun i v => (r i v).adjusted h.from_set) mt

#print axioms transfer
end
end SigmaShearwater

/-! A uniform saving in the count of samples on long quartic paths with a power saving in each cofactor. -/

namespace SigmaShearwater
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Realized IntegralRow IntegralPath adjust within initial keep)
open SigmaLattice (IntegralAt)
open SigmaQuartic (Quartic)
open SigmaHazel (leading tiny prime_unit quartic)
open SigmaPetrel (Point)
open SigmaKittiwake (constant)
variable {f g : Frame} {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

theorem sparse (k : ℕ) (q : 0 < k) :
    ∀ᶠ N : ℕ in atTop,∀ K : ℕ,14400*k+1 ≤ K → ∀ Z,Family 4 K Z →
      ∀ S : Finset ℕ,Realized N K Z S → (∀ i≤14400*k+1,Fits k N (Z i) S) →
      S.card^12 ≤ N^11 := by
  filter_upwards [keep 4 (4*6) (by decide) (by decide),eventually_gt_atTop (threshold k),
    eventually_ge_atTop (256*SigmaLattice.cost 4^2),eventually_ge_atTop (16^8),
    eventually_ge_atTop (4^12),eventually_ge_atTop 2] with N d p l f j n
  intro K e Z w S a r
  by_contra! high
  have t : 4 < S.card := by
    by_contra! g
    exact high.not_ge ((Nat.pow_le_pow_left g _).trans
      (j.trans (Nat.le_self_pow (by decide) _)))
  have v (t) (m : t∈S) : t≤ N^2 ∧ IntegralAt (start (Z 0)) t := by
    obtain ⟨b,x,g,_⟩ := initial a m
    exact ⟨b,x,by simpa using g⟩
  obtain ⟨T,y,z,g,o⟩ := d _ w.degree_start S t v
  have t₁ := (SigmaHazel.retained (by decide : 6 ≤ (6:ℕ)) (by omega) high o).2
  have j₀ : 16≤ T.card := (Nat.pow_le_pow_iff_left (by decide : (8:ℕ)≠0)).mp
    (f.trans ((Nat.le_self_pow (by decide) _).trans t₁.le))
  exact transfer w e a r g j₀ n l t₁ q p

#print axioms sparse
end
end SigmaShearwater
