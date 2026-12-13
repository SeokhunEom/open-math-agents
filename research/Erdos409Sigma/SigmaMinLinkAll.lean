import SigmaStretchMinAll
import SigmaCurveAll

/-! Clear denominators in both variables of a rational plane equation. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

abbrev Surface := Polynomial (ℚ[X])

lemma clear_two (P : Surface) : ∃ l : ℕ, 0 < l ∧ ∃ Q : Plane,
    Q.map SigmaCurve.upZ=C (C (l:ℚ))*P := by
  induction P using Polynomial.induction_on' with
  | add f g u v =>
    obtain ⟨r,p,R,h⟩ := u
    obtain ⟨s,t,S,l⟩ := v
    refine ⟨r*s,Nat.mul_pos p t,C (C (s:ℤ))*R+C (C (r:ℤ))*S,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,h,l,Polynomial.map_C,
      Polynomial.map_C]
    have a (n : ℕ) : SigmaCurve.upZ (C (n:ℤ))=C (n:ℚ) := by simp [SigmaCurve.upZ]
    rw [a,a,Nat.cast_mul,map_mul,map_mul]
    ring
  | monomial n c =>
    obtain ⟨d,h,Q,w⟩ := SigmaCurve.clear c
    refine ⟨d,h,C Q*X^n,?_⟩
    rw [Polynomial.map_mul,Polynomial.map_C,w,Polynomial.map_pow,Polynomial.map_X,
      ←C_mul_X_pow_eq_monomial,map_mul,mul_assoc]

def scan (P : Surface) (x y : ℕ) :=
  (P.map (evalRingHom (x:ℚ))).eval (y:ℚ)

lemma scan_up (Q : Plane) (x y : ℕ) :
    scan (Q.map SigmaCurve.upZ) x y =
    (((Q.map (evalRingHom (x:ℤ))).eval (y:ℤ):ℤ):ℚ) := by
  have r : (evalRingHom (x:ℚ)).comp SigmaCurve.upZ =
      (Int.castRingHom ℚ).comp (evalRingHom (x:ℤ)) := by
    apply RingHom.ext
    intro p
    change (SigmaCurve.upZ p).eval (x:ℚ)=((p.eval (x:ℤ):ℤ):ℚ)
    simp [SigmaCurve.upZ]
  rw [scan,Polynomial.map_map,r,←Polynomial.map_map]
  simp

lemma integral (P : Surface) : ∃ Q : Plane,
    P ≠ 0 → Q ≠ 0 ∧ ∀ x y : ℕ, scan P x y=0 → zeroAt Q x y := by
  obtain ⟨d,v,Q,u⟩ := clear_two P
  refine ⟨Q,fun g => ⟨?_,?_⟩⟩
  · intro h
    rw [h,Polynomial.map_zero] at u
    exact (mul_ne_zero (C_ne_zero.mpr (C_ne_zero.mpr (by positivity))) g) u.symm
  intro x y h
  unfold zeroAt
  apply Int.cast_injective (α:=ℚ)
  rw [←scan_up,u,scan,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C,
    show (P.map (evalRingHom (x:ℚ))).eval (y:ℚ)=0 from h,mul_zero,Int.cast_zero]

#print axioms clear_two
#print axioms scan_up
#print axioms integral
end
end SigmaMinLink

/-! Substitute polynomial parametrizations of the small coordinates. A nonzero specialized equation in the state remains nonzero in the larger prime. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

def mon {R : Type} [CommRing R] (e : Bool) (x : R) : R[X] :=
  if e then C x*X^2 else C (x^2)*X

def evaluate (e : Bool) (x y : ℕ) := if e then x*y^2 else x^2*y

lemma mon_at (e : Bool) (x y : ℕ) :
    (mon e (X : ℚ[X]) |>.map (evalRingHom (x:ℚ))).eval (y:ℚ)=(evaluate e x y:ℚ) := by
  cases e <;> simp [mon,evaluate]

lemma mon_ne (e : Bool) : mon e (X : ℚ[X])≠C ((mon e (X : ℚ[X])).coeff 0) := by
  have a : 0 < (mon e (X : ℚ[X])).natDegree := by
    cases e <;> simp [mon]
  intro h
  apply a.ne'
  rw [h,natDegree_C]

def base (P : Family (Fin k)) (p : Fin k → ℚ[X]) : Surface :=
  P.map (MvPolynomial.aeval p).toRingHom

lemma base_at (P : Family (Fin k)) (p : Fin k → ℚ[X]) (x : ℕ) :
    (base P p).map (evalRingHom (x:ℚ)) =
      specialize P (fun i => (p i).eval (x:ℚ)) :=
  SigmaUltralog.family_map _ _ _

def projected (P : Family (Fin k)) (p : Fin k → ℚ[X]) (e : Bool) :=
  (base P p).comp (mon e X)

lemma project {P : Family (Fin k)} {p : Fin k → ℚ[X]} {e : Bool} {r : Fin k → ℕ}
    (a : ∀ j, (p j).eval (x:ℚ)=r j)
    (v : cuts P (evaluate e x y:ℚ) (fun j => (r j:ℚ))) :
    projected P p e ≠ 0 ∧ scan (projected P p e) x y=0 := by
  have w := base_at P p x
  simp only [a] at w
  constructor
  · intro h
    rcases comp_eq_zero_iff.mp h with u|u
    · apply v.1
      rw [←w,u,Polynomial.map_zero]
    exact mon_ne e u.2
  rw [scan,projected,map_comp,eval_comp,mon_at,w]
  exact v.2

#print axioms mon_at
#print axioms mon_ne
#print axioms base_at
#print axioms project
end
end SigmaMinLink

/-! For fixed length, composing the allowed links gives only finitely many polynomial lists in the first minimum. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

def lower (q a : ℕ → ℕ) (i : ℕ) := min (q i) (a i)
def higher (q a : ℕ → ℕ) (i : ℕ) := max (q i) (a i)

def iter (E : Finset ℚ[X]) : ℕ → Finset ℚ[X]
  | 0 => {X}
  | i+1 => (E ×ˢ iter E i).image fun v => v.1.comp v.2

def words (k : ℕ) (E : Finset ℚ[X]) :=
  Fintype.piFinset (fun i : Fin k => iter E i)

lemma iterates {s : ℕ → ℕ} (h : ∀ i < k, Link E (s i) (s (i+1))) (u : i ≤ k) :
    Link (iter E i) (s 0) (s i) := by
  induction i with
  | zero => exact ⟨X,mem_singleton_self _,eval_X⟩
  | succ i ih =>
    obtain ⟨p,t,v⟩ := ih (by omega)
    obtain ⟨b,m,d⟩ := h i u
    refine ⟨b.comp p,?_,by rw [eval_comp,v,d]⟩
    rw [iter]
    exact mem_image.mpr ⟨(b,p),mem_product.mpr ⟨m,t⟩,rfl⟩

lemma word {s : ℕ → ℕ} (h : ∀ i < k, Link E (s i) (s (i+1))) :
    ∃ p ∈ words k E, ∀ j : Fin k, (p j).eval (s 0:ℚ)=s j := by
  choose p hp v using fun j : Fin k => iterates h j.isLt.le
  exact ⟨p,Fintype.mem_piFinset.mpr hp,v⟩

lemma initial (q a : ℕ → ℕ) :
    ∃ e, value q a 0=evaluate e (lower q a 0) (higher q a 0) := by
  rcases le_total (q 0) (a 0) with l|l
  · exact ⟨false,by rw [value,evaluate,lower,higher,min_eq_left l,max_eq_right l,mul_comm]; rfl⟩
  exact ⟨true,by rw [value,evaluate,lower,higher,min_eq_right l,max_eq_left l]; rfl⟩

#print axioms iterates
#print axioms word
#print axioms initial
end
end SigmaMinLink

/-! Polynomial links and comparable large bases force the first pair onto a fixed finite family of curves. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

theorem projection (k B : ℕ) (E : Finset ℚ[X]) :
    ∃ F : Finset Plane, ∀ N q a, Box k N q a → Similar B k q a →
      (∀ i < k, Link E (lower q a i) (lower q a (i+1))) → SigmaCurve.marked F (q 0) (a 0) := by
  obtain ⟨G,g⟩ := SigmaStretchMin.equations k B
  choose Q hQ using integral
  let pool := (G ×ˢ words k E) ×ˢ (univ : Finset Bool)
  let f := fun v : (Family (Fin k) × (Fin k → ℚ[X])) × Bool =>
    Q (projected v.1.1 v.1.2 v.2)
  refine ⟨pool.image f,?_⟩
  intro N q a h u links
  obtain ⟨P,hP,v⟩ := g N q a h u
  obtain ⟨p,hp,w⟩ := word links
  obtain ⟨e,l⟩ := initial q a
  rw [l] at v
  have t := project (r:=listMin k q a) w v
  have o := hQ _ t.1
  refine ⟨Q (projected P p e),mem_image.mpr ⟨((P,p),e),?_,rfl⟩,o.1,o.2 _ _ t.2⟩
  exact mem_product.mpr ⟨mem_product.mpr ⟨hP,hp⟩,mem_univ _⟩

#print axioms projection
end
end SigmaMinLink

/-! An integer input of a fixed rational polynomial is at most a constant times any sufficiently large integer output. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

lemma input_bound (p : ℚ[X]) :
    ∃ L : ℕ, 0 < L ∧ ∀ x y : ℕ, L < y → p.eval (x:ℚ)=y → x ≤ L*y := by
  obtain ⟨b,h,Q,e⟩ := SigmaCurve.clear p
  let s := (Q.eval 0).natAbs
  refine ⟨b+s,by omega,?_⟩
  intro x y l v
  have c : Q.eval (x:ℤ)=(b:ℤ)*y := by
    apply Int.cast_injective (α:=ℚ)
    rw [←SigmaCurve.up_eval Q (x:ℤ),e,eval_C_mul,Int.cast_natCast,v,
      Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  have d := sub_dvd_eval_sub (x:ℤ) 0 Q
  rw [sub_zero,c] at d
  have g : s < b*y := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ h)
  have r : s ≤ s*y := Nat.le_mul_of_pos_right _ (by omega)
  unfold s at *
  rw [add_mul]
  have u : (x:ℤ) ≤ (b:ℤ)*y-Q.eval 0 := Int.le_of_dvd (by omega) d
  omega

lemma input_bounds (E : Finset ℚ[X]) :
    ∃ L : ℕ, 0 < L ∧ ∀ x y, L < y → Link E x y → x ≤ L*y := by
  choose l _ h using input_bound
  refine ⟨E.sup l+1,Nat.succ_pos _,?_⟩
  rintro x y u ⟨p,e,r⟩
  have w : l p ≤ E.sup l := le_sup e
  exact (h p x y (by omega) r).trans (Nat.mul_le_mul_right _ (by omega))

def guided (E : Finset ℚ[X]) (k : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ i < k, Link E (s i) (s (i+1)) ∧ Link E (s (i+1)) (s i)

#print axioms input_bound
#print axioms input_bounds
end
end SigmaMinLink

/-! Bounds along the graph transfer to the larger square bases by comparison of the states. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

lemma interval {L : ℕ} {s : ℕ → ℕ} (v : 0 < L)
    (h : ∀ i < k, s i ≤ L*s (i+1) ∧ s (i+1) ≤ L*s i) (u : j ≤ k) :
    s j ≤ L^k*s 0 ∧ s 0 ≤ L^k*s j := by
  have p (i) (w : i ≤ k) : s i ≤ L^i*s 0 ∧ s 0 ≤ L^i*s i := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨a,b⟩ := h i w
      obtain ⟨t,r⟩ := ih (by omega)
      constructor
      · refine (b.trans (Nat.mul_le_mul_left _ t)).trans_eq ?_
        ring
      refine (r.trans (Nat.mul_le_mul_left _ a)).trans_eq ?_
      ring
  have t := Nat.pow_le_pow_right v u
  exact ⟨(p j u).1.trans (Nat.mul_le_mul_right _ t),
    (p j u).2.trans (Nat.mul_le_mul_right _ t)⟩

lemma parallel (g : Box k N q a)
    (h : ∀ i ≤ k, ∀ j ≤ k, lower q a j ≤ B*lower q a i) :
    Similar ((1+9^k)*B) k q a := by
  intro i l j v r f
  have u := h i l.le j v.le
  rw [lower,lower,min_eq_right r.le,min_eq_right f.le] at u
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ (g.prime i l.le).2.1.pos
  calc
    _ ≤ (1+9^k)*value q a j := g.coarse l.le v.le
    _ ≤ (1+9^k)*(B*a i*q j^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u)
    _ = a i*(((1+9^k)*B)*q j^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2≠0) _))

lemma comparable (E : Finset ℚ[X]) (k : ℕ) :
    ∃ T B : ℕ, ∀ N ≥ T, ∀ q a, Box k N q a → guided E k (lower q a) → Similar B k q a := by
  obtain ⟨L,v,h⟩ := input_bounds E
  refine ⟨L,(1+9^k)*(L^k*L^k),?_⟩
  intro N l q a g p
  have f (i) (u : i ≤ k) : L < lower q a i :=
    lt_min (l.trans_lt (g.size i u).1) (l.trans_lt (g.size i u).2.1)
  have w (i) (u : i < k) : lower q a i ≤ L*lower q a (i+1) ∧
      lower q a (i+1) ≤ L*lower q a i :=
    ⟨h _ _ (f _ u) (p i u).1,h _ _ (f _ u.le) (p i u).2⟩
  apply parallel g
  intro i u j t
  rw [mul_assoc]
  exact (interval v w t).1.trans (Nat.mul_le_mul_left _ (interval v w u).2)

#print axioms interval
#print axioms parallel
#print axioms comparable
end
end SigmaMinLink

/-! Adjacency under a fixed finite family of plane curves has bounded valency away from a bounded exceptional set of inputs. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

def relation (F : Finset Plane) (x y : ℕ) :=
  ∃ P∈F, P≠0 ∧ zeroAt P x y

def follows (F : Finset Plane) (k : ℕ) (s : ℕ → ℕ) :=
  ∀ i < k, relation F (s i) (s (i+1)) ∧ relation F (s (i+1)) (s i)

lemma orient {P : Plane} (p : P∈F) (g : P≠0)
    (m : P.evalEval (x:ℤ) (y:ℤ)=0) :
    relation (SigmaCurve.ordered F) x y ∧ relation (SigmaCurve.ordered F) y x := by
  refine ⟨⟨P,mem_union_left _ p,g,?_⟩,
    ⟨Bivariate.swap P,mem_union_right _ (mem_image_of_mem _ p),?_,SigmaCurve.flipped m⟩⟩
  · rwa [zeroAt,map_evalRingHom_eval]
  intro h
  exact g (Bivariate.swap.injective (h.trans (map_zero _).symm))

def adjacent (F : Finset Plane) (x : ℕ) :=
  F.biUnion fun P => (SigmaCurve.fiber P x).roots.toFinset.image Int.toNat

def valency (F : Finset Plane) := ∑ P ∈ F, P.natDegree

lemma adjacent_count (F : Finset Plane) (x : ℕ) : (adjacent F x).card ≤ valency F := by
  apply card_biUnion_le.trans
  exact sum_le_sum fun _ _ => card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))

lemma proper (F : Finset Plane) :
    ∃ T : ℕ, ∀ x ≥ T, ∀ y, relation F x y → y ∈ adjacent F x := by
  have a : ∀ᶠ x : ℕ in atTop, ∀ P : F, P.val≠0 → SigmaCurve.fiber P.val x ≠ 0 := by
    apply eventually_all.mpr
    intro P
    by_cases h : P.val=0
    · exact .of_forall fun _ t => (t h).elim
    exact (SigmaCurve.fibers h).mono fun _ u _ => u
  obtain ⟨T,h⟩ := eventually_atTop.mp a
  refine ⟨T,?_⟩
  rintro x l y ⟨P,p,n,v⟩
  refine mem_biUnion.mpr ⟨P,p,mem_image.mpr ⟨(y:ℤ),?_,by simp⟩⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots (h _ l ⟨P,p⟩ n)).mpr v)

#print axioms orient
#print axioms adjacent_count
#print axioms proper
end
end SigmaMinLink

/-! In a chain with such transitions, any one fixed minimum allows boundedly many full minimum lists. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

def ball (F : Finset Plane) (x : ℕ) : ℕ → Finset ℕ
  | 0 => {x}
  | i+1 => ball F x i ∪ (ball F x i).biUnion (adjacent F)

lemma ball_count (F : Finset Plane) (x k : ℕ) :
    (ball F x k).card ≤ (1+valency F)^k := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    rw [ball]
    refine (card_union_le _ _).trans ?_
    have t : ((ball F x k).biUnion (adjacent F)).card ≤ (ball F x k).card*valency F := by
      refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => valency F)
        (fun _ _ => adjacent_count _ _)).trans_eq ?_)
      simp
    rw [pow_succ,mul_add,mul_one]
    exact Nat.add_le_add ih (t.trans (Nat.mul_le_mul_right _ ih))

lemma nearby {s : ℕ → ℕ} (h : ∀ n < k, s (n+1) ∈ adjacent F (s n) ∧
    s n ∈ adjacent F (s (n+1))) (u : i ≤ k) (v : j ≤ k)
    (l : i ≤ j+d) (r : j ≤ i+d) : s j ∈ ball F (s i) d := by
  induction d generalizing j with
  | zero =>
    have := show j=i by omega
    simp [ball,this]
  | succ d ih =>
    rw [ball]
    rcases lt_trichotomy i j with w|w|w
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨s j,ih (by omega) (by omega) (by omega),(h j v).1⟩)
    · exact mem_union_left _ (ih v (by omega) (by omega))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨s (j+1),ih (by omega) (by omega) (by omega),(h j (by omega)).2⟩)

def walks (F : Finset Plane) (x k : ℕ) :=
  Fintype.piFinset (fun _ : Fin k => ball F x k)

lemma walks_count (F : Finset Plane) (x k : ℕ) :
    (walks F x k).card ≤ ((1+valency F)^k)^k := by
  simpa [walks,Fintype.card_piFinset] using Nat.pow_le_pow_left (ball_count F x k) k

#print axioms ball_count
#print axioms nearby
#print axioms walks_count
end
end SigmaMinLink

/-! Fixing the minimum at any one position gives a bounded list of first pairs for a linked segment. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}

lemma walking (F : Finset Plane) :
    ∃ T : ℕ, ∀ k N, T ≤ N → ∀ q a, Box k N q a → follows F k (lower q a) →
      ∀ i ≤ k, listMin k q a ∈ walks F (lower q a i) k := by
  obtain ⟨T,f⟩ := proper F
  refine ⟨T,?_⟩
  intro k N t q a g m i r
  have e (j) (b : j ≤ k) : T ≤ lower q a j :=
    le_min (t.trans (g.size j b).1.le) (t.trans (g.size j b).2.1.le)
  have h (n) (v : n < k) : lower q a (n+1) ∈ adjacent F (lower q a n) ∧
      lower q a n ∈ adjacent F (lower q a (n+1)) :=
    ⟨f _ (e n v.le) _ (m n v).1,f _ (e (n+1) v) _ (m n v).2⟩
  apply Fintype.mem_piFinset.mpr
  intro j
  exact nearby (d:=k) h r j.isLt.le (by omega) (by omega)

def decode (x : ℕ) : ℕ × ℕ :=
  if h : ∃ q a : ℕ, q.Prime ∧ a.Prime ∧ a*q^2=x
  then (h.choose,h.choose_spec.choose) else (0,0)

lemma decode_eq (p : x.Prime) (r : y.Prime) : decode (y*x^2)=(x,y) := by
  unfold decode
  split
  · rename_i h
    obtain ⟨a,b,c⟩ := h.choose_spec.choose_spec
    obtain ⟨e,l⟩ := SigmaStretchMin.identify a p r c
    exact Prod.ext e l
  rename_i h
  exact (h ⟨x,y,p,r,rfl⟩).elim

theorem one_minimum (F : Finset Plane) (k : ℕ) :
    ∃ T C : ℕ, ∀ x : ℕ, ∃ S : Finset (ℕ × ℕ), S.card ≤ C ∧
      ∀ N ≥ T, ∀ q a, Box k N q a → follows F k (lower q a) →
      (∃ i ≤ k, lower q a i=x) → (q 0,a 0) ∈ S := by
  obtain ⟨T,h⟩ := walking F
  obtain ⟨C,v⟩ := SigmaStretchMin.seeds k
  choose S p r using v
  refine ⟨T,((1+valency F)^k)^k*C,fun x =>
    ⟨((walks F x k).biUnion S).image decode,card_image_le.trans (card_biUnion_le.trans ?_),?_⟩⟩
  · calc
      _ ≤ ∑ _p ∈ walks F x k, C := sum_le_sum fun z _ => p z
      _ = (walks F x k).card*C := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (walks_count F x k)
  rintro N b q a g f ⟨i,l,rfl⟩
  obtain ⟨u,w,_⟩ := g.prime 0 (Nat.zero_le k)
  exact mem_image.mpr ⟨value q a 0,mem_biUnion.mpr
    ⟨_,h k N b q a g f i l,r _ N q a g rfl⟩,decode_eq u w⟩

#print axioms walking
#print axioms decode_eq
#print axioms one_minimum
end
end SigmaMinLink

/-! An exceptional adjacent pair in either direction can be charged to its first entry. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}
variable {U V S : Finset (ℕ × ℕ)}

lemma covered (p : SigmaCurve.Provides F B U) (g : Box k N q a)
    (b : 0 < B) (u : B ≤ N) (v : N ≤ B^25) (h : i ≤ k) (l : j ≤ k)
    (r : relation F (lower q a i) (lower q a j)) :
    Link (SigmaCurve.atlas F) (lower q a i) (lower q a j) ∨
      lower q a i ∈ U.image Prod.fst := by
  obtain ⟨P,a',e,d⟩ := r
  have f (t) (w : t ≤ k) : SigmaCurve.Fits B (q t) (a t) :=
    SigmaCurve.fits b u v (g.size t w).1 (g.size t w).2.1 (g.size t w).2.2
  have x : lower q a j ≤ B^75 := (f j l).small.trans (Nat.pow_le_pow_right b (by decide))
  exact (p P a' e _ _ (f _ h).lo (f _ h).small x d).imp_right
    (fun t => mem_image.mpr ⟨_,t,rfl⟩)

lemma guided_or (p : SigmaCurve.Provides F B U) (g : Box k N q a)
    (b : 0 < B) (u : B ≤ N) (v : N ≤ B^25) (f : follows F k (lower q a)) :
    guided (SigmaCurve.atlas F) k (lower q a) ∨ ∃ i ≤ k, lower q a i ∈ U.image Prod.fst := by
  by_cases h : ∃ i ≤ k, lower q a i ∈ U.image Prod.fst
  · exact .inr h
  left
  intro i l
  exact ⟨(covered p g b u v l.le l (f i l).1).resolve_right fun z => h ⟨i,l.le,z⟩,
    (covered p g b u v l l.le (f i l).2).resolve_right fun z => h ⟨i+1,l,z⟩⟩

def Split (F G : Finset Plane) (k N : ℕ) (V : Finset (ℕ × ℕ)) : Prop :=
  ∀ q a, Box k N q a → follows F k (lower q a) →
    SigmaCurve.marked G (q 0) (a 0) ∨ (q 0,a 0) ∈ V

#print axioms covered
#print axioms guided_or
end
end SigmaMinLink

/-! Only a sublinear list of initial pairs of linked segments needs to be discarded before applying a fixed plane equation. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}
variable {U V S : Finset (ℕ × ℕ)}

theorem split_scaled (F : Finset Plane) (k : ℕ) :
    ∃ (G : Finset Plane) (D : ℕ), ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, B ≤ N → N ≤ B^25 →
      ∃ V : Finset (ℕ × ℕ), V.card ≤ D*B^22 ∧ Split F G k N V := by
  obtain ⟨M,A,l⟩ := comparable (SigmaCurve.atlas F) k
  obtain ⟨G,b⟩ := projection k A (SigmaCurve.atlas F)
  obtain ⟨T,C,f⟩ := one_minimum F k
  choose S sc sm using f
  obtain ⟨D,p⟩ := SigmaCurve.covers_all F
  refine ⟨G,D*C,?_⟩
  filter_upwards [p,eventually_ge_atTop M,eventually_ge_atTop T,eventually_gt_atTop 0]
    with B e m t u
  obtain ⟨U,v,w⟩ := e
  intro N a' z
  refine ⟨(U.image Prod.fst).biUnion S,card_biUnion_le.trans ?_,?_⟩
  · calc
      _ ≤ ∑ _x ∈ U.image Prod.fst, C := sum_le_sum fun x _ => sc x
      _ = (U.image Prod.fst).card*C := by simp
      _ ≤ D*B^22*C := Nat.mul_le_mul_right _ (card_image_le.trans v)
      _ = _ := by ring
  intro q a g h
  rcases guided_or (U:=U) w g u a' z h with r|⟨i,h',e'⟩
  · exact Or.inl (b N q a g (l N (m.trans a') q a g r) fun j s => (r j s).1)
  exact Or.inr (mem_biUnion.mpr ⟨_,e',sm _ N (t.trans a') q a g h ⟨i,h',rfl⟩⟩)

theorem split_pairs (F : Finset Plane) (k : ℕ) :
    ∃ (G : Finset Plane) (D : ℕ), ∀ᶠ N : ℕ in atTop, ∃ V : Finset (ℕ × ℕ),
      V.card^12 ≤ D*N^11 ∧ Split F G k N V := by
  obtain ⟨G,D,h⟩ := split_scaled F k
  obtain ⟨M,v⟩ := eventually_atTop.mp h
  refine ⟨G,D^12,?_⟩
  filter_upwards [eventually_ge_atTop ((M+2^24)^24)] with N w
  let B := Nat.nthRoot 24 N
  have b : M+2^24 ≤ B := (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr w
  obtain ⟨x,y⟩ := SigmaCurve.choose_scale (B:=B) (by omega) rfl
  obtain ⟨I,d,a⟩ := v B (by omega) N ((Nat.le_self_pow (by decide) _).trans x) y
  exact ⟨I,SigmaCurve.power_bound d x,a⟩

#print axioms split_scaled
#print axioms split_pairs
end
end SigmaMinLink

/-! Use overlapping windows to transfer the union of curve sites and exceptional pairs back to the original segment. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}
variable {U V S : Finset (ℕ × ℕ)}

variable {G : Finset Plane}

def Sites (F : Finset Plane) (k N : ℕ) (U : Finset (ℕ × ℕ)) :=
  ∀ q a, Box k N q a → follows F k (lower q a) → ∃ j < k, (q j,a j) ∈ U

lemma shift (h : Box k N q a) (f : follows F k (lower q a)) (b : i+d ≤ k)
    (w : 200 ≤ d) :
    Box d N (fun n => q (i+n)) (fun n => a (i+n)) ∧
    follows F d (fun n => lower q a (i+n)) := by
  exact ⟨⟨h.scale,w,fun n t => h.prime (i+n) (by omega),
    fun n t => h.size (i+n) (by omega),fun n t => h.step (i+n) (by omega)⟩,
    fun n t => f (i+n) (by omega)⟩

lemma sites (v : Split F G 200 N V) (u : SigmaCurve.Sites G N k U) :
    Sites F (k+200) N (V ∪ U) := by
  intro q a h f
  by_cases ex : ∃ i ≤ k, (q i,a i) ∈ V
  · obtain ⟨i,l,p⟩ := ex
    exact ⟨i,by omega,mem_union_left _ p⟩
  have t : SigmaCurve.Window G N k q a := by
    refine ⟨?_,fun i l => h.step i (by omega),?_⟩
    · intro i r
      have p := h.prime i (by omega)
      exact ⟨p.1,p.2.1,h.size i (by omega)⟩
    intro i r
    obtain ⟨g,l⟩ := shift (i:=i) (d:=200) h f (by omega) le_rfl
    exact (v _ _ g l).resolve_right fun p => ex ⟨i,r,p⟩
  obtain ⟨i,b,p⟩ := u q a t
  exact ⟨i,by omega,mem_union_right _ p⟩

lemma merge_cost {A D : ℕ} (r : V.card^12 ≤ A*N^11) (s : U.card^12 ≤ D*N^11) :
    (V ∪ U).card^12 ≤ (2^12*(A+D))*N^11 := by
  have h : (V ∪ U).card ≤ 2*max V.card U.card := (card_union_le _ _).trans (by omega)
  apply (Nat.pow_le_pow_left h 12).trans
  rw [mul_pow,mul_assoc,add_mul]
  apply Nat.mul_le_mul_left
  rcases le_total V.card U.card with l|l
  · rw [max_eq_right l]
    omega
  rw [max_eq_left l]
  omega

theorem linked_sites (F : Finset Plane) :
    ∃ k D : ℕ, 200 ≤ k ∧ ∀ᶠ N : ℕ in atTop, ∃ U : Finset (ℕ × ℕ),
      U.card^12 ≤ D*N^11 ∧ Sites F k N U := by
  obtain ⟨G,A,h⟩ := split_pairs F 200
  obtain ⟨k,D,_,p⟩ := SigmaCurve.curve_sites G
  refine ⟨k+200,2^12*(A+D),by omega,?_⟩
  filter_upwards [h,p] with N a b
  obtain ⟨V,r,v⟩ := a
  obtain ⟨U,s,u⟩ := b
  exact ⟨_,merge_cost r s,sites v u⟩

#print axioms shift
#print axioms sites
#print axioms merge_cost
#print axioms linked_sites
end
end SigmaMinLink

/-! A single sublinear list works for every chain containing a long segment with linked consecutive minima. -/

namespace SigmaMinLink
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators
open SigmaCurve (Plane zeroAt Link)
open SigmaStretchMin (Box value listMin Similar)
open SigmaUltralog (Family cuts hit specialize)

variable {k N B x y z d i j : ℕ} {q a : ℕ → ℕ}
variable {F : Finset Plane} {E : Finset ℚ[X]}
variable {U V S : Finset (ℕ × ℕ)}

def in_segment (F : Finset Plane) (k L : ℕ) (q a : ℕ → ℕ) : Prop :=
  ∃ j : ℕ, j+k ≤ L ∧ ∀ i < k, ∃ P ∈ F, P≠0 ∧
    P.evalEval (lower q a (j+i):ℤ) (lower q a (j+i+1):ℤ)=0

def Hits (F : Finset Plane) (k N : ℕ) (S : Finset (ℤ × ℤ)) :=
  ∀ L : ℕ, ∀ q a : ℕ → ℕ,
    (∀ i ≤ L, (q i).Prime ∧ (a i).Prime ∧ q i≠a i ∧ q i%3=2) →
    (∀ i ≤ L, N < q i ∧ N < a i ∧ a i*q i^2 ≤ N^5) →
    (∀ i < L, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
    in_segment F k L q a →
    ∃ i < L, ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i) ∈ S

lemma to_hits (h : Sites (SigmaCurve.ordered F) k N U) (m : 200 ≤ k) (n : 256 ≤ N) :
    Hits F k N (U.image SigmaCurve.delta) := by
  rintro L q a p t e ⟨j,v,r⟩
  have g : Box k N (fun i => q (j+i)) (fun i => a (j+i)) :=
    ⟨n,m,fun i l => p _ (by omega),fun i l => t _ (by omega),fun i l => e (j+i) (by omega)⟩
  have f : follows (SigmaCurve.ordered F) k (fun i => lower q a (j+i)) := by
    intro i l
    obtain ⟨P,b,w,z⟩ := r i l
    exact orient b w z
  obtain ⟨i,u,w⟩ := h _ _ g f
  have b := p (j+i+1) (by omega)
  exact ⟨j+i,by omega,mem_image.mpr ⟨_,w,SigmaCurve.delta_eq b.1 b.2.1 (e _ (by omega))⟩⟩

theorem linked_hits (F : Finset Plane) :
    ∃ k C T : ℕ, 200 ≤ k ∧ ∀ N ≥ T, ∃ S : Finset (ℤ × ℤ),
      S.card^12 ≤ C*N^11 ∧ S.card^13 ≤ N^12 ∧ Hits F k N S := by
  obtain ⟨k,C,p,h⟩ := linked_sites (SigmaCurve.ordered F)
  obtain ⟨M,w⟩ := eventually_atTop.mp h
  refine ⟨k,C,M+C^13+256,p,fun N l => ?_⟩
  obtain ⟨U,r,v⟩ := w N (by omega)
  have e := (Nat.pow_le_pow_left (show (U.image SigmaCurve.delta).card ≤ U.card
    from card_image_le) 12).trans r
  exact ⟨_,e,SigmaCurve.save e (by omega),to_hits v p (by omega)⟩

#print axioms to_hits
#print axioms linked_hits
end
end SigmaMinLink
