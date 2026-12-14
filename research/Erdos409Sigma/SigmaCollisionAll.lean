import SigmaDebtAll
import SigmaSieveAll

/-! Without parameters, one large simple square divisor contradicts the logarithmic gain estimate on a single unbounded input. -/

namespace SigmaCollision
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin (phi Step)
open SigmaSieve (Row prior val diff marked)
open SigmaUltralog (Family specialize cuts)
open Real (log)

variable {N z r s p q a b c x y k h m u i j w H : ℕ}

def nil (_ : Empty) : ℕ := 1

lemma earlier (X : Fin 1 → ℕ) (j : Fin 1) :
    (fun l => (prior (E:=ℕ) nil X j l : ℚ)) = (fun _ => (1 : ℚ)) := by
  funext l
  cases l with
  | inl a => cases a
  | inr b =>
    have z : ¬b< j := by omega
    simp [prior,z]

theorem excess (P : MvPolynomial (Option Empty) ℤ) (m : ℕ) :
    ∃ D : ℕ, ∀ B≥ D, ∀ x : ℕ,B≤ x → x≤ B^m → ¬ marked P nil B x := by
  by_contra! f
  choose B h x a b g using fun i : ℕ => f (i+1)
  choose R d e using g
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tB : Tendsto B u atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (h i)) tl
  have tx : Tendsto (fun i => (x i:ℚ)) u atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono a tB)
  have hl : Tendsto (fun i => log (B i:ℝ)) u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tB)
  let Y (i : ℕ) (_ : Fin 1) := x i
  let S (i : ℕ) (_ : Fin 1) := R i
  have pv : ∀ i : ℕ, ∀ j,0< nil j := fun _ j => nomatch j
  have bv : ∀ i j,nil j≤ B i^m := fun _ j => nomatch j
  have av (j : Fin 1) (Q : Family (Empty ⊕ Fin 1)) : ∀ᶠ i in u,
      ¬cuts Q (Y i j:ℚ) (fun l => (prior (E:=ℕ) nil (Y i) j l:ℚ)) := by
    let F := specialize Q (fun _ => (1:ℚ))
    obtain ⟨C,v⟩ := F.roots.toFinset.bddAbove
    filter_upwards [tx.eventually (eventually_gt_atTop C)] with i y
    rw [earlier]
    rintro ⟨z,w⟩
    have l : (x i:ℚ)∈F.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots z).mpr w)
    exact y.not_ge (v l)
  have rows : ∀ i j,Row (Y i j) (val P nil (Y i j)) (val (diff P) nil (Y i j)) (S i j) :=
    fun i _ => d i
  have small := SigmaSieve.tiny hl pv bv (fun i _ => b i) rows av
  obtain ⟨i,l,t⟩ := ((small (1/2) (by norm_num)).and (hl.eventually (eventually_gt_atTop 0))).exists
  have v := SigmaSieve.large (by simp : 1=m*Fintype.card Empty+1)
    (show 0< B i by have := h i;omega) (pv i) (bv i) (rows i) (fun _ => e i)
  linarith

#print axioms excess
end
end SigmaCollision

/-! A fixed sextic and an integral certificate for the simplicity of its roots, also excluding zero as a root. -/

namespace SigmaCollision
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin (phi Step)
open SigmaSieve (Row prior val diff marked)
open SigmaUltralog (Family specialize cuts)
open Real (log)

variable {N z r s p q a b c x y k h m u i j w H : ℕ}

def cycl {R : Type} [CommRing R] (t : R) := t^2+t+1

def quartic {R : Type} [CommRing R] (t : R) := (t^2-1)*cycl t-t^2

def P : MvPolynomial (Option Empty) ℤ :=
  let t := MvPolynomial.X (none : Option Empty)
  cycl t*quartic t

lemma evaluate (x : ℕ) :
    val P nil x=cycl (x:ℤ)*quartic (x:ℤ) ∧
    val (diff P) nil x=6*(x:ℤ)^5+10*(x:ℤ)^4+4*(x:ℤ)^3-3*(x:ℤ)^2-6*(x:ℤ)-2 := by
  constructor
  · simp [SigmaSieve.val,P,quartic,cycl,SigmaSieve.arg]
  simp [SigmaSieve.val,diff,P,quartic,cycl,SigmaSieve.arg]
  ring

lemma bezout (x : ℕ) :
    let t : ℤ := x
    (-12606*t^5-21646*t^4-362*t^3+14725*t^2+6664*t-993)*val P nil x +
      (2101*t^5+4308*t^4+796*t^3-3975*t^2-5520*t-2339)*(val (diff P) nil x*t)=993 := by
  rw [(evaluate x).1,(evaluate x).2]
  unfold quartic cycl
  ring

lemma regular (l : 993< p) (v : p.Prime) (d : (p:ℤ)∣val P nil x) :
    p.Coprime ((val (diff P) nil x).natAbs*x) := by
  apply v.coprime_iff_not_dvd.mpr
  intro h
  have e : (p:ℤ)∣val (diff P) nil x*x := by
    rwa [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  have a : (p:ℤ)∣993 := by
    rw [←bezout x]
    exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right e _)
  exact l.not_ge (Nat.le_of_dvd (by decide) (by exact_mod_cast a))

lemma positive (h : 2≤ x) : val P nil x≠0 := by
  rw [(evaluate x).1]
  have m : 2≤(x:ℤ) := by exact_mod_cast h
  apply mul_ne_zero
  · unfold cycl
    positivity
  unfold quartic cycl
  exact ne_of_gt (by nlinarith [show (2:ℤ)≤(x:ℤ)^2 by nlinarith])

#print axioms evaluate
#print axioms bezout
#print axioms regular
#print axioms positive
end
end SigmaCollision

/-! The cyclotomic quadratic and the elimination quartic cannot both have large prime square factors at a small input. -/

namespace SigmaCollision
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin (phi Step)
open SigmaSieve (Row prior val diff marked)
open SigmaUltralog (Family specialize cuts)
open Real (log)

variable {N z r s p q a b c x y k h m u i j w H : ℕ}

lemma marked_product (l : 993< z) (w : 993< s) (t : 2≤ r) (p : z.Prime) (d : s.Prime)
    (f : (z:ℤ)^2∣quartic (r:ℤ)) (g : s^2∣phi r) (v : x*r≤ z*s) :
    marked P nil x r := by
  have y : (s:ℤ)^2∣cycl (r:ℤ) := by
    unfold phi at g
    unfold cycl
    exact_mod_cast g
  have a : (↑(z*s):ℤ)^2∣val P nil r := by
    rw [Nat.cast_mul,mul_pow,(evaluate r).1,mul_comm]
    exact mul_dvd_mul y f
  have b : (↑(z*s):ℤ)∣val P nil r := (dvd_pow_self _ (by decide : 2≠0)).trans a
  rw [Nat.cast_mul] at b
  have c := regular l p ((dvd_mul_right ..).trans b)
  have e := regular w d ((dvd_mul_left ..).trans b)
  refine ⟨z*s,⟨by omega,positive t,?_,?_,c.mul_left e⟩,v⟩
  · intro h
    rw [h,Int.natAbs_zero,zero_mul] at c
    exact (p.coprime_iff_not_dvd.mp c) (dvd_zero _)
  rw [←Nat.cast_pow,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at a
  exact a

def Clear (N : ℕ) :=
  ∀ r z s : ℕ,N< r → r^2≤ N^3 → z.Prime → s.Prime → N< z → N< s →
    (z:ℤ)^2∣quartic (r:ℤ) → ¬s^2∣phi r

theorem collision : ∀ᶠ N : ℕ in atTop,Clear N := by
  obtain ⟨D,g⟩ := excess P 12
  filter_upwards [eventually_ge_atTop 993,eventually_ge_atTop ((D+2)^2)] with N n v
  intro r z s t c a b l w y e
  let B := Nat.nthRoot 2 N
  have h : D+2≤ B := (Nat.le_nthRoot_iff (by decide : 2≠0)).mpr v
  have m : B^2≤ N := Nat.pow_nthRoot_le (Or.inl (by decide : 2≠0))
  have d : N≤ B^4 := by
    have j : B+1≤ B^2 := by nlinarith
    rw [show B^4=(B^2)^2 by rw [←pow_mul]]
    exact (Nat.lt_pow_nthRoot_add_one (by decide : 2≠0) N).le.trans (Nat.pow_le_pow_left j _)
  have r₁ : B≤ r := ((Nat.le_self_pow (by decide : 2≠0) B).trans m).trans t.le
  have r₂ : r≤ B^12 := by
    rw [show B^12=(B^4)^3 by rw [←pow_mul]]
    exact (Nat.le_self_pow (by decide : 2≠0) r).trans (c.trans (Nat.pow_le_pow_left d _))
  have r₃ : B*r≤ z*s := by
    apply le_trans _ (Nat.mul_le_mul l.le w.le)
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [mul_pow,show (N*N)^2=N*N^3 by ring]
    exact Nat.mul_le_mul m c
  exact g B (by omega) r r₁ r₂ (marked_product (by omega) (by omega) (by omega) a b y e r₃)

#print axioms marked_product
#print axioms collision
end
end SigmaCollision

/-! Two successive exact cancellations in the affine step would put the forbidden pair of squares at the middle base. -/

namespace SigmaCollision
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin (phi Step)
open SigmaSieve (Row prior val diff marked)
open SigmaUltralog (Family specialize cuts)
open Real (log)

variable {N z r s p q a b c x y k h m u i j w H : ℕ}

lemma eliminate (w : Step N q a r b) (g : Step N r b z c)
    (m : x∣phi q) (l : x∣z^2) : (x:ℤ)∣quartic (r:ℤ) := by
  have e : (x:ℤ)∣(phi q:ℤ) := by exact_mod_cast m
  have d : (x:ℤ)∣(z:ℤ)^2 := by exact_mod_cast l
  have y : quartic (r:ℤ)=(r:ℤ)^2*(c*(z:ℤ)^2)-cycl (r:ℤ)*((a+1)*(phi q:ℤ)) := by
    have h := g.cast
    have t : (phi r:ℤ)=cycl (r:ℤ) := by simp [phi,cycl]
    rw [t] at h
    unfold quartic
    linear_combination -(r:ℤ)^2*h - cycl (r:ℤ)*w.cast
  rw [y]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right e _) _)

lemma upper (n : 0< N) (l : N^2≤ x) (h : x*y≤ N^5) : y≤ N^3 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos n 2)
  rw [←pow_add]
  exact (Nat.mul_le_mul_right _ l).trans h

lemma exclude (v : Clear N) (w : Step N q a r b) (g : Step N r b z c)
    (t : Step N z c s y) (h : phi q*phi r≤ N^5)
    (d : z^2∣phi q*phi r) : ¬s^2∣phi q*phi r/z^2*phi z := by
  have n := w.src.scale
  have f : z^2∣phi q := (g.unit_b.2.symm.pow_left 2).dvd_of_dvd_mul_right d
  have l : N^2≤ phi q :=
    (Nat.pow_le_pow_left w.src.lq.le 2).trans (by unfold phi;omega)
  have j : r^2≤ N^3 :=
    (by unfold phi;omega : r^2≤ phi r).trans (upper n l h)
  have k := v r z s w.dst.lq j g.dst.qp t.dst.qp g.dst.lq t.dst.lq
    (by exact_mod_cast eliminate w g f (dvd_refl _))
  let m := phi q/z^2
  have eq : phi q=z^2*m := (Nat.mul_div_cancel' f).symm
  have low : N^2≤ phi r :=
    (Nat.pow_le_pow_left w.dst.lq.le 2).trans (by unfold phi;omega)
  have p : m≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos n 4)
    rw [←pow_succ,show N^4=N^2*N^2 by ring]
    rw [eq,mul_right_comm] at h
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left g.dst.lq.le 2) low)).trans h
  have nz : 0< m := Nat.pos_of_mul_pos_left (show 0< z^2*m by rw [←eq];exact Nat.succ_pos _)
  have a : s.Coprime m :=
    t.dst.qp.coprime_iff_not_dvd.mpr (fun i => t.dst.lq.not_ge ((Nat.le_of_dvd nz i).trans p))
  intro e
  rw [eq,mul_assoc,Nat.mul_div_cancel_left _ (pow_pos g.dst.qp.pos 2)] at e
  exact k ((a.pow_left 2).dvd_of_dvd_mul_left
    ((t.unit_b.2.symm.pow_left 2).dvd_of_dvd_mul_right e))

#print axioms eliminate
#print axioms exclude
end
end SigmaCollision

/-! Two affine sieves suffice. The second one has no surviving square divisor of the new slope. -/

namespace SigmaCollision
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin (phi Step)
open SigmaSieve (Row prior val diff marked)
open SigmaUltralog (Family specialize cuts)
open Real (log)
open SigmaDebt (Window Chain Sparse value tail keep keep_iff forced residue)
open SigmaThreeMin (env env_one)

variable {N z r s p q a b c x y k h m u i j w H : ℕ}
variable {Q A : ℕ → ℕ → ℕ} {B : ℕ → ℕ} {T S : Finset ℕ}

def Short (N q a r b : ℕ) (Y C : ℕ → ℕ) :=
  Step N q a r b ∧ Step N r b (Y 0) (C 0) ∧ Step N (Y 0) (C 0) (Y 1) (C 1)

def Possible (N q r a : ℕ) := ∃ b Y C, Short N q a r b Y C

lemma entries {B : ℕ → ℕ} (f : ∀ j∈T,Short N q (a+r^2*j) r (B j) (Q j) (A j))
    (l : ∀ j∈T,j≤ N) : Window N (phi q*phi r) (value Q A) T ∧ Chain N (phi r) 1 Q A T := by
  have d (i) (z : i∈T) := (f i z).2.1.dst
  refine ⟨⟨Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),?_,fun i z => (d i z).cap,l,?_⟩,
    ⟨fun i z => (f i z).2.1.unit_b.2.symm,fun i z j e => by rw [show j=0 by omega];exact (f i z).2.2⟩⟩
  · intro i z
    exact Nat.mul_pos (d i z).ap.pos (pow_pos (d i z).qp.pos 2)
  intro i v j w u
  exact SigmaDebt.steps (f i v).1 (f j w).1 u (f i v).2.1 (f j w).2.1


lemma cost (n : 3≤ N) (e : Clear N) (m : Sparse N h) (p : 0< h)
    (g : ∀ j∈T,Short N q (a+r^2*j) r (B j) (Q j) (A j)) (l : ∀ j∈T,j≤ N)
    (d : N^2≤ phi r) :
    T.card≤1+2*(env N^2+Nat.nthRoot h N) := by
  by_cases x : T.card≤1
  · omega
  obtain ⟨f,w⟩ := entries g l
  have y := f.limit (lt_of_not_ge x)
  let J := fun i => Q i 0
  have row (j) (v : j∈T) : (J j).Prime ∧ N< J j ∧ J j^2∣value Q A j :=
    ⟨(g _ v).2.1.dst.qp,(g _ v).2.1.dst.lq,Nat.dvd_mul_left ..⟩
  have b := f.split y J row m p
  let S := keep J (phi q*phi r) T
  change T.card≤ S.card+_ at b
  by_cases k : S.card≤1
  · omega
  obtain ⟨i,t⟩ := card_pos.mp (show 0< S.card by omega)
  obtain ⟨v,s⟩ := keep_iff.mp t
  have sub : S⊆T := filter_subset _ _
  have same (j) (u : j∈S) : Q j 0=J i := by
    obtain ⟨v',s'⟩ := keep_iff.mp u
    exact forced n f.slope y d (Nat.dvd_mul_left ..) (row _ v').1 (row _ v).1
      (row _ v').2.1 (row _ v).2.1 (w.cop _ v') (w.cop _ v) s' s
  have F := f.tail w sub same s
  let R := fun i => Q i 1
  have right (j) (u : j∈S) : (R j).Prime ∧ N< R j ∧ R j^2∣value (tail Q) (tail A) j :=
    ⟨(g _ (sub u)).2.2.dst.qp,(g _ (sub u)).2.2.dst.lq,Nat.dvd_mul_left ..⟩
  have c := F.split (F.limit (lt_of_not_ge k)) R right m p
  have z : keep R (phi q*phi r/J i^2*phi (J i)) S=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j rj
    obtain ⟨u,a⟩ := keep_iff.mp rj
    rw [←same j u] at a
    obtain ⟨h₀,h₁,h₂⟩ := g _ (sub u)
    exact exclude e h₀ h₁ h₂ y (keep_iff.mp u).2 a
  rw [z,card_empty] at c
  omega

#print axioms entries
#print axioms cost
end
end SigmaCollision

/-! Three transitions with two prescribed initial bases give subpower multiplicity even for unrestricted prime residues. -/

namespace SigmaCollision
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin (phi Step)
open SigmaSieve (Row prior val diff marked)
open SigmaUltralog (Family specialize cuts)
open Real (log)
open SigmaDebt (Window Chain Sparse value tail keep keep_iff forced residue)
open SigmaThreeMin (env env_one)

variable {N z r s p q a b c x y k h m u i j w H : ℕ}
variable {Q A : ℕ → ℕ → ℕ} {B : ℕ → ℕ} {T S : Finset ℕ}

def Starts (N q r : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∀ a,Possible N q r a → (q,a)∈S

theorem pairs (H : ℕ) (p : 0< H) :
    ∀ᶠ N : ℕ in atTop,∀ q r,∃ S : Finset (ℕ × ℕ),S.card^H≤ N ∧ Starts N q r S := by
  filter_upwards [SigmaDebt.scale H p,collision] with N y t
  obtain ⟨n,h,v⟩ := y
  intro q r
  by_cases c : ∃ a,Possible N q r a
  · let a := Nat.find c
    obtain ⟨b,Y,C,x⟩ := Nat.find_spec c
    let T := (range (N+1)).filter fun j => Possible N q r (a+r^2*j)
    have w (j) (s : j∈T) : ∃ b Y C,Short N q (a+r^2*j) r b Y C := (mem_filter.mp s).2
    choose! B Q A g using w
    have l (i) (s : i∈T) : i≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp s).1)
    have d : N^2≤ phi r :=
      (Nat.pow_le_pow_left x.1.dst.lq.le 2).trans (by unfold phi;omega)
    have z : T.card^H≤ N := by
      let W := Nat.nthRoot (2*H) N
      have i : 0<2*H := by omega
      have o : 13*env N^2≤ W := (Nat.le_nthRoot_iff i.ne').mpr v
      have l₀ := env_one (by omega : 0< N)
      have y₀ := cost n t h i g l d
      have y₁ : 1+2*(env N^2+W)≤ W^2 := by nlinarith
      apply (Nat.pow_le_pow_left (y₀.trans y₁) H).trans
      rw [←pow_mul]
      exact Nat.pow_nthRoot_le (Or.inl i.ne')
    refine ⟨T.image (fun j => (q,a+r^2*j)),(Nat.pow_le_pow_left card_image_le _).trans z,?_⟩
    intro m e
    obtain ⟨v,U,V,w⟩ := e
    obtain ⟨i,b,t⟩ := residue x.1 w.1 (Nat.find_min' c ⟨v,U,V,w⟩)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · rw [←t]
      exact ⟨v,U,V,w⟩
    exact Prod.ext rfl t.symm
  exact ⟨∅,by simp [zero_pow p.ne'],fun a v => (c ⟨a,v⟩).elim⟩

theorem adjacent (H : ℕ) (p : 0< H) :
    ∀ᶠ N : ℕ in atTop,∀ q r,∃ S : Finset (ℕ × ℕ),S.card^H≤ N ∧
      ∀ a b z c s w,Step N q a r b → Step N r b z c → Step N z c s w → (q,a)∈S := by
  filter_upwards [pairs H p] with N f
  intro q r
  obtain ⟨D,v,w⟩ := f q r
  refine ⟨D,v,?_⟩
  intro a b z c s x g l m
  exact w a ⟨b,fun i => if i=0 then z else s,fun i => if i=0 then c else x,g,l,m⟩

#print axioms pairs
#print axioms adjacent
end
end SigmaCollision
