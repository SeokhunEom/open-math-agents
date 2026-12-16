import SigmaExcessAll

/-! One shared logarithmic direction and ordinary differential coordinates along the independent samples. -/

namespace SigmaSharedBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess

variable {I K : Type} [Field K] [CharZero K] [Fintype I]
variable {q : K} {a p s x y : I → K} {b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u} {C : ℕ → ℝ}

structure Frame (q : K) (a p s x y : I → K) (b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]) : Prop where
  shared : ∀ i,b (.inl i)=dlog ℚ q
  input : ∀ j,b (.inr j)=D ℚ K (a j)
  next : ∀ i j,b.coord (.inr i) (D ℚ K (p j))=s j*b.coord (.inr i) (b (.inr j))
  test : ∀ i j,b.coord (.inr i) (D ℚ K (x j))=y j*b.coord (.inr i) (b (.inr j))

omit [Fintype I] in
lemma Frame.factor (h : Frame q a p s x y b) (i j : I) (t : Chart) :
    b.coord (.inr i) (dlog ℚ (point (a j) (p j) (x j) t)) =
      mult (a j) (p j) (s j) (x j) (y j) t*b.coord (.inr i) (b (.inr j)) := by
  rcases t with _|(_|_)
  · rw [mult,point,dlog,map_smul,smul_eq_mul,h.input,one_div]
  · rw [mult,point,dlog,map_smul,smul_eq_mul,h.next];ring
  rw [mult,point,dlog,map_smul,smul_eq_mul,h.test];ring

theorem Frame.det [DecidableEq I] (r : Frame q a p s x y b) (c : I → Chart) :
    b.det (fun j => dlog ℚ (coords q a p x c j)) = volume a p s x y c := by
  let v (j) := dlog ℚ (coords q a p x c j)
  let F (i) := mult (a i) (p i) (s i) (x i) (y i) (c i)
  let T : Matrix Unit I K := Matrix.of (fun j i => b.coord (.inl j) (v (.inr i)))
  have col (j) : v (.inl j)=b (.inl j) := (r.shared j).symm
  have h : b.toMatrix v = Matrix.fromBlocks 1 T 0 (Matrix.diagonal F) := by
    ext (i|i) (j|j) : 1
    · by_cases h : i = j <;> simp [Basis.toMatrix_apply,col,h]
    · rfl
    · simp [Basis.toMatrix_apply,col]
    rw [Basis.toMatrix_apply,←Basis.coord_apply]
    change b.coord (.inr i) (dlog ℚ (point (a j) (p j) (x j) (c j))) = Matrix.diagonal F i j
    rw [r.factor]
    by_cases e : i=j
    · subst i;simp [Basis.coord_apply,F]
    simp [Basis.coord_apply,e,Matrix.diagonal_apply_ne]
  change b.det v=∏ i,F i
  rw [Basis.det_apply,h,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_diagonal,one_mul]

#print axioms Frame.factor
#print axioms Frame.det
end
end SigmaSharedBound

/-! Project the chosen coordinates and the determinant to rational sequences. -/

namespace SigmaSharedBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess

variable {I K : Type} [Field K] [CharZero K] [Fintype I]
variable {q : K} {a p s x y : I → K} {b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u} {C : ℕ → ℝ}
variable {Q : ℕ → ℚ} {A P S X Y R : ℕ → I → ℚ}

structure Display (φ : K →+* U u) (q : K) (a p s x y : I → K)
    (Q : ℕ → ℚ) (A P S X Y : ℕ → I → ℚ) : Prop where
  anchor : φ q=liftQ u Q
  input : ∀ j,φ (a j)=liftQ u (fun i => A i j)
  next : ∀ j,φ (p j)=liftQ u (fun i => P i j)
  slope : ∀ j,φ (s j)=liftQ u (fun i => S i j)
  test : ∀ j,φ (x j)=liftQ u (fun i => X i j)
  deriv : ∀ j,φ (y j)=liftQ u (fun i => Y i j)

variable (z : Display φ q a p s x y Q A P S X Y)

include z
omit [Fintype I] [CharZero K] in
lemma Display.eval (c : I → Chart) (j : Unit ⊕ I) : φ (coords q a p x c j)=
    liftQ u (fun i => coords (Q i) (A i) (P i) (X i) c j) := by
  cases j with
  | inl => exact z.anchor
  | inr j =>
    simp only [coords,Sum.elim_inr]
    rcases c j with _|(_|_)
    · exact z.input j
    · exact z.next j
    exact z.test j

omit [Fintype I] [CharZero K] in
lemma Display.factor (j : I) (c : Chart) :
    φ (mult (a j) (p j) (s j) (x j) (y j) c) =
      liftQ u (fun i => mult (A i j) (P i j) (S i j) (X i j) (Y i j) c) := by
  rcases c with _|(_|_)
  · rw [mult,map_div₀,map_one,z.input,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),
      ←mk_div]
    rfl
  · rw [mult,map_div₀,z.slope,z.next,liftQ,←mk_div]
    rfl
  rw [mult,map_div₀,z.deriv,z.test,liftQ,←mk_div]
  rfl

omit [CharZero K] in
lemma Display.det (c : I → Chart) :
    φ (volume a p s x y c) = liftQ u (fun i => volume (A i) (P i) (S i) (X i) (Y i) c) := by
  have e : (fun i => volume (A i) (P i) (S i) (X i) (Y i) c)=
      ∏ j,(fun i => mult (A i j) (P i j) (S i j) (X i j) (Y i j) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [volume,map_prod,e,map_prod]
  exact Finset.prod_congr rfl (fun j _ => z.factor j (c j))

#print axioms Display.eval
#print axioms Display.factor
#print axioms Display.det
end
end SigmaSharedBound

/-! One Vojta bound for the total excess over an arbitrary finite number of samples. -/

namespace SigmaSharedBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess

variable {I K : Type} [Field K] [CharZero K] [Fintype I]
variable {q : K} {a p s x y : I → K} {b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u} {C : ℕ → ℝ}
variable {Q : ℕ → ℚ} {A P S X Y R : ℕ → I → ℚ}

omit [CharZero K] in
lemma nonzero {w : K} {z : ℕ → ℚ} (e : φ w=liftQ u z) (p : ∀ᶠ n in u,z n≠0) : w≠0 :=
  (map_ne_zero φ).mp (by rw [e]; exact mk_ne_zero.mpr p)

theorem compare [DecidableEq I] [Algebra.EssFiniteType ℚ K]
    (m : Model H φ) (z : Display φ q a p s x y Q A P S X Y)
    (r : Frame q a p s x y b) (cp : ∀ i, 1≤ C i)
    (g : ∀ᶠ i in u,Q i≠0 ∧ ∀ j, Row (C i) (A i j) (P i j) (S i j) (X i j) (Y i j) (R i j))
    {ε : ℝ} (he : 0< ε) :
    ∀ᶠ i in u,(∑ j,(excess (X i j) (R i j*Y i j)-log (C i)))-SigmaUltralog.cost (Q i) ≤
      charge ℚ ℚ + ε*H i := by
  let f := coords q a p x
  let J := volume a p s x y
  have hf (c j) : f c j≠0 := by
    apply nonzero (z.eval c j)
    filter_upwards [g] with i l
    cases j with
    | inl => exact l.1
    | inr j => exact ((l.2 j).ne (c j)).1
  have hj (c) : J c≠0 := by
    apply nonzero (z.det c)
    filter_upwards [g] with i l
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => ((l.2 j).ne (c j)).2.1)
  have ht := fun w => mem_bddHeight.mp (m.ht w)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have h := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd m.lim (cheap_Q m.lim) ht b f hf J (fun c => (r.det c).symm) hj he
  have ev : ∀ᶠ i in u,∀ c,volume (A i) (P i) (S i) (X i) (Y i) c=(φ (J c)).rep i :=
    eventually_all.mpr fun c => mk_eq_iff.mp (z.det c).symm
  have ef : ∀ᶠ i in u,∀ c j,coords (Q i) (A i) (P i) (X i) c j=(φ (f c j)).rep i :=
    eventually_all.mpr fun c => eventually_all.mpr fun j => mk_eq_iff.mp (z.eval c j).symm
  filter_upwards [ev,ef,h,g] with i aj ax bound l
  apply accumulate (cp i) l.1 l.2
  intro sel
  simpa only [←aj,←ax] using bound sel

#print axioms nonzero
#print axioms compare
end
end SigmaSharedBound

/-! At unit scale the number of simultaneous excesses of fixed positive proportion is bounded. -/

namespace SigmaSharedBound
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess

variable {I K : Type} [Field K] [CharZero K] [Fintype I]
variable {q : K} {a p s x y : I → K} {b : Basis (Unit ⊕ I) K Ω[K⁄ℚ]}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u} {C : ℕ → ℝ}
variable {Q : ℕ → ℚ} {A P S X Y R : ℕ → I → ℚ}

theorem count [DecidableEq I] [Algebra.EssFiniteType ℚ K]
    (m : Model H φ) (z : Display φ q a p s x y Q A P S X Y)
    (r : Frame q a p s x y b) (cp : ∀ i, 1≤ C i)
    (g : ∀ᶠ i in u,Q i≠0 ∧ ∀ j, Row (C i) (A i j) (P i j) (S i j) (X i j) (Y i j) (R i j))
    (fee : Tiny u H (fun i => log (C i)))
    (sm : ∀ᶠ i in u,height (Q i)≤2*H i)
    {δ : ℝ} (bad : ∀ᶠ i in u,∀ j,δ*H i≤ excess (X i j) (R i j*Y i j)) :
    Fintype.card I*δ≤ (6:ℝ) := by
  have t := compare m z r cp g (by norm_num : (0:ℝ)<1)
  have l : ∀ᶠ i in u,charge ℚ ℚ+Fintype.card I*log (C i) < H i := by
    have w := (Tiny.const m.lim (charge ℚ ℚ)).add
      (Tiny.mul m.lim fee (Nat.cast_nonneg (Fintype.card I)))
    filter_upwards [w (1/2) (by norm_num),m.lim.eventually (eventually_gt_atTop 0)] with i h p
    linarith only [h,p]
  obtain ⟨i,hi,hn,hq,he,hl,hp⟩ :=
    (t.and (g.and (sm.and (bad.and (l.and (m.lim.eventually (eventually_gt_atTop 0))))))).exists
  have s := Finset.sum_le_sum (s:=Finset.univ) fun j _ => sub_le_sub (he j) (le_refl (log (C i)))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s
  have qf := cost_pow hn.1 1
  rw [pow_one] at qf
  apply le_of_mul_le_mul_right _ hp
  linarith only [hi,hq,hl,s,qf]

#print axioms count
end
end SigmaSharedBound
