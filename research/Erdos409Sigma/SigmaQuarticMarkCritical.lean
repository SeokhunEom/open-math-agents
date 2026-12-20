import SigmaQuarticMarkSplit

/-! Critical exceptions of a squarefree polynomial with nonzero reduction at every large prime. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaPolyGraph (Small Separate cost Captures Critical Mark)
variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

lemma simple_disc (n : 2 ≤ N) (m : d ≤ N) (e : Small (N^h) F) (i : Separate F (derivative F))
    (p : 0 < F.natDegree) (l : F.natDegree ≤ d) :
    ∃ z : ℤ, z ≠ 0 ∧ z.natAbs ≤ N^cost d h ∧ Captures F (derivative F) z := by
  have e' := e.deriv l
  have t := natDegree_derivative_lt p.ne'
  have w : 2 ≤ N^(h+1) := n.trans (Nat.le_self_pow (by omega) _)
  have j : N^h*d ≤ N^(h+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ m
  obtain ⟨x,v,z,c⟩ := SigmaPolyGraph.eliminate (d+d) w
    (e.up (Nat.pow_le_pow_right (by omega) (by omega))) (e'.up j) (pos p)
    (mt derivative_eq_zero.mp p.ne') i (by omega)
  exact ⟨x,v,by rwa [← pow_mul] at z,c⟩

lemma roots_window (w : good N G) (p : r.Prime) (l : N < r)
    (s : ∀ i ∈ S, t ≤ i ∧ i ≤ t+N ∧ r ∣ (G.eval (i:ℤ)).natAbs) :
    S.card ≤ G.natDegree := by
  let _ : Fact r.Prime := ⟨p⟩
  let f := Int.castRingHom (ZMod r)
  apply le_trans _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' (G.map f)).trans natDegree_map_le))
  apply card_le_card_of_injOn (fun i : ℕ => (i:ZMod r))
  · intro i h
    have a : f (G.eval (i:ℤ))=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr (s i h).2.2)
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (w r p l)]
    unfold Polynomial.IsRoot
    rw [eval_map]
    simpa [f] using (eval₂_at_apply (p:=G) f (i:ℤ)).trans a
  intro i h m k v
  obtain ⟨a,b,_⟩ := s i h
  obtain ⟨c,d,_⟩ := s m k
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp v).eq_of_abs_lt (abs_lt.mpr (by omega))

lemma critical_bound (n : 2 ≤ N) (m : d ≤ N) (e : Small (N^h) G)
    (g : Separate G (derivative G)) (p : 0< G.natDegree) (l : G.natDegree ≤ d) (w : good N G)
    (s : ∀ i ∈ S, t ≤ i ∧ i ≤ t+N ∧ Critical N i G) :
    S.card ≤ cost d h*d := by
  obtain ⟨z,u,a,b⟩ := simple_disc n m e g p l
  let R := z.natAbs.primeFactors.filter (N < ·)
  have c : R.card ≤ cost d h := SigmaSkew.large_factors n (Int.natAbs_pos.mpr u) a
  let U (r : ℕ) := S.filter (fun i : ℕ => r ∣ (G.eval (i:ℤ)).natAbs)
  have v : S ⊆ R.biUnion U := by
    intro i k
    obtain ⟨_,_,r,p,t,x,y⟩ := s i k
    have h := Int.natCast_dvd.mp (b _ _ (Int.natCast_dvd.mpr x) (Int.natCast_dvd.mpr y))
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨p,h,Int.natAbs_ne_zero.mpr u⟩,t⟩,mem_filter.mpr ⟨k,x⟩⟩
  refine (card_le_card v).trans ((card_biUnion_le_card_mul _ _ d ?_).trans
    (Nat.mul_le_mul_right d c))
  intro r k
  obtain ⟨p,t'⟩ := mem_filter.mp k
  apply le_trans _ l
  apply roots_window w (Nat.mem_primeFactors.mp p).1 t' (t:=t)
  intro i h'
  obtain ⟨v,z⟩ := mem_filter.mp h'
  exact ⟨(s i v).1,(s i v).2.1,z⟩

#print axioms simple_disc
#print axioms roots_window
#print axioms critical_bound
end
end SigmaQuarticMark
