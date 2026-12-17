import Target
import Mathlib

open Finset

/-- The eigenvalue of the gcd matrix of order `n` at frequency `k`. -/
def SunGcd.eig (n k : ℕ) : ℕ :=
  ∑ e ∈ n.divisors, if e ∣ k then e * Nat.totient (n / e) else 0

theorem SunGcd.sum_multiples {n e : ℕ} (hn : 0 < n) (he : e ∣ n) (f : ℕ → ℂ) :
    ∑ k ∈ range n, (if e ∣ k then f k else 0) = ∑ t ∈ range (n / e), f (e * t) := by
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hn
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun t => e * t) (fun k => k / e) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_range, mem_filter] at ht ⊢
    refine ⟨?_, dvd_mul_right e t⟩
    calc e * t < e * (n / e) := Nat.mul_lt_mul_of_pos_left ht hepos
      _ = n := Nat.mul_div_cancel' he
  · intro k hk
    simp only [mem_range, mem_filter] at hk ⊢
    exact Nat.div_lt_div_of_lt_of_dvd he hk.1
  · intro t _
    exact Nat.mul_div_cancel_left t hepos
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro t _
    rfl

/-- A full geometric sum of the powers of `z ^ (e * m)` for a primitive `n`-th root `z`. -/
theorem SunGcd.geom {n e : ℕ} (hn : 0 < n) (he : e ∣ n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (m : ℤ) :
    ∑ t ∈ range (n / e), z ^ (((e * t : ℕ) : ℤ) * m)
      = if ((n / e : ℕ) : ℤ) ∣ m then ((n / e : ℕ) : ℂ) else 0 := by
  obtain ⟨c, rfl⟩ := he
  have hepos : 0 < e := Nat.pos_of_mul_pos_right hn
  have hz0 : z ≠ 0 := hz.ne_zero hn.ne'
  rw [Nat.mul_div_cancel_left c hepos]
  have hterm : ∀ t ∈ range c, z ^ (((e * t : ℕ) : ℤ) * m) = (z ^ ((e : ℤ) * m)) ^ t := by
    intro t _
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl hterm]
  have hone : z ^ ((e : ℤ) * m) = 1 ↔ (c : ℤ) ∣ m := by
    rw [hz.zpow_eq_one_iff_dvd]
    push_cast
    exact mul_dvd_mul_iff_left (by exact_mod_cast hepos.ne')
  by_cases h : (c : ℤ) ∣ m
  · simp [hone.mpr h, h]
  · have hne : z ^ ((e : ℤ) * m) ≠ 1 := fun h' => h (hone.mp h')
    rw [geom_sum_eq hne]
    have hpow : (z ^ ((e : ℤ) * m)) ^ c = 1 := by
      rw [← zpow_natCast, ← zpow_mul, hz.zpow_eq_one_iff_dvd]
      exact ⟨m, by push_cast; ring⟩
    simp [hpow, h]

/-- The gcd with `n` as a sum of totients. -/
theorem SunGcd.gcd_sum {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ d ∈ n.divisors, (if (d : ℤ) ∣ m then Nat.totient d else 0) = Int.gcd m n := by
  rw [← sum_filter]
  have h : n.divisors.filter (fun d : ℕ => (d : ℤ) ∣ m) = (Int.gcd m n).divisors := by
    ext d
    have hg : Int.gcd m n ≠ 0 := by
      intro h0
      have := (Int.gcd_eq_zero_iff.mp h0).2
      omega
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨Int.dvd_gcd h2 (by exact_mod_cast h1), hg⟩
    · rintro ⟨h1, _⟩
      have h1' : (d : ℤ) ∣ (Int.gcd m n : ℤ) := by exact_mod_cast h1
      refine ⟨⟨?_, hn.ne'⟩, h1'.trans (Int.gcd_dvd_left ..)⟩
      exact_mod_cast h1'.trans (Int.gcd_dvd_right ..)
  rw [h, Nat.sum_totient]

/-- Fourier inversion for the gcd function. -/
theorem SunGcd.fourier {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n) (m : ℤ) :
    ∑ k ∈ range n, (SunGcd.eig n k : ℂ) * z ^ ((k : ℤ) * m) = (n : ℂ) * (Int.gcd m n : ℂ) := by
  have h1 : ∀ k ∈ range n, (SunGcd.eig n k : ℂ) * z ^ ((k : ℤ) * m)
      = ∑ e ∈ n.divisors, ((e * Nat.totient (n / e) : ℕ) : ℂ) *
          (if e ∣ k then z ^ ((k : ℤ) * m) else 0) := by
    intro k _
    unfold SunGcd.eig
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∣ k <;> simp [h]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ e ∈ n.divisors, ∑ k ∈ range n, ((e * Nat.totient (n / e) : ℕ) : ℂ) *
          (if e ∣ k then z ^ ((k : ℤ) * m) else 0)
      = (n : ℂ) * ((if ((n / e : ℕ) : ℤ) ∣ m then Nat.totient (n / e) else 0 : ℕ) : ℂ) := by
    intro e he
    have hd := Nat.dvd_of_mem_divisors he
    rw [← mul_sum, SunGcd.sum_multiples hn hd (fun k => z ^ ((k : ℤ) * m)),
      SunGcd.geom hn hd hz m]
    by_cases h : ((n / e : ℕ) : ℤ) ∣ m
    · simp only [h, ite_true]
      have hc : ((e * (n / e) : ℕ) : ℂ) = (n : ℂ) := by rw [Nat.mul_div_cancel' hd]
      rw [← hc]
      push_cast
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, Nat.cast_zero, mul_zero]
  rw [sum_congr rfl h2, ← mul_sum, ← SunGcd.gcd_sum hn m]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  exact Nat.sum_div_divisors n (fun d => if (d : ℤ) ∣ m then Nat.totient d else 0)

/-- The determinant is the product of the eigenvalues. -/
theorem SunGcd.det_eq {n : ℕ} (hn : 0 < n) :
    Matrix.det (fun i j : Fin n => (Int.gcd ((i.val : ℤ) - j.val) n : ℤ))
      = ((∏ k ∈ range n, SunGcd.eig n k : ℕ) : ℤ) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z n :=
    ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have hz0 : z ≠ 0 := hz.ne_zero hn.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => (Int.gcd ((i.val : ℤ) - j.val) n : ℤ)
  let V : Matrix (Fin n) (Fin n) ℂ := fun i k => z ^ ((k.val : ℤ) * (i.val : ℤ))
  let W : Matrix (Fin n) (Fin n) ℂ := fun k j => z ^ (-((k.val : ℤ) * (j.val : ℤ)))
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k => (SunGcd.eig n k.val : ℂ)
  have hVW : V * W = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    have h1 : ∀ k : Fin n, V i k * W k j = z ^ (((1 * k.val : ℕ) : ℤ) * ((i.val : ℤ) - j.val)) := by
      intro k
      change z ^ _ * z ^ _ = _
      rw [← zpow_add₀ hz0]
      congr 1
      push_cast
      ring
    rw [sum_congr rfl fun k _ => h1 k,
      Fin.sum_univ_eq_sum_range (fun k => z ^ (((1 * k : ℕ) : ℤ) * ((i.val : ℤ) - j.val))) n]
    have h2 := SunGcd.geom hn (one_dvd n) hz ((i.val : ℤ) - j.val)
    rw [Nat.div_one] at h2
    rw [h2]
    by_cases hij : i = j
    · subst hij
      simp
    · have hnd : ¬ (n : ℤ) ∣ (i.val : ℤ) - j.val := by
        intro h
        apply hij
        apply Fin.ext
        have := Int.eq_zero_of_abs_lt_dvd h (by
          rw [abs_lt]
          have := i.isLt
          have := j.isLt
          omega)
        omega
      simp [hnd, hij]
  have hVDW : V * D * W = (n : ℂ) • M.map (Int.castRingHom ℂ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply]
    have h1 : ∀ k : Fin n, (V * D) i k * W k j
        = (SunGcd.eig n k.val : ℂ) * z ^ ((k.val : ℤ) * ((i.val : ℤ) - j.val)) := by
      intro k
      rw [Matrix.mul_diagonal]
      change z ^ _ * _ * z ^ _ = _
      rw [mul_comm (z ^ _) _, mul_assoc, ← zpow_add₀ hz0]
      congr 2
      ring
    rw [sum_congr rfl fun k _ => h1 k,
      Fin.sum_univ_eq_sum_range
        (fun k => (SunGcd.eig n k : ℂ) * z ^ ((k : ℤ) * ((i.val : ℤ) - j.val))) n,
      SunGcd.fourier hn hz]
    simp [M]
  have hdetVW : V.det * W.det = (n : ℂ) ^ n := by
    rw [← Matrix.det_mul, hVW, Matrix.det_smul]
    simp
  have hdet : (n : ℂ) ^ n * ((M.det : ℤ) : ℂ)
      = (n : ℂ) ^ n * ((∏ k ∈ range n, SunGcd.eig n k : ℕ) : ℂ) := by
    have h := congrArg Matrix.det hVDW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
    have hD : D.det = ((∏ k ∈ range n, SunGcd.eig n k : ℕ) : ℂ) := by
      rw [Matrix.det_diagonal]
      push_cast
      exact Fin.prod_univ_eq_prod_range (fun k => (SunGcd.eig n k : ℂ)) n
    rw [← hD, ← hdetVW]
    have h' : V.det * D.det * W.det = (n : ℂ) ^ n * ((M.det : ℤ) : ℂ) := h
    rw [hdetVW, ← h', ← hdetVW]
    ring
  have hfin := mul_left_cancel₀ (pow_ne_zero n hnC) hdet
  change M.det = _
  exact_mod_cast hfin

theorem SunGcd.eig_zero (n : ℕ) :
    SunGcd.eig n 0 = ∑ d ∈ n.divisors, Nat.totient d * (n / d) := by
  unfold SunGcd.eig
  simp only [dvd_zero, ite_true]
  rw [← Nat.sum_div_divisors n (fun d => Nat.totient d * (n / d))]
  apply sum_congr rfl
  intro e he
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) (Nat.ne_zero_of_mem_divisors he), mul_comm]

theorem SunGcd.eig_coprime {n k : ℕ} (hn : 0 < n) (h : n.Coprime k) :
    SunGcd.eig n k = Nat.totient n := by
  unfold SunGcd.eig
  rw [sum_eq_single 1]
  · simp
  · intro e he hne
    have : ¬ e ∣ k := fun hk =>
      hne (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_divisors he) hk)
    simp [this]
  · intro h1
    exact absurd (Nat.one_mem_divisors.mpr hn.ne') h1

theorem SunGcd.dvd_prod {n : ℕ} (hn : 0 < n) :
    Nat.totient n ^ Nat.totient n * SunGcd.eig n 0 ∣ ∏ k ∈ range n, SunGcd.eig n k := by
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h1
  · have : n = 1 := h1.symm
    subst this
    simp
  · have h0 : 0 ∉ (range n).filter (fun k => n.Coprime k) := by
      simp only [mem_filter, Nat.coprime_zero_right, not_and]
      omega
    have hsub : insert 0 ((range n).filter (fun k => n.Coprime k)) ⊆ range n := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact mem_range.mpr hn
      · exact (mem_filter.mp hk).1
    have hprod : ∏ k ∈ (range n).filter (fun k => n.Coprime k), SunGcd.eig n k
        = Nat.totient n ^ Nat.totient n := by
      rw [prod_congr rfl fun k hk => SunGcd.eig_coprime hn (mem_filter.mp hk).2, prod_const]
      rfl
    have h := prod_dvd_prod_of_subset _ _ (SunGcd.eig n) hsub
    rwa [prod_insert h0, hprod, mul_comm] at h

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hM : (fun i j : Fin n =>
      (Int.gcd (((i.val : ℤ) + 1) - ((j.val : ℤ) + 1)) (n : ℤ) : ℤ))
      = fun i j : Fin n => (Int.gcd ((i.val : ℤ) - j.val) n : ℤ) := by
    funext i j
    rw [add_sub_add_right_eq_sub]
  change ((Nat.totient n ^ Nat.totient n *
      ∑ d ∈ n.divisors, Nat.totient d * (n / d) : ℕ) : ℤ) ∣
    Matrix.det (fun i j : Fin n =>
      (Int.gcd (((i.val : ℤ) + 1) - ((j.val : ℤ) + 1)) (n : ℤ) : ℤ))
  rw [hM, SunGcd.det_eq hn, ← SunGcd.eig_zero]
  exact Int.natCast_dvd_natCast.mpr (SunGcd.dvd_prod hn)
