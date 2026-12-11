import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    let gcdMatrix : Matrix (Fin n) (Fin n) ℤ := fun i j =>
      (Int.gcd (((i.val : ℤ) + 1) - ((j.val : ℤ) + 1)) (n : ℤ) : ℤ)
    let divisor : ℕ :=
      Nat.totient n ^ Nat.totient n *
        Finset.sum (Nat.divisors n) (fun d => Nat.totient d * (n / d))
    (divisor : ℤ) ∣ Matrix.det gcdMatrix
