import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ), 2 ≤ m → m < n →
    let q := n / m
    let r := n % m
    let balancedSquares := m * q ^ 2 + (2 * q + 1) * r
    let d := m - 2
    let a := 2 * n - d
    let discriminant := a ^ 2 - 4 * d * (balancedSquares - n)
    let k := if d = 0 then 0 else (a - Nat.sqrt discriminant + 2 * d - 1) / (2 * d)
    let numerator := balancedSquares - n - d * k * (k - 1)
    let denominator := (n - 1) * (n - d * k) + numerator
    let threshold : ℝ := (numerator : ℝ) / (denominator : ℝ)
    ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
      let Tables := (Fin n → Fin m) × (Fin n → Fin m)
      let detWin (σ : Tables) : ℝ :=
        ∑ xy : Fin n × Fin n,
          if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
            if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
          else 0
      let mixedWin (ρ : Convexity.StdSimplex ℝ Tables) : ℝ :=
        ∑ σ : Tables, ρ.weights σ * detWin σ
      (∃ ρ : Convexity.StdSimplex ℝ Tables,
        (∀ σ : Tables, 0 < ρ.weights σ → ∀ x : Fin n, σ.1 x = σ.2 x) ∧
        ∀ τ : Convexity.StdSimplex ℝ Tables, mixedWin τ ≤ mixedWin ρ) ↔ threshold ≤ p
