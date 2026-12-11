import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (a δ : ℕ), 0 < a → 0 < δ → Nat.Coprime a δ →
    ∀ k : ℕ, 0 < k →
      let q := a * δ
      let h := (3 * δ + a) * a
      let w := fun n : ℕ => n + a * (n / a) + (a + δ) * (n / δ)
      let collides := fun x : ℕ =>
        (∃ n : ℕ, w n = x) ∧ (∃ m : ℕ, w m = x + k)
      letI : DecidablePred collides := fun x => Classical.propDecidable (collides x)
      let t := k % h
      let weight := fun d ℓ carry : ℕ =>
        if carry = 0 then d - ℓ % d else ℓ % d
      let count : ℕ :=
        (Finset.range q).sum (fun ℓ =>
          (Finset.range 2).sum (fun u =>
            (Finset.range 2).sum (fun v =>
              if t = w ℓ + a * u + (a + δ) * v then
                weight a ℓ u * weight δ ℓ v
              else 0)))
      ((∃ x : ℕ, collides x) ↔
        ∃ ℓ u v : ℕ, ℓ < q ∧ u < 2 ∧ v < 2 ∧
          t = w ℓ + a * u + (a + δ) * v ∧
          0 < weight a ℓ u ∧ 0 < weight δ ℓ v) ∧
      (∀ j : ℕ, ((Finset.Ico (j * h) ((j + 1) * h)).filter collides).card = count)
