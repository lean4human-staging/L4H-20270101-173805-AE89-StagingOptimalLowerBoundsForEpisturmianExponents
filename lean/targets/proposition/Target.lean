import Mathlib

-- Adapted from Lean4Human 1A5D (Apache-2.0), revision 21f334339c9c94e7e4821850b1797625b4483e24.
-- The answer is specified by finite cycles, independent of the infinite words.
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 < d →
  let factor (word : ℕ → Fin d) (start length : ℕ) : List (Fin d) :=
    (List.range length).map (fun i => word (start + i))
  let palindromeExtension (initial candidate : List (Fin d)) : Prop :=
    candidate.reverse = candidate ∧
      ∃ tail : List (Fin d), candidate = initial ++ tail
  let isStandard (delta standard : ℕ → Fin d) : Prop :=
    ∃ central : ℕ → List (Fin d),
      central 0 = [] ∧
      (∀ k : ℕ,
        let nextPrefix := central k ++ [delta k]
        palindromeExtension nextPrefix (central (k + 1)) ∧
          ∀ candidate : List (Fin d), palindromeExtension nextPrefix candidate →
            (central (k + 1)).length ≤ candidate.length) ∧
      ∀ k : ℕ, factor standard 0 (central k).length = central k
  let sameFactors (word standard : ℕ → Fin d) : Prop :=
    ∀ w : List (Fin d),
      (∃ start : ℕ, factor word start w.length = w) ↔
        (∃ start : ℕ, factor standard start w.length = w)
  let belongs (word : ℕ → Fin d) : Prop :=
    ∃ delta standard : ℕ → Fin d, ∃ quotients boundaries : ℕ → ℕ,
      boundaries 0 = 0 ∧
      (∀ k : ℕ, 0 < quotients k ∧ boundaries (k + 1) = boundaries k + quotients k) ∧
      (∀ k i : ℕ, boundaries k ≤ i → i < boundaries (k + 1) → (delta i).val = k % d) ∧
      (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 3 ≤ quotients k) ∧
      isStandard delta standard ∧ sameFactors word standard
  let dio (word : ℕ → Fin d) : ENNReal :=
    sSup { threshold : ENNReal |
      ∀ N : ℕ, ∃ length offset period : ℕ,
        N ≤ length ∧ 0 < period ∧ offset + period ≤ length ∧
        (∀ i : ℕ, offset + i + period < length →
          word (offset + i + period) = word (offset + i)) ∧
        threshold ≤ (length : ENNReal) / (↑(offset + period) : ENNReal) }
  let cycles : Set ENNReal :=
    {v | ∃ (p : ℕ) (a c : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (u z score : ℕ → ℝ),
      0 < p ∧
      (∀ i : ℕ, a (i+p) = a i ∧ c (i+p) = c i ∧
        w (i+p) = w i ∧ u (i+p) = u i ∧ z (i+p) = z i ∧
        1 ≤ a i ∧ a i ≤ 64 ∧ c i ≤ a i) ∧
      (∃ i : ℕ, i < p ∧ 3 ≤ a i) ∧
      (∀ i : ℕ, (∀ j : ℕ, 1 ≤ j → j < d → c (i+j) = a (i+j)) → c i = 0) ∧
      (∀ i : ℕ, i < p →
        let A : ℝ := a i
        let C : ℝ := c i
        let M := A + w i 1
        w i 0 = 1 ∧ (∀ j : ℕ, j < d → 0 < w i j) ∧
        (∀ j : ℕ, j+1 < d → w (i+1) j = (A + w i (j+1)) / M) ∧
        w (i+1) (d-1) = 1 / M ∧
        u (i+1) = (u i + A) / M ∧ z (i+1) = (z i + C) / M ∧
        (∃ h : ℕ, h ≤ d-2 ∧
          (∀ j : ℕ, j < h → c (i+1+j) = a (i+1+j)) ∧
          (h < d-2 → c (i+1+h) < a (i+1+h)) ∧
          let T := w i (1+h)
          let U := u i
          let Z := z i
          let R := U + A - 1
          let B := c (i+p-1)
          score i =
            if c i = 0 then
              if h = d-2 ∧ c (i+d-1) = a (i+d-1) then R
              else if B = 0 ∨ 1 < a i then max (R/(A+T-Z)) (R-Z)
              else R/(A+T-Z)
            else if c i = a i then
              if B = 0 then max (R/(1+T-Z)) ((U-Z)/T) else R/(1+T-Z)
            else if c i + 1 = a i ∧ 0 < B then
              max (U/(1+T-Z)) (max ((U+1-Z)/(1+T)) (R/(2+T-Z)))
            else
              max (max (R-C-Z) ((R-C)/(A+T-C-Z)))
                (max ((R+1-C-Z)/(A+T-C)) (R/(1+A+T-C-Z))))) ∧
      (∃ i : ℕ, i < p ∧ v = ENNReal.ofReal (1 + score i) ∧
        ∀ j : ℕ, j < p → score j ≤ score i)}
  let bound := sInf cycles
  bound ≠ ⊤ ∧
    (∀ word : ℕ → Fin d, belongs word → bound ≤ dio word) ∧
    ∀ ε : ENNReal, 0 < ε → ∃ word : ℕ → Fin d,
      belongs word ∧ dio word < bound + ε
