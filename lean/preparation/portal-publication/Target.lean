import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let compare (I : Type) [Fintype I] (G : Type)
        (weight : (I → ℝ) → ℝ) (degree : G → ℕ)
        (generator : G → (I → ℝ) → ℝ)
        (jordanSquare : (I → ℝ) → I → ℝ) : Prop :=
      let homogeneous (d : ℕ) (f : (I → ℝ) → ℝ) : Prop :=
        ∃ (support : Finset (I → ℕ)) (coefficient : (I → ℕ) → ℝ),
          (∀ α ∈ support, Finset.univ.sum α = d) ∧
          ∀ x, f x = support.sum (fun α =>
            coefficient α * Finset.univ.prod (fun i => x i ^ α i))
      let quadratic (A : Matrix I I ℝ) (x : I → ℝ) : ℝ :=
        Finset.univ.sum (fun i => Finset.univ.sum (fun j => x i * A i j * x j))
      ∀ (r : ℕ) (A : Matrix I I ℝ), (∀ i j, A i j = A j i) →
        (∃ (count : ℕ) (length : Fin count → ℕ)
            (index : (s : Fin count) → Fin (length s) → G)
            (halfDegree : Fin count → ℕ) (factor : Fin count → (I → ℝ) → ℝ),
          (∀ s, 2 * halfDegree s +
            Finset.univ.sum (fun j => degree (index s j)) = r + 2) ∧
          (∀ s, homogeneous (halfDegree s) (factor s)) ∧
          (∀ x, weight x ^ r * quadratic A x =
            Finset.univ.sum (fun s => factor s x ^ 2 *
              Finset.univ.prod (fun j => generator (index s j) x)))) →
        ∃ (count : ℕ) (factor : Fin count → (I → ℝ) → ℝ),
          (∀ s, homogeneous (r + 2) (factor s)) ∧
          ∀ x, (Finset.univ.sum (fun i => x i ^ 2)) ^ r *
              quadratic A (jordanSquare x) =
            Finset.univ.sum (fun s => factor s x ^ 2)
    let lorentz (p blocks : ℕ) (spatial : Fin blocks → ℕ) : Prop :=
      let I := Fin p ⊕ (Σ h : Fin blocks, Unit ⊕ Fin (spatial h))
      let G := Unit ⊕ ((Fin p ⊕ Fin blocks) ⊕ Fin blocks)
      let time (x : I → ℝ) (h : Fin blocks) : ℝ := x (.inr ⟨h, .inl ()⟩)
      let tail (x : I → ℝ) (h : Fin blocks) (j : Fin (spatial h)) : ℝ :=
        x (.inr ⟨h, .inr j⟩)
      let linear (x : I → ℝ) (i : Fin p ⊕ Fin blocks) : ℝ :=
        match i with
        | .inl i => x (.inl i)
        | .inr h => time x h
      let weight (x : I → ℝ) : ℝ := Finset.univ.sum (linear x)
      let degree (g : G) : ℕ :=
        match g with
        | .inl _ => 1
        | .inr (.inl _) => 1
        | .inr (.inr _) => 2
      let generator (g : G) (x : I → ℝ) : ℝ :=
        match g with
        | .inl _ => weight x
        | .inr (.inl i) => linear x i
        | .inr (.inr h) =>
          time x h ^ 2 - Finset.univ.sum (fun j => tail x h j ^ 2)
      let jordanSquare (x : I → ℝ) (i : I) : ℝ :=
        match i with
        | .inl i => x (.inl i) ^ 2
        | .inr ⟨h, .inl _⟩ =>
          time x h ^ 2 + Finset.univ.sum (fun j => tail x h j ^ 2)
        | .inr ⟨h, .inr j⟩ => 2 * time x h * tail x h j
      0 < p + blocks → compare I G weight degree generator jordanSquare
    let semidefinite (p blocks : ℕ) (size : Fin blocks → ℕ) : Prop :=
      let Upper (h : Fin blocks) :=
        {ij : Fin (size h) × Fin (size h) // ij.1 ≤ ij.2}
      let I := Fin p ⊕ (Σ h : Fin blocks, Upper h)
      let G := Unit ⊕ (Fin p ⊕ (Σ h : Fin blocks, Finset (Fin (size h))))
      let entry (x : I → ℝ) (h : Fin blocks) (i j : Fin (size h)) : ℝ :=
        if hij : i ≤ j then
          let v := x (.inr ⟨h, ⟨(i, j), hij⟩⟩)
          if i = j then v else v / Real.sqrt 2
        else
          x (.inr ⟨h, ⟨(j, i), le_of_lt (lt_of_not_ge hij)⟩⟩) / Real.sqrt 2
      let weight (x : I → ℝ) : ℝ :=
        (Finset.univ.sum (fun i : Fin p => x (.inl i))) +
          Finset.univ.sum (fun h : Fin blocks =>
            Finset.univ.sum (fun i : Fin (size h) => entry x h i i))
      let degree (g : G) : ℕ :=
        match g with
        | .inl _ => 1
        | .inr (.inl _) => 1
        | .inr (.inr ⟨_, indices⟩) => indices.card
      let generator (g : G) (x : I → ℝ) : ℝ :=
        match g with
        | .inl _ => weight x
        | .inr (.inl i) => x (.inl i)
        | .inr (.inr ⟨h, indices⟩) =>
          Matrix.det (fun i j : {i : Fin (size h) // i ∈ indices} =>
            entry x h i.val j.val)
      let jordanSquare (x : I → ℝ) (i : I) : ℝ :=
        match i with
        | .inl i => x (.inl i) ^ 2
        | .inr ⟨h, ij⟩ =>
          let i := ij.val.1
          let j := ij.val.2
          let v := Finset.univ.sum (fun k => entry x h i k * entry x h k j)
          if i = j then v else Real.sqrt 2 * v
      0 < p + Finset.univ.sum size → compare I G weight degree generator jordanSquare
    (∀ (p blocks : ℕ) (spatial : Fin blocks → ℕ), lorentz p blocks spatial) ∧
    (∀ (p blocks : ℕ) (size : Fin blocks → ℕ), semidefinite p blocks size)
