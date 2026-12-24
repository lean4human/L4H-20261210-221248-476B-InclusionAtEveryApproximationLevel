import Target

private def IsHomog (I : Type) [Fintype I] (d : ℕ) (f : (I → ℝ) → ℝ) : Prop :=
  ∃ (support : Finset (I → ℕ)) (coefficient : (I → ℕ) → ℝ),
    (∀ α ∈ support, Finset.univ.sum α = d) ∧
    ∀ x, f x = support.sum (fun α =>
      coefficient α * Finset.univ.prod (fun i => x i ^ α i))

private def IsHomogSOS (I : Type) [Fintype I] (d : ℕ) (f : (I → ℝ) → ℝ) : Prop :=
  ∃ (count : ℕ) (factor : Fin count → (I → ℝ) → ℝ),
    (∀ s, IsHomog I d (factor s)) ∧
    ∀ x, f x = Finset.univ.sum (fun s => factor s x ^ 2)

private lemma isHomog_congr {I : Type} [Fintype I] {d : ℕ} {f g : (I → ℝ) → ℝ}
    (hf : IsHomog I d f) (hfg : ∀ x, f x = g x) : IsHomog I d g := by
  rcases hf with ⟨s, c, hdeg, heval⟩
  exact ⟨s, c, hdeg, fun x => by rw [← hfg x, heval x]⟩

private lemma isHomogSOS_congr {I : Type} [Fintype I] {d : ℕ} {f g : (I → ℝ) → ℝ}
    (hf : IsHomogSOS I d f) (hfg : ∀ x, f x = g x) : IsHomogSOS I d g := by
  rcases hf with ⟨cnt, fac, hhom, heval⟩
  exact ⟨cnt, fac, hhom, fun x => by rw [← hfg x, heval x]⟩

private lemma isHomog_zero (I : Type) [Fintype I] (d : ℕ) :
    IsHomog I d (fun _ => 0) :=
  ⟨∅, fun _ => 0, by simp, fun _ => by simp⟩

private lemma isHomog_monomial {I : Type} [Fintype I] {d : ℕ} (c : ℝ) (α : I → ℕ)
    (hα : Finset.univ.sum α = d) :
    IsHomog I d (fun x => c * Finset.univ.prod (fun i => x i ^ α i)) :=
  ⟨{α}, fun _ => c, by simpa using hα, fun _ => by simp⟩

private lemma isHomog_const (I : Type) [Fintype I] (c : ℝ) :
    IsHomog I 0 (fun _ => c) := by
  refine isHomog_congr (isHomog_monomial c (fun _ => 0) (by simp)) ?_
  intro x; simp

private lemma isHomog_coord (I : Type) [Fintype I] (i : I) :
    IsHomog I 1 (fun x => x i) := by
  classical
  have hsum : Finset.univ.sum (Pi.single i (1 : ℕ)) = 1 := by simp
  refine isHomog_congr (isHomog_monomial (1 : ℝ) (Pi.single i 1) hsum) ?_
  intro x
  simp only [one_mul]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isHomog_smul {I : Type} [Fintype I] {d : ℕ} {f : (I → ℝ) → ℝ}
    (c : ℝ) (hf : IsHomog I d f) : IsHomog I d (fun x => c * f x) := by
  rcases hf with ⟨s, coeff, hdeg, heval⟩
  refine ⟨s, fun α => c * coeff α, hdeg, fun x => ?_⟩
  dsimp only
  rw [heval x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

private lemma isHomog_add {I : Type} [Fintype I] {d : ℕ} {f g : (I → ℝ) → ℝ}
    (hf : IsHomog I d f) (hg : IsHomog I d g) : IsHomog I d (fun x => f x + g x) := by
  classical
  rcases hf with ⟨s1, c1, hd1, he1⟩
  rcases hg with ⟨s2, c2, hd2, he2⟩
  refine ⟨s1 ∪ s2, fun α => (if α ∈ s1 then c1 α else 0) + (if α ∈ s2 then c2 α else 0), ?_, ?_⟩
  · intro α hα
    rcases Finset.mem_union.mp hα with h1 | h2
    · exact hd1 α h1
    · exact hd2 α h2
  · intro x
    dsimp only
    rw [he1 x, he2 x]
    have h1 : s1.sum (fun α => c1 α * Finset.univ.prod (fun i => x i ^ α i)) =
        (s1 ∪ s2).sum (fun α => (if α ∈ s1 then c1 α else 0) *
          Finset.univ.prod (fun i => x i ^ α i)) := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun α hα => by simp [hα]
      · intro α _ hα; simp [hα]
    have h2 : s2.sum (fun α => c2 α * Finset.univ.prod (fun i => x i ^ α i)) =
        (s1 ∪ s2).sum (fun α => (if α ∈ s2 then c2 α else 0) *
          Finset.univ.prod (fun i => x i ^ α i)) := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun α hα => by simp [hα]
      · intro α _ hα; simp [hα]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by ring

private lemma isHomog_sub {I : Type} [Fintype I] {d : ℕ} {f g : (I → ℝ) → ℝ}
    (hf : IsHomog I d f) (hg : IsHomog I d g) : IsHomog I d (fun x => f x - g x) := by
  refine isHomog_congr (isHomog_add hf (isHomog_smul (-1) hg)) fun x => by ring

private lemma isHomog_sum {I : Type} [Fintype I] {α : Type*} {d : ℕ}
    (s : Finset α) (f : α → (I → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsHomog I d (f a)) :
    IsHomog I d (fun x => s.sum (fun a => f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_zero I d
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine isHomog_congr (isHomog_add h1 h2) fun x => ?_
    simp [Finset.sum_insert ha]

private lemma isHomog_mul {I : Type} [Fintype I] {d1 d2 : ℕ} {f g : (I → ℝ) → ℝ}
    (hf : IsHomog I d1 f) (hg : IsHomog I d2 g) :
    IsHomog I (d1 + d2) (fun x => f x * g x) := by
  rcases hf with ⟨s1, c1, hd1, he1⟩
  rcases hg with ⟨s2, c2, hd2, he2⟩
  have hmain : IsHomog I (d1 + d2) (fun x =>
      s1.sum (fun α => s2.sum (fun β =>
        (c1 α * c2 β) * Finset.univ.prod (fun i => x i ^ ((α + β) i))))) := by
    refine isHomog_sum s1 _ fun α hα => isHomog_sum s2 _ fun β hβ => ?_
    refine isHomog_monomial (c1 α * c2 β) (α + β) ?_
    simp [Pi.add_apply, Finset.sum_add_distrib, hd1 α hα, hd2 β hβ]
  refine isHomog_congr hmain fun x => ?_
  rw [he1 x, he2 x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hprod : Finset.univ.prod (fun i => x i ^ ((α + β) i)) =
      Finset.univ.prod (fun i => x i ^ α i) * Finset.univ.prod (fun i => x i ^ β i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Pi.add_apply, pow_add]
  rw [hprod]; ring

private lemma isHomog_pow {I : Type} [Fintype I] {d : ℕ} {f : (I → ℝ) → ℝ}
    (hf : IsHomog I d f) (k : ℕ) : IsHomog I (d * k) (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using isHomog_const I 1
  | succ k ih =>
    have h := isHomog_mul ih hf
    have hd : d * k + d = d * (k + 1) := by ring
    rw [hd] at h
    exact isHomog_congr h fun x => by rw [pow_succ]

private lemma isHomog_prod {I : Type} [Fintype I] {α : Type*}
    (s : Finset α) (deg : α → ℕ) (f : α → (I → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsHomog I (deg a) (f a)) :
    IsHomog I (s.sum deg) (fun x => s.prod (fun a => f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_const I 1
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hmul := isHomog_mul h1 h2
    rw [← Finset.sum_insert ha] at hmul
    exact isHomog_congr hmul fun x => by simp [Finset.prod_insert ha]

private lemma isHomog_comp_deg2 {I : Type} [Fintype I] {d : ℕ}
    {f : (I → ℝ) → ℝ} {φ : (I → ℝ) → I → ℝ}
    (hf : IsHomog I d f) (hφ : ∀ i : I, IsHomog I 2 (fun x => φ x i)) :
    IsHomog I (2 * d) (fun x => f (φ x)) := by
  rcases hf with ⟨s, c, hdeg, heval⟩
  have hmain : IsHomog I (2 * d) (fun x =>
      s.sum (fun α => c α * Finset.univ.prod (fun i => φ x i ^ α i))) := by
    refine isHomog_sum s _ fun α hα => isHomog_smul (c α) ?_
    have hp := isHomog_prod (Finset.univ : Finset I) (fun i => 2 * α i)
      (fun i x => φ x i ^ α i) (fun i _ => isHomog_pow (hφ i) (α i))
    have hd : Finset.univ.sum (fun i => 2 * α i) = 2 * d := by
      rw [← Finset.mul_sum, hdeg α hα]
    rw [hd] at hp
    exact hp
  exact isHomog_congr hmain fun x => (heval (φ x)).symm

private lemma isHomogSOS_zero (I : Type) [Fintype I] (d : ℕ) :
    IsHomogSOS I d (fun _ => 0) :=
  ⟨0, Fin.elim0, fun s => Fin.elim0 s, fun _ => by simp⟩

private lemma isHomogSOS_one (I : Type) [Fintype I] :
    IsHomogSOS I 0 (fun _ => 1) :=
  ⟨1, fun _ _ => 1, fun _ => isHomog_const I 1, fun _ => by simp⟩

private lemma isHomogSOS_sq {I : Type} [Fintype I] {d : ℕ} {f : (I → ℝ) → ℝ}
    (hf : IsHomog I d f) : IsHomogSOS I d (fun x => f x ^ 2) :=
  ⟨1, fun _ => f, fun _ => hf, fun _ => by simp⟩

private lemma isHomogSOS_add {I : Type} [Fintype I] {d : ℕ} {f g : (I → ℝ) → ℝ}
    (hf : IsHomogSOS I d f) (hg : IsHomogSOS I d g) :
    IsHomogSOS I d (fun x => f x + g x) := by
  rcases hf with ⟨c1, f1, h1, he1⟩
  rcases hg with ⟨c2, f2, h2, he2⟩
  refine ⟨c1 + c2, Fin.addCases f1 f2, ?_, ?_⟩
  · intro s
    refine Fin.addCases (fun i => ?_) (fun j => ?_) s
    · simpa using h1 i
    · simpa using h2 j
  · intro x
    dsimp only
    rw [he1 x, he2 x, Fin.sum_univ_add]
    simp

private lemma isHomogSOS_sum {I : Type} [Fintype I] {α : Type*} {d : ℕ}
    (s : Finset α) (f : α → (I → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsHomogSOS I d (f a)) :
    IsHomogSOS I d (fun x => s.sum (fun a => f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogSOS_zero I d
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine isHomogSOS_congr (isHomogSOS_add h1 h2) fun x => ?_
    simp [Finset.sum_insert ha]

private lemma isHomogSOS_mul {I : Type} [Fintype I] {d1 d2 : ℕ} {f g : (I → ℝ) → ℝ}
    (hf : IsHomogSOS I d1 f) (hg : IsHomogSOS I d2 g) :
    IsHomogSOS I (d1 + d2) (fun x => f x * g x) := by
  rcases hf with ⟨c1, f1, h1, he1⟩
  rcases hg with ⟨c2, f2, h2, he2⟩
  have hmain : IsHomogSOS I (d1 + d2) (fun x =>
      Finset.univ.sum (fun a : Fin c1 => Finset.univ.sum (fun b : Fin c2 =>
        (f1 a x * f2 b x) ^ 2))) :=
    isHomogSOS_sum Finset.univ _ fun a _ =>
      isHomogSOS_sum Finset.univ _ fun b _ =>
        isHomogSOS_sq (isHomog_mul (h1 a) (h2 b))
  refine isHomogSOS_congr hmain fun x => ?_
  rw [he1 x, he2 x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma isHomogSOS_prod {I : Type} [Fintype I] {α : Type*}
    (s : Finset α) (deg : α → ℕ) (f : α → (I → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsHomogSOS I (deg a) (f a)) :
    IsHomogSOS I (s.sum deg) (fun x => s.prod (fun a => f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogSOS_one I
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hmul := isHomogSOS_mul h1 h2
    rw [← Finset.sum_insert ha] at hmul
    exact isHomogSOS_congr hmul fun x => by simp [Finset.prod_insert ha]

private lemma compare_of_generators
    (I : Type) [Fintype I] (G : Type)
    (weight : (I → ℝ) → ℝ) (degree : G → ℕ)
    (generator : G → (I → ℝ) → ℝ)
    (jordanSquare : (I → ℝ) → I → ℝ)
    (h_weight : ∀ x, weight (jordanSquare x) = Finset.univ.sum (fun i => x i ^ 2))
    (h_js : ∀ i : I, IsHomog I 2 (fun x => jordanSquare x i))
    (h_gen : ∀ g : G, IsHomogSOS I (degree g) (fun x => generator g (jordanSquare x))) :
    ∀ (r : ℕ) (A : Matrix I I ℝ), (∀ i j, A i j = A j i) →
      (∃ (count : ℕ) (length : Fin count → ℕ)
          (index : (s : Fin count) → Fin (length s) → G)
          (halfDegree : Fin count → ℕ) (factor : Fin count → (I → ℝ) → ℝ),
        (∀ s, 2 * halfDegree s +
          Finset.univ.sum (fun j => degree (index s j)) = r + 2) ∧
        (∀ s, IsHomog I (halfDegree s) (factor s)) ∧
        (∀ x, weight x ^ r *
            Finset.univ.sum (fun i => Finset.univ.sum (fun j => x i * A i j * x j)) =
          Finset.univ.sum (fun s => factor s x ^ 2 *
            Finset.univ.prod (fun j => generator (index s j) x)))) →
      IsHomogSOS I (r + 2) (fun x =>
        (Finset.univ.sum (fun i => x i ^ 2)) ^ r *
          Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
            jordanSquare x i * A i j * jordanSquare x j))) := by
  intro r A _ hcert
  rcases hcert with ⟨cnt, len, idx, hd, fac, hdeg, hhom, heq⟩
  have hmain : IsHomogSOS I (r + 2) (fun x =>
      Finset.univ.sum (fun s : Fin cnt =>
        fac s (jordanSquare x) ^ 2 *
          Finset.univ.prod (fun j : Fin (len s) => generator (idx s j) (jordanSquare x)))) := by
    refine isHomogSOS_sum Finset.univ _ fun s _ => ?_
    have h1 : IsHomogSOS I (2 * hd s) (fun x => fac s (jordanSquare x) ^ 2) :=
      isHomogSOS_sq (isHomog_comp_deg2 (hhom s) h_js)
    have h2 : IsHomogSOS I (Finset.univ.sum (fun j => degree (idx s j)))
        (fun x => Finset.univ.prod (fun j => generator (idx s j) (jordanSquare x))) :=
      isHomogSOS_prod Finset.univ (fun j => degree (idx s j))
        (fun j x => generator (idx s j) (jordanSquare x))
        (fun j _ => h_gen (idx s j))
    have h3 := isHomogSOS_mul h1 h2
    rw [hdeg s] at h3
    exact h3
  refine isHomogSOS_congr hmain fun x => ?_
  rw [← heq (jordanSquare x), h_weight x]

private lemma det_mul_transpose_eq_sum_sq
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    (B * B.transpose).det =
      ((Finset.univ : Finset n).powersetCard (Fintype.card m)).sum (fun S =>
        if hS : S.card = Fintype.card m then
          let e : m ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [hS])
          (Matrix.of (fun i j : m => B i (e j).val)).det ^ 2
        else 0) := by
  classical
  have h1 : (B * B.transpose).det =
      Finset.univ.sum (fun f : m → n =>
        (Finset.univ.prod (fun i : m => B i (f i))) *
          (Matrix.of (fun i j : m => B i (f j))).det) := by
    rw [Matrix.det_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    rw [Finset.prod_mul_distrib]
    ring
  rw [h1]
  have h2 : Finset.univ.sum (fun f : m → n =>
      (Finset.univ.prod (fun i : m => B i (f i))) *
        (Matrix.of (fun i j : m => B i (f j))).det) =
      (Finset.univ.filter (fun f : m → n => Function.Injective f)).sum (fun f =>
        (Finset.univ.prod (fun i : m => B i (f i))) *
          (Matrix.of (fun i j : m => B i (f j))).det) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun f : m → n => Function.Injective f) Finset.univ)]
    intro f _ hf
    have hnotinj : ¬ Function.Injective f := by simpa using hf
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i, j, hij, hne⟩
    have hdet : (Matrix.of (fun r c : m => B r (f c))).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by simp [hij])
    simp [hdet]
  rw [h2]
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : m → n => Function.Injective f),
      Finset.univ.image f ∈ (Finset.univ : Finset n).powersetCard (Fintype.card m) := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hSmem => ?_
  have hScard : S.card = Fintype.card m := (Finset.mem_powersetCard.mp hSmem).2
  simp only [hScard, ↓reduceDIte]
  set e : m ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [hScard])
  set M : Matrix m m ℝ := Matrix.of (fun i j : m => B i (e j).val)
  let φ : Equiv.Perm m → (m → n) := fun τ i => (e (τ i)).val
  have hφ_mem : ∀ τ : Equiv.Perm m,
      φ τ ∈ (Finset.univ.filter (fun f : m → n => Function.Injective f)).filter
        (fun f => Finset.univ.image f = S) := by
    intro τ
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro i j hij
      exact τ.injective (e.injective (Subtype.ext hij))
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
      constructor
      · rintro ⟨i, rfl⟩; exact (e (τ i)).property
      · intro hx
        refine ⟨τ.symm (e.symm ⟨x, hx⟩), ?_⟩
        simp
  have hφ_inj : Function.Injective φ := by
    intro τ1 τ2 hτ
    ext i
    have hi := congr_fun hτ i
    exact e.injective (Subtype.ext hi)
  have hφ_surj : ∀ f ∈ (Finset.univ.filter (fun f : m → n => Function.Injective f)).filter
      (fun f => Finset.univ.image f = S), ∃ τ : Equiv.Perm m, φ τ = f := by
    intro f hf
    rw [Finset.mem_filter, Finset.mem_filter] at hf
    rcases hf with ⟨⟨_, hinj⟩, himg⟩
    have hfS : ∀ i : m, f i ∈ S := fun i => by
      rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    let g : m → m := fun i => e.symm ⟨f i, hfS i⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have h1 : (⟨f i, hfS i⟩ : {x // x ∈ S}) = ⟨f j, hfS j⟩ := e.symm.injective hij
      exact hinj (congr_arg Subtype.val h1)
    let τ : Equiv.Perm m := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨τ, ?_⟩
    ext i
    change (e (e.symm ⟨f i, hfS i⟩)).val = f i
    simp
  have hsum_eq :
      ((Finset.univ.filter (fun f : m → n => Function.Injective f)).filter
        (fun f => Finset.univ.image f = S)).sum (fun f =>
          (Finset.univ.prod (fun i : m => B i (f i))) *
            (Matrix.of (fun i j : m => B i (f j))).det) =
      Finset.univ.sum (fun τ : Equiv.Perm m =>
        (Finset.univ.prod (fun i : m => B i (φ τ i))) *
          (Matrix.of (fun i j : m => B i (φ τ j))).det) := by
    symm
    refine Finset.sum_nbij φ (fun τ _ => hφ_mem τ) (fun τ1 _ τ2 _ h => hφ_inj h) ?_ (fun _ _ => rfl)
    intro f hf
    rcases hφ_surj f hf with ⟨τ, rfl⟩
    exact ⟨τ, Finset.mem_univ τ, rfl⟩
  rw [hsum_eq]
  have hdet_perm : ∀ τ : Equiv.Perm m,
      (Matrix.of (fun i j : m => B i (φ τ j))).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * M.det := by
    intro τ
    rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
    have hbij : Finset.univ.sum (fun σ : Equiv.Perm m =>
        Equiv.Perm.sign σ • Finset.univ.prod (fun i : m => B (σ i) (φ τ i))) =
        Finset.univ.sum (fun σ : Equiv.Perm m =>
          Equiv.Perm.sign (σ * τ) • Finset.univ.prod (fun i : m => B ((σ * τ) i) (φ τ i))) := by
      symm
      exact Equiv.sum_comp (Equiv.mulRight τ)
        (fun σ => Equiv.Perm.sign σ • Finset.univ.prod (fun i : m => B (σ i) (φ τ i)))
    simp only [Matrix.of_apply]
    rw [hbij]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod : Finset.univ.prod (fun i : m => B ((σ * τ) i) (φ τ i)) =
        Finset.univ.prod (fun j : m => M (σ j) j) := by
      exact Equiv.prod_comp τ (fun j => M (σ j) j)
    rw [hprod, map_mul]
    simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    ring
  simp_rw [hdet_perm]
  have hfactor : Finset.univ.sum (fun τ : Equiv.Perm m =>
      (Finset.univ.prod (fun i : m => B i (φ τ i))) *
        (((Equiv.Perm.sign τ : ℤ) : ℝ) * M.det)) =
      (Finset.univ.sum (fun τ : Equiv.Perm m =>
        Equiv.Perm.sign τ • Finset.univ.prod (fun i : m => M.transpose (τ i) i))) * M.det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, φ, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hfactor, ← Matrix.det_apply, Matrix.det_transpose, sq]

private lemma isHomogSOS_det_mul_transpose
    {I : Type} [Fintype I]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : (I → ℝ) → Matrix m n ℝ)
    (hB : ∀ i k, IsHomog I 1 (fun x => B x i k)) :
    IsHomogSOS I (Fintype.card m) (fun x => (B x * (B x).transpose).det) := by
  refine isHomogSOS_congr ?_ (fun x => (det_mul_transpose_eq_sum_sq (B x)).symm)
  refine isHomogSOS_sum ((Finset.univ : Finset n).powersetCard (Fintype.card m)) _ fun S _ => ?_
  by_cases hS : S.card = Fintype.card m
  · have hstep : IsHomogSOS I (Fintype.card m) (fun x =>
        let e : m ≃ {y // y ∈ S} := Fintype.equivOfCardEq (by simp [hS])
        (Matrix.of (fun i j : m => B x i (e j).val)).det ^ 2) := by
      set e : m ≃ {y // y ∈ S} := Fintype.equivOfCardEq (by simp [hS])
      refine isHomogSOS_sq ?_
      have hdet_hom : IsHomog I (Fintype.card m) (fun x =>
          Finset.univ.sum (fun σ : Equiv.Perm m =>
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              Finset.univ.prod (fun i : m => B x (σ i) (e i).val))) := by
        refine isHomog_sum Finset.univ _ fun σ _ => isHomog_smul _ ?_
        have hp := isHomog_prod (Finset.univ : Finset m) (fun _ => 1)
          (fun i x => B x (σ i) (e i).val) (fun i _ => hB (σ i) (e i).val)
        simpa using hp
      refine isHomog_congr hdet_hom fun x => ?_
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    refine isHomogSOS_congr hstep fun x => ?_
    simp [hS]
  · refine isHomogSOS_congr (isHomogSOS_zero I (Fintype.card m)) fun x => ?_
    simp [hS]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  constructor
  · intro p blocks spatial
    dsimp only
    intro _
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
    have h_weight : ∀ x, weight (jordanSquare x) = Finset.univ.sum (fun i : I => x i ^ 2) := by
      intro x
      change Finset.univ.sum (linear (jordanSquare x)) = _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      congr 1
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_sum_type]
      simp [jordanSquare, time, tail]
    have h_js : ∀ i : I, IsHomog I 2 (fun x => jordanSquare x i) := by
      intro i
      rcases i with i | ⟨h, u | j⟩
      · simpa [jordanSquare, sq] using
          isHomog_mul (isHomog_coord I (.inl i)) (isHomog_coord I (.inl i))
      · refine isHomog_add ?_ (isHomog_sum Finset.univ _ fun j _ => ?_)
        · simpa [time, sq] using
            isHomog_mul (isHomog_coord I (.inr ⟨h, .inl ()⟩)) (isHomog_coord I (.inr ⟨h, .inl ()⟩))
        · simpa [tail, sq] using
            isHomog_mul (isHomog_coord I (.inr ⟨h, .inr j⟩)) (isHomog_coord I (.inr ⟨h, .inr j⟩))
      · have hmul := isHomog_smul (2 : ℝ)
          (isHomog_mul (isHomog_coord I (.inr ⟨h, .inl ()⟩)) (isHomog_coord I (.inr ⟨h, .inr j⟩)))
        exact isHomog_congr hmul fun x => by dsimp [jordanSquare, time, tail]; ring
    have h_gen : ∀ g : G, IsHomogSOS I (degree g) (fun x => generator g (jordanSquare x)) := by
      intro g
      rcases g with _ | (i | h) | h
      · refine isHomogSOS_congr
          (isHomogSOS_sum (Finset.univ : Finset I) (fun i x => x i ^ 2)
            (fun i _ => isHomogSOS_sq (isHomog_coord I i)))
          fun x => (h_weight x).symm
      · exact isHomogSOS_sq (isHomog_coord I (.inl i))
      · refine isHomogSOS_add (isHomogSOS_sq (isHomog_coord I (.inr ⟨h, .inl ()⟩)))
          (isHomogSOS_sum Finset.univ _ fun j _ =>
            isHomogSOS_sq (isHomog_coord I (.inr ⟨h, .inr j⟩)))
      · have hdiff : IsHomog I 2 (fun x =>
            time x h ^ 2 - Finset.univ.sum (fun j => tail x h j ^ 2)) := by
          refine isHomog_sub ?_ (isHomog_sum Finset.univ _ fun j _ => ?_)
          · simpa [time, sq] using
              isHomog_mul (isHomog_coord I (.inr ⟨h, .inl ()⟩)) (isHomog_coord I (.inr ⟨h, .inl ()⟩))
          · simpa [tail, sq] using
              isHomog_mul (isHomog_coord I (.inr ⟨h, .inr j⟩)) (isHomog_coord I (.inr ⟨h, .inr j⟩))
        refine isHomogSOS_congr (isHomogSOS_sq hdiff) fun x => ?_
        dsimp only [generator, time, tail, jordanSquare]
        have hsum : Finset.univ.sum (fun j : Fin (spatial h) =>
            (2 * x (.inr ⟨h, .inl ()⟩) * x (.inr ⟨h, .inr j⟩)) ^ 2) =
            4 * x (.inr ⟨h, .inl ()⟩) ^ 2 *
              Finset.univ.sum (fun j : Fin (spatial h) => x (.inr ⟨h, .inr j⟩) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        ring
    exact compare_of_generators I G weight degree generator jordanSquare h_weight h_js h_gen
  · intro p blocks size
    dsimp only
    intro _
    let Upper (h : Fin blocks) := {ij : Fin (size h) × Fin (size h) // ij.1 ≤ ij.2}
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
    have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
    have h_entry_symm : ∀ x h i j, entry x h i j = entry x h j i := by
      intro x h i j
      dsimp only [entry]
      by_cases hij : i ≤ j
      · by_cases heq : i = j
        · subst heq; simp
        · have hlt : i < j := lt_of_le_of_ne hij heq
          have hnot : ¬ j ≤ i := not_le.mpr hlt
          simp [hij, heq, hnot]
      · have hlt : j < i := lt_of_not_ge hij
        have hle : j ≤ i := le_of_lt hlt
        have hne : j ≠ i := ne_of_lt hlt
        simp [hij, hle, hne]
    have h_entry_js : ∀ x h i j,
        entry (jordanSquare x) h i j =
          Finset.univ.sum (fun k : Fin (size h) => entry x h i k * entry x h k j) := by
      intro x h i j
      dsimp only [entry]
      by_cases hij : i ≤ j
      · by_cases heq : i = j
        · subst heq; simp only [hij, ↓reduceDIte, ↓reduceIte, jordanSquare]; rfl
        · simp only [hij, ↓reduceDIte, heq, ↓reduceIte, jordanSquare]
          rw [mul_div_cancel_left₀ _ hsqrt2]
      · have hne : j ≠ i := ne_of_lt (lt_of_not_ge hij)
        simp only [hij, ↓reduceDIte, jordanSquare, hne, ↓reduceIte]
        rw [mul_div_cancel_left₀ _ hsqrt2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h_entry_symm x h j k, h_entry_symm x h k i, mul_comm]
    have h_block_sq : ∀ x h,
        Finset.univ.sum (fun i : Fin (size h) => entry (jordanSquare x) h i i) =
          Finset.univ.sum (fun ij : Upper h => x (.inr ⟨h, ij⟩) ^ 2) := by
      intro x h
      have h1 : Finset.univ.sum (fun i : Fin (size h) => entry (jordanSquare x) h i i) =
          Finset.univ.sum (fun q : Fin (size h) × Fin (size h) => entry x h q.1 q.2 ^ 2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h_entry_js]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h_entry_symm x h k i, sq]
      rw [h1]
      let P := Fin (size h) × Fin (size h)
      have hsplit1 : Finset.univ.sum (fun q : P => entry x h q.1 q.2 ^ 2) =
          (Finset.univ.filter (fun q : P => q.1 ≤ q.2)).sum (fun q => entry x h q.1 q.2 ^ 2) +
          (Finset.univ.filter (fun q : P => ¬ q.1 ≤ q.2)).sum (fun q => entry x h q.1 q.2 ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : P => q.1 ≤ q.2) _).symm
      have hnotle : Finset.univ.filter (fun q : P => ¬ q.1 ≤ q.2) =
          Finset.univ.filter (fun q : P => q.2 < q.1) := by
        ext q; simp [not_le]
      have hsplit2 : (Finset.univ.filter (fun q : P => q.1 ≤ q.2)).sum (fun q => entry x h q.1 q.2 ^ 2) =
          ((Finset.univ.filter (fun q : P => q.1 ≤ q.2)).filter (fun q => q.1 = q.2)).sum
            (fun q => entry x h q.1 q.2 ^ 2) +
          ((Finset.univ.filter (fun q : P => q.1 ≤ q.2)).filter (fun q => ¬ q.1 = q.2)).sum
            (fun q => entry x h q.1 q.2 ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not _ (fun q : P => q.1 = q.2) _).symm
      have hf_eq : (Finset.univ.filter (fun q : P => q.1 ≤ q.2)).filter (fun q => q.1 = q.2) =
          Finset.univ.filter (fun q : P => q.1 = q.2) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩
      have hf_lt : (Finset.univ.filter (fun q : P => q.1 ≤ q.2)).filter (fun q => ¬ q.1 = q.2) =
          Finset.univ.filter (fun q : P => q.1 < q.2) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_iff_le_and_ne]
      have hswap : (Finset.univ.filter (fun q : P => q.2 < q.1)).sum (fun q => entry x h q.1 q.2 ^ 2) =
          (Finset.univ.filter (fun q : P => q.1 < q.2)).sum (fun q => entry x h q.1 q.2 ^ 2) := by
        refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
        · intro q hq; simpa using hq
        · intro q1 _ q2 _ hq; exact Prod.swap_injective hq
        · intro q hq; exact ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩
        · intro q _; simp only [Prod.swap]; rw [h_entry_symm]
      rw [hsplit1, hnotle, hsplit2, hf_eq, hf_lt, hswap, add_assoc, ← two_mul]
      symm
      have hbij : Finset.univ.sum (fun ij : Upper h => x (.inr ⟨h, ij⟩) ^ 2) =
          (Finset.univ.filter (fun q : P => q.1 ≤ q.2)).sum
            (fun q => if hq : q.1 ≤ q.2 then x (.inr ⟨h, ⟨q, hq⟩⟩) ^ 2 else 0) := by
        refine Finset.sum_nbij (fun ij : Upper h => ij.val) ?_ ?_ ?_ ?_
        · intro ij _; simp [ij.property]
        · intro ij1 _ ij2 _ h12; exact Subtype.ext h12
        · intro q hq
          have hle : q.1 ≤ q.2 := (Finset.mem_filter.mp hq).2
          exact ⟨⟨q, hle⟩, Finset.mem_univ _, rfl⟩
        · intro ij _; simp [ij.property]
      rw [hbij]
      have hsplit3 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun q : P => q.1 ≤ q.2))
        (fun q : P => q.1 = q.2)
        (fun q => if hq : q.1 ≤ q.2 then x (.inr ⟨h, ⟨q, hq⟩⟩) ^ 2 else 0)).symm
      rw [hsplit3, hf_eq, hf_lt]
      congr 1
      · refine Finset.sum_congr rfl fun q hq => ?_
        rcases q with ⟨q1, q2⟩
        have heq : q1 = q2 := (Finset.mem_filter.mp hq).2
        subst heq
        simp [entry]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        have hle : q.1 ≤ q.2 := le_of_lt hlt
        have hne : q.1 ≠ q.2 := ne_of_lt hlt
        simp only [hle, ↓reduceDIte, entry, hne, ↓reduceIte]
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    have h_weight : ∀ x, weight (jordanSquare x) = Finset.univ.sum (fun i : I => x i ^ 2) := by
      intro x
      dsimp only [weight]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun h _ => h_block_sq x h
    have h_entry_homog : ∀ h i j, IsHomog I 1 (fun x => entry x h i j) := by
      intro h i j
      dsimp only [entry]
      by_cases hij : i ≤ j
      · by_cases heq : i = j
        · simpa [hij, heq] using isHomog_coord I (.inr ⟨h, ⟨(i, j), hij⟩⟩)
        · have hs := isHomog_smul ((Real.sqrt 2)⁻¹)
            (isHomog_coord I (.inr ⟨h, ⟨(i, j), hij⟩⟩))
          exact isHomog_congr hs fun x => by simp [hij, heq, div_eq_inv_mul]
      · have hs := isHomog_smul ((Real.sqrt 2)⁻¹)
          (isHomog_coord I (.inr ⟨h, ⟨(j, i), le_of_lt (lt_of_not_ge hij)⟩⟩))
        exact isHomog_congr hs fun x => by simp [hij, div_eq_inv_mul]
    have h_js : ∀ i : I, IsHomog I 2 (fun x => jordanSquare x i) := by
      intro i
      rcases i with i | ⟨h, ij⟩
      · simpa [jordanSquare, sq] using
          isHomog_mul (isHomog_coord I (.inl i)) (isHomog_coord I (.inl i))
      · have hv : IsHomog I 2 (fun x =>
            Finset.univ.sum (fun k => entry x h ij.val.1 k * entry x h k ij.val.2)) :=
          isHomog_sum Finset.univ _ fun k _ =>
            isHomog_mul (h_entry_homog h ij.val.1 k) (h_entry_homog h k ij.val.2)
        dsimp only [jordanSquare]
        split_ifs
        · exact hv
        · exact isHomog_smul (Real.sqrt 2) hv
    have h_gen : ∀ g : G, IsHomogSOS I (degree g) (fun x => generator g (jordanSquare x)) := by
      intro g
      rcases g with _ | i | ⟨h, indices⟩
      · refine isHomogSOS_congr
          (isHomogSOS_sum (Finset.univ : Finset I) (fun i x => x i ^ 2)
            (fun i _ => isHomogSOS_sq (isHomog_coord I i)))
          fun x => (h_weight x).symm
      · exact isHomogSOS_sq (isHomog_coord I (.inl i))
      · dsimp only [degree, generator]
        let B : (I → ℝ) → Matrix {i : Fin (size h) // i ∈ indices} (Fin (size h)) ℝ :=
          fun x i k => entry x h i.val k
        have hSOS := isHomogSOS_det_mul_transpose B (fun i k => h_entry_homog h i.val k)
        rw [Fintype.card_coe] at hSOS
        refine isHomogSOS_congr hSOS fun x => ?_
        congr 1
        ext i j
        rw [Matrix.mul_apply, h_entry_js]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply]
        dsimp only [B]
        rw [h_entry_symm x h j.val k]
    exact compare_of_generators I G weight degree generator jordanSquare h_weight h_js h_gen
