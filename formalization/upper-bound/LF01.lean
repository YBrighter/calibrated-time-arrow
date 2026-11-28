import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Module
namespace LF01

abbrev Vec (ι : Type*) := ι → ℝ
abbrev Op (ι : Type*) := Vec ι →ₗ[ℝ] Vec ι

def root {ι : Type*} : Vec ι := fun _ => 1

noncomputable def diag {ι : Type*} (e : Vec ι) : Op ι where
  toFun x := fun i => e i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

@[simp] theorem diag_apply {ι : Type*} (e x : Vec ι) (i : ι) : diag e x i = e i * x i := rfl

noncomputable def word {ι α : Type*} (E : α → Vec ι) (K : Op ι) : List α → Vec ι
  | [] => root
  | a :: w => diag (E a) (K (word E K w))

noncomputable def obs {ι α : Type*} (E : α → Vec ι) (K : Op ι) (j : ℕ) : Submodule ℝ (Vec ι) :=
  Submodule.span ℝ {x | ∃ w : List α, w.length ≤ j ∧ word E K w = x}

theorem word_mem {ι α : Type*} (E : α → Vec ι) (K : Op ι) {j : ℕ} (w : List α)
    (hw : w.length ≤ j) : word E K w ∈ obs E K j :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem root_mem {ι α : Type*} (E : α → Vec ι) (K : Op ι) (j : ℕ) : root ∈ obs E K j :=
  word_mem E K [] (Nat.zero_le j)

theorem obs_mono {ι α : Type*} (E : α → Vec ι) (K : Op ι) {j k : ℕ} (h : j ≤ k) :
    obs E K j ≤ obs E K k := by
  apply Submodule.span_le.mpr
  rintro x ⟨w, hw, rfl⟩
  exact word_mem E K w (hw.trans h)

theorem step_mem {ι α : Type*} (E : α → Vec ι) (K : Op ι) (j : ℕ) (a : α)
    {x : Vec ι} (hx : x ∈ obs E K j) : diag (E a) (K x) ∈ obs E K (j+1) := by
  apply Submodule.span_induction (p := fun x _ => diag (E a) (K x) ∈ obs E K (j+1)) _ _ _ _ hx
  · rintro x ⟨w, hw, rfl⟩
    exact word_mem E K (a :: w) (by simp; omega)
  · simp
  · intro x y _ _ hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    simp only [map_smul]
    exact Submodule.smul_mem _ c hx

theorem sum_diag {ι α : Type*} [Fintype α] (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (x : Vec ι) : ∑ a, diag (E a) x = x := by
  ext i
  simp only [Finset.sum_apply, diag_apply, ← Finset.sum_mul, hE, one_mul]

-- Direct coordinate-separation argument: no generic linear combination or Vandermonde API needed.
theorem invariant_full {ι α : Type*} [Fintype ι] (E : α → Vec ι)
    (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (S : Submodule ℝ (Vec ι)) (hroot : root ∈ S)
    (inv : ∀ a x, x ∈ S → diag (E a) x ∈ S) : S = ⊤ := by
  classical
  have single_mem : ∀ i : ι, Pi.single i (1 : ℝ) ∈ S := by
    intro i
    have isolate : ∀ t : Finset ι, i ∉ t → ∃ x ∈ S, x i = 1 ∧ ∀ j ∈ t, x j = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; exact ⟨root, hroot, rfl, by simp⟩
      | @insert j t hj ih =>
        intro hi
        have hij : i ≠ j := by intro h; subst j; exact hi (Finset.mem_insert_self _ _)
        obtain ⟨x, hx, hxi, hxt⟩ := ih (by intro h; exact hi (Finset.mem_insert_of_mem h))
        obtain ⟨a, ha⟩ := sep i j hij
        let y : Vec ι := (E a i - E a j)⁻¹ • (diag (E a) x - E a j • x)
        refine ⟨y, S.smul_mem _ (S.sub_mem (inv a x hx) (S.smul_mem _ hx)), ?_, ?_⟩
        · simp [y, hxi, ← sub_mul, sub_ne_zero.mpr ha]
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · simp [y, Pi.smul_apply, smul_eq_mul]
          · simp [y, Pi.smul_apply, smul_eq_mul, hxt k hk]
    obtain ⟨x, hx, hxi, hxt⟩ := isolate (Finset.univ.erase i) (by simp)
    have heq : x = Pi.single i (1 : ℝ) := by
      ext j
      by_cases h : j = i
      · subst j; simpa using hxi
      · rw [Pi.single_eq_of_ne h]
        exact hxt j (by simp [h])
    exact heq ▸ hx
  apply top_unique
  intro x _
  have hsum : (∑ i : ι, x i • (Pi.single i (1 : ℝ) : Vec ι)) = x := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp [mul_ite, Finset.sum_ite_eq']
  rw [← hsum]
  exact S.sum_mem (fun i _ => S.smul_mem _ (single_mem i))

theorem plateau_full {ι α : Type*} [Fintype ι] [Fintype α] (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1)
    (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (K : Vec ι ≃ₗ[ℝ] Vec ι) (j : ℕ)
    (plateau : obs E K.toLinearMap (j+1) = obs E K.toLinearMap j) :
    obs E K.toLinearMap j = ⊤ := by
  let S := obs E K.toLinearMap j
  have hstep : ∀ a x, x ∈ S → diag (E a) (K x) ∈ S := by
    intro a x hx
    have h := step_mem E K.toLinearMap j a hx
    rw [plateau] at h
    exact h
  have hK : S.map K.toLinearMap ≤ S := by
    rintro x ⟨y, hy, rfl⟩
    change K y ∈ S
    rw [← sum_diag E hE (K y)]
    exact S.sum_mem (fun a _ => hstep a y hy)
  have hmap : S.map K.toLinearMap = S := by
    apply Submodule.eq_of_le_of_finrank_le hK
    rw [LinearEquiv.finrank_map_eq]
  apply invariant_full E sep S (root_mem E K.toLinearMap j)
  intro a x hx
  have hx' : x ∈ S.map K.toLinearMap := hmap.symm ▸ hx
  obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx'
  rw [← heq]
  exact hstep a y hy

theorem obs_growth {ι α : Type*} [Fintype ι] [Fintype α] (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1)
    (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (K : Vec ι ≃ₗ[ℝ] Vec ι) (j : ℕ)
    (proper : obs E K.toLinearMap j ≠ ⊤) :
    finrank ℝ (obs E K.toLinearMap j) < finrank ℝ (obs E K.toLinearMap (j+1)) := by
  by_contra! h
  have eq := Submodule.eq_of_le_of_finrank_le (obs_mono E K.toLinearMap (Nat.le_succ j)) h
  exact proper (plateau_full E hE sep K j eq.symm)

theorem full_horizon {ι α : Type*} [Fintype ι] [Fintype α] (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1)
    (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (K : Vec ι ≃ₗ[ℝ] Vec ι) :
    obs E K.toLinearMap (Fintype.card ι - finrank ℝ (obs E K.toLinearMap 1) + 1) = ⊤ := by
  let r := finrank ℝ (obs E K.toLinearMap 1)
  have upper : ∀ j, finrank ℝ (obs E K.toLinearMap j) ≤ Fintype.card ι := by
    intro j
    have hh := Submodule.finrank_mono (R := ℝ) (show obs E K.toLinearMap j ≤ ⊤ from le_top)
    simpa [finrank_top, Module.finrank_fintype_fun_eq_card] using hh
  have step : ∀ k, obs E K.toLinearMap (k+1) = ⊤ ∨ r+k ≤ finrank ℝ (obs E K.toLinearMap (k+1)) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp [r])
    | succ k ih =>
      by_cases ht : obs E K.toLinearMap (k+1) = ⊤
      · left
        have hh := obs_mono E K.toLinearMap (Nat.le_succ (k+1))
        rw [ht] at hh
        exact top_unique hh
      · have hb := ih.resolve_left ht
        have hg := obs_growth E hE sep K (k+1) ht
        right; omega
  rcases step (Fintype.card ι - r) with h | h
  · exact h
  · apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    have hr := upper 1
    change r ≤ Fintype.card ι at hr
    change Fintype.card ι ≤ finrank ℝ (obs E K.toLinearMap (Fintype.card ι - r + 1))
    omega

theorem obs_one_eq {ι α : Type*} [Fintype α] (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (K : Op ι) (hK : K root = root) :
    obs E K 1 = Submodule.span ℝ (Set.range E) := by
  have he : ∀ a, word E K [a] = E a := by
    intro a; change diag (E a) (K root) = E a; rw [hK]; ext i; simp [root]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨w, hw, rfl⟩
    cases w with
    | nil =>
      change root ∈ Submodule.span ℝ (Set.range E)
      have h : (∑ a, E a) = (root : Vec ι) := by ext i; simp [Finset.sum_apply, hE, root]
      rw [← h]
      exact Submodule.sum_mem _ (fun a _ => Submodule.subset_span ⟨a, rfl⟩)
    | cons a w =>
      have hz : w.length = 0 := by simp only [List.length_cons] at hw; omega
      have hn : w = [] := List.length_eq_zero_iff.mp hz
      subst w
      rw [he]
      exact Submodule.subset_span ⟨a, rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨a, rfl⟩
    rw [← he]
    exact word_mem E K [a] (by simp)

-- Real L²(pi) bilinear form and stationary word probabilities.
noncomputable def ip {ι : Type*} [Fintype ι] (π x y : Vec ι) : ℝ := ∑ i, π i * x i * y i

@[simp] theorem ip_zero_left {ι : Type*} [Fintype ι] (π y : Vec ι) : ip π 0 y = 0 := by simp [ip]
@[simp] theorem ip_zero_right {ι : Type*} [Fintype ι] (π x : Vec ι) : ip π x 0 = 0 := by simp [ip]
theorem ip_symm {ι : Type*} [Fintype ι] (π x y : Vec ι) : ip π x y = ip π y x := by
  unfold ip; apply Finset.sum_congr rfl; intro i _; ring

theorem ip_add_left {ι : Type*} [Fintype ι] (π x y z : Vec ι) : ip π (x+y) z = ip π x z + ip π y z := by
  unfold ip; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; simp only [Pi.add_apply]; ring

theorem ip_smul_left {ι : Type*} [Fintype ι] (π x y : Vec ι) (c : ℝ) : ip π (c • x) y = c * ip π x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem ip_add_right {ι : Type*} [Fintype ι] (π x y z : Vec ι) : ip π x (y+z) = ip π x y + ip π x z := by
  rw [ip_symm π x, ip_add_left, ip_symm π y x, ip_symm π z x]

theorem ip_smul_right {ι : Type*} [Fintype ι] (π x y : Vec ι) (c : ℝ) : ip π x (c • y) = c * ip π x y := by
  rw [ip_symm π x, ip_smul_left, ip_symm π y x]

theorem ip_diag {ι : Type*} [Fintype ι] (π e x y : Vec ι) : ip π x (diag e y) = ip π (diag e x) y := by
  unfold ip; apply Finset.sum_congr rfl; intro i _; simp only [diag_apply]; ring

theorem ip_self_eq_zero {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i) (x : Vec ι) (h : ip π x x = 0) : x = 0 := by
  classical
  ext i
  have hn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ π j * x j * x j := by intro j _; nlinarith [mul_nonneg (le_of_lt (pos j)) (sq_nonneg (x j))]
  have hi := Finset.single_le_sum hn (Finset.mem_univ i)
  change π i * x i * x i ≤ ip π x x at hi
  rw [h] at hi
  by_contra! ne
  have hh : 0 < π i * x i * x i := by rw [mul_assoc, ← sq]; exact mul_pos (pos i) (sq_pos_of_ne_zero ne)
  linarith

noncomputable def prob {ι α : Type*} [Fintype ι] (π : Vec ι) (E : α → Vec ι) (K : Op ι) (w : List α) : ℝ :=
  ip π root (word E K w)

def IsAdj {ι : Type*} [Fintype ι] (π : Vec ι) (K L : Op ι) : Prop := ∀ x y, ip π x (K y) = ip π (L x) y

theorem adj_swap {ι : Type*} [Fintype ι] {π : Vec ι} {K L : Op ι} (h : IsAdj π K L) : IsAdj π L K := by
  intro x y
  rw [ip_symm π x, ← h, ip_symm π y]

theorem split_word {ι α : Type*} [Fintype ι] (π : Vec ι) (E : α → Vec ι) (K L : Op ι)
    (adj : IsAdj π K L) (hL : L root = root) (u v : List α) :
    prob π E K (u.reverse ++ v) = ip π (word E L u) (K (word E K v)) := by
  induction u generalizing v with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, prob, word]
    rw [adj, hL]
  | cons a u ih =>
    rw [List.reverse_cons, List.append_assoc]
    change prob π E K (u.reverse ++ (a :: v)) = _
    rw [ih]
    change ip π (word E L u) (K (diag (E a) (K (word E K v)))) = ip π (diag (E a) (L (word E L u))) (K (word E K v))
    rw [adj, ip_diag]

theorem central_word {ι α : Type*} [Fintype ι] (π : Vec ι) (E : α → Vec ι) (K L : Op ι)
    (adj : IsAdj π K L) (hL : L root = root) (u v : List α) (a : α) :
    prob π E K (u.reverse ++ a :: v) = ip π (L (word E L u)) (diag (E a) (K (word E K v))) := by
  rw [split_word π E K L adj hL]
  change ip π (word E L u) (K (diag (E a) (K (word E K v)))) = _
  rw [adj]

theorem reverse_word {ι α : Type*} [Fintype ι] (π : Vec ι) (E : α → Vec ι) (K L : Op ι)
    (adj : IsAdj π K L) (hK : K root = root) (hL : L root = root) (u : List α) :
    prob π E K u.reverse = prob π E L u := by
  have h := split_word π E K L adj hL u []
  simpa [word, hK, prob, ip_symm π (word E L u) root] using h

noncomputable def ipLin {ι : Type*} [Fintype ι] (π x : Vec ι) : Vec ι →ₗ[ℝ] ℝ where
  toFun y := ip π x y
  map_add' := ip_add_right π x
  map_smul' c y := ip_smul_right π x y c

@[simp] theorem ipLin_apply {ι : Type*} [Fintype ι] (π x y : Vec ι) : ipLin π x y = ip π x y := rfl

theorem ip_sum_right {ι β : Type*} [Fintype ι] (π x : Vec ι) (s : Finset β) (v : β → Vec ι) :
    ip π x (∑ b ∈ s, v b) = ∑ b ∈ s, ip π x (v b) := by
  simpa only [ipLin_apply] using map_sum (ipLin π x) v s

theorem ip_sum_left {ι β : Type*} [Fintype ι] (π x : Vec ι) (s : Finset β) (v : β → Vec ι) :
    ip π (∑ b ∈ s, v b) x = ∑ b ∈ s, ip π (v b) x := by
  rw [ip_symm π, ip_sum_right]
  apply Finset.sum_congr rfl; intro i _; exact ip_symm π _ _

theorem orthogonal_obs {ι α : Type*} [Fintype ι] (π : Vec ι) (E : α → Vec ι) (K : Op ι) (j : ℕ) (y : Vec ι)
    (h : ∀ u : List α, u.length ≤ j → ip π (word E K u) y = 0) (x : Vec ι) (hx : x ∈ obs E K j) : ip π x y = 0 := by
  apply Submodule.span_induction (p := fun x _ => ip π x y = 0) _ _ _ _ hx
  · rintro x ⟨u, hu, rfl⟩; exact h u hu
  · simp
  · intro x z _ _ hx hz; rw [ip_add_left, hx, hz, add_zero]
  · intro c x _ hx; rw [ip_smul_left, hx, mul_zero]

-- A PSD form has the same null vectors as its associated self-adjoint operator.
theorem psd_null {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i) (Q : Op ι)
    (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x)) (x : Vec ι) : ip π x (Q x) = 0 ↔ Q x = 0 := by
  constructor
  · intro h
    classical
    have ortho : ∀ y, ip π y (Q x) = 0 := by
      intro y
      let b := ip π y (Q x)
      let c := ip π y (Q y)
      have hc : 0 ≤ c := psd y
      have cross : ip π x (Q y) = b := by rw [sym, ip_symm π (Q x) y]
      change b = 0
      by_contra! hn
      have hp := psd ((c+1) • x + (-b) • y)
      simp only [map_add, map_smul, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, h, cross] at hp
      change 0 ≤ (c+1)*((c+1)*0 + (-b)*b) + (-b)*((c+1)*b + (-b)*c) at hp
      have hb : 0 < b*b := mul_self_pos.mpr hn
      nlinarith [mul_nonneg hc (le_of_lt hb)]
    exact ip_self_eq_zero π pos (Q x) (ortho (Q x))
  · intro h; simp [h]

-- Every finitely supported real combination of words of length at most j.
abbrev ShortWord (α : Type*) (j : ℕ) := {w : List α // w.length ≤ j}
noncomputable def evalWords {ι α : Type*} (E : α → Vec ι) (K : Op ι) (j : ℕ) :
    (ShortWord α j →₀ ℝ) →ₗ[ℝ] Vec ι := Finsupp.linearCombination ℝ (fun w => word E K w.val)

theorem evalWords_range {ι α : Type*} (E : α → Vec ι) (K : Op ι) (j : ℕ) :
    LinearMap.range (evalWords E K j) = obs E K j := by
  rw [evalWords, Finsupp.range_linearCombination]
  congr 1
  ext x
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨w.val, w.property, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w,hw⟩, rfl⟩

theorem evalWords_single {ι α : Type*} (E : α → Vec ι) (K : Op ι) (j : ℕ) (w : ShortWord α j) :
    evalWords E K j (Finsupp.single w 1) = word E K w.val := by
  simp [evalWords, Finsupp.linearCombination_single]

theorem pair_eval {ι α : Type*} [Fintype ι] (π : Vec ι) (E : α → Vec ι) (P L Q : Op ι)
    (adj : IsAdj π P L) (sym : IsAdj π Q Q) (hL : L root = root) (hQ : Q root = root)
    (j k : ℕ) (eqword : ∀ w : List α, w.length ≤ j+k → prob π E P w = prob π E Q w)
    (c : ShortWord α j →₀ ℝ) (d : ShortWord α k →₀ ℝ) :
    ip π (evalWords E L j c) (P (evalWords E P k d)) = ip π (evalWords E Q j c) (Q (evalWords E Q k d)) := by
  simp only [evalWords, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [← split_word π E P L adj hL, ← split_word π E Q Q sym hQ]
  apply eqword
  simp only [List.length_append, List.length_reverse]
  exact Nat.add_le_add v.property u.property

-- Exact I.1 relation transport. The null test Qx=0 is equivalent to
-- Q^(1/2)x=0 for PSD Q, and requires no square-root construction.
theorem relations_iff {ι α : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (P : Vec ι ≃ₗ[ℝ] Vec ι) (L Q : Op ι)
    (adj : IsAdj π P.toLinearMap L) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hL : L root = root) (hQ : Q root = root)
    (j h : ℕ) (jle : j ≤ h) (full : obs E L h = ⊤)
    (eqword : ∀ w : List α, w.length ≤ h+j → prob π E P.toLinearMap w = prob π E Q w)
    (c : ShortWord α j →₀ ℝ) :
    Q (evalWords E Q j c) = 0 ↔ evalWords E P.toLinearMap j c = 0 := by
  constructor
  · intro hz
    have ho : ∀ u : List α, u.length ≤ h → ip π (word E L u) (P (evalWords E P.toLinearMap j c)) = 0 := by
      intro u hu
      have he := pair_eval π E P.toLinearMap L Q adj sym hL hQ h j eqword (Finsupp.single ⟨u,hu⟩ 1) c
      rw [evalWords_single, evalWords_single, hz, ip_zero_right] at he
      exact he
    have hh := orthogonal_obs π E L h _ ho (P (evalWords E P.toLinearMap j c)) (by rw [full]; exact Submodule.mem_top)
    have hh' := ip_self_eq_zero π pos _ hh
    apply P.injective
    simpa using hh'
  · intro hz
    have he := pair_eval π E P.toLinearMap L Q adj sym hL hQ j j (fun w hw => eqword w (by omega)) c c
    rw [hz, map_zero, ip_zero_right] at he
    exact (psd_null π pos Q sym psd _).mp he.symm

-- Equal kernels imply an isomorphism of the images, without any
-- assumption of injectivity of the comparator on the word space.
theorem relation_rank {ι α : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (P : Vec ι ≃ₗ[ℝ] Vec ι) (L Q : Op ι)
    (adj : IsAdj π P.toLinearMap L) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hL : L root = root) (hQ : Q root = root)
    (j h : ℕ) (jle : j ≤ h) (full : obs E L h = ⊤)
    (eqword : ∀ w : List α, w.length ≤ h+j → prob π E P.toLinearMap w = prob π E Q w) :
    finrank ℝ (obs E P.toLinearMap j) = finrank ℝ ((obs E Q j).map Q) := by
  let f := evalWords E P.toLinearMap j
  let g := Q.comp (evalWords E Q j)
  have hk : LinearMap.ker f = LinearMap.ker g := by
    ext c
    simp only [LinearMap.mem_ker, f, g, LinearMap.comp_apply]
    exact (relations_iff π pos E P L Q adj sym psd hL hQ j h jle full eqword c).symm
  -- Quotients by definitionally equal kernels yield equal range dimensions.
  have hf : finrank ℝ (LinearMap.range f) = finrank ℝ (LinearMap.range g) := by
    rw [← f.quotKerEquivRange.finrank_eq, ← g.quotKerEquivRange.finrank_eq, hk]
  change finrank ℝ (LinearMap.range (evalWords E P.toLinearMap j)) = finrank ℝ (LinearMap.range (Q.comp (evalWords E Q j))) at hf
  rw [LinearMap.range_comp, evalWords_range, evalWords_range] at hf
  exact hf

-- A well-defined linear transport of truncated word vectors, extended
-- arbitrarily outside their span (no statement uses the extension there).
theorem factor_exists {M V W : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : M →ₗ[ℝ] V) (g : M →ₗ[ℝ] W) (hk : LinearMap.ker g ≤ LinearMap.ker f) :
    ∃ F : W →ₗ[ℝ] V, ∀ x, F (g x) = f x := by
  let L := ((LinearMap.ker g).liftQ f hk).comp g.quotKerEquivRange.symm.toLinearMap
  obtain ⟨F,hF⟩ := L.exists_extend
  refine ⟨F, ?_⟩
  intro x
  have h := LinearMap.congr_fun hF (⟨g x, ⟨x,rfl⟩⟩ : LinearMap.range g)
  change F (g x) = (LinearMap.ker g).liftQ f hk (g.quotKerEquivRange.symm ⟨g x, _⟩) at h
  rw [g.quotKerEquivRange_symm_apply_image] at h
  exact h.trans (Submodule.liftQ_apply _ f x)

theorem transport_exists {ι α : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (P : Vec ι ≃ₗ[ℝ] Vec ι) (L Q : Op ι)
    (adj : IsAdj π P.toLinearMap L) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hL : L root = root) (hQ : Q root = root)
    (j h : ℕ) (jle : j ≤ h) (full : obs E L h = ⊤)
    (eqword : ∀ w : List α, w.length ≤ h+j → prob π E P.toLinearMap w = prob π E Q w) :
    ∃ F : Op ι, (∀ w : List α, w.length ≤ j → F (word E Q w) = word E P.toLinearMap w) ∧
      (∀ x ∈ obs E Q j, F x = 0 ↔ Q x = 0) := by
  let f := evalWords E P.toLinearMap j
  let g := evalWords E Q j
  have hk : LinearMap.ker g ≤ LinearMap.ker f := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    apply (relations_iff π pos E P L Q adj sym psd hL hQ j h jle full eqword c).mp
    change Q (g c) = 0
    rw [hc, map_zero]
  obtain ⟨F,hF⟩ := factor_exists f g hk
  refine ⟨F, ?_, ?_⟩
  · intro w hw
    have h := hF (Finsupp.single ⟨w,hw⟩ 1)
    simpa [f,g,evalWords_single] using h
  · intro x hx
    have hx' : x ∈ LinearMap.range g := by simpa [g,evalWords_range] using hx
    obtain ⟨c, rfl⟩ := hx'
    rw [hF]
    exact (relations_iff π pos E P L Q adj sym psd hL hQ j h jle full eqword c).symm

theorem transfer_step {ι α : Type*} (E : α → Vec ι) (P Q F : Op ι) (j : ℕ)
    (hF : ∀ w : List α, w.length ≤ j+1 → F (word E Q w) = word E P w)
    (a : α) (x : Vec ι) (hx : x ∈ obs E Q j) :
    F (diag (E a) (Q x)) = diag (E a) (P (F x)) := by
  apply Submodule.span_induction (p := fun x _ => F (diag (E a) (Q x)) = diag (E a) (P (F x))) _ _ _ _ hx
  · rintro x ⟨w,hw,rfl⟩
    have h := hF (a::w) (by simp; omega)
    change F (diag (E a) (Q (word E Q w))) = diag (E a) (P (word E P w)) at h
    rw [hF w (by omega)]
    exact h
  · simp
  · intro x y _ _ hx hy; simp only [map_add, hx, hy]
  · intro c x _ hx; simp only [map_smul, hx]

theorem transfer_K {ι α : Type*} [Fintype α] (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1)
    (P Q F : Op ι) (j : ℕ)
    (hF : ∀ w : List α, w.length ≤ j+1 → F (word E Q w) = word E P w)
    (x : Vec ι) (hx : x ∈ obs E Q j) : F (Q x) = P (F x) := by
  have hs := congrArg F (sum_diag E hE (Q x))
  rw [map_sum] at hs
  simp_rw [transfer_step E P Q F j hF _ x hx] at hs
  rw [sum_diag E hE] at hs
  exact hs.symm

theorem transfer_obs {ι α : Type*} (E : α → Vec ι) (P Q F : Op ι) (j : ℕ)
    (hF : ∀ w : List α, w.length ≤ j → F (word E Q w) = word E P w) :
    (obs E Q j).map F = obs E P j := by
  rw [← evalWords_range E Q j, ← evalWords_range E P j, ← LinearMap.range_comp]
  congr 1
  ext c i
  simp only [LinearMap.comp_apply, evalWords, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  have hw : ∀ w : ShortWord α j, F (word E Q w.val) = word E P w.val := fun w => hF w.val w.property
  simp_rw [hw]

theorem transfer_mean {ι α : Type*} [Fintype ι] (π : Vec ι) (E : α → Vec ι) (P Q F : Op ι) (j : ℕ)
    (hF : ∀ w : List α, w.length ≤ j → F (word E Q w) = word E P w)
    (eqword : ∀ w : List α, w.length ≤ j → prob π E P w = prob π E Q w)
    (x : Vec ι) (hx : x ∈ obs E Q j) : ip π root (F x) = ip π root x := by
  apply Submodule.span_induction (p := fun x _ => ip π root (F x) = ip π root x) _ _ _ _ hx
  · rintro x ⟨w,hw,rfl⟩; rw [hF w hw]; exact eqword w hw
  · simp
  · intro x y _ _ hx hy; simp only [map_add, ip_add_right, hx, hy]
  · intro c x _ hx; simp only [map_smul, ip_smul_right, hx]

-- Row separation and positive stationary weights exclude a nonzero
-- centered vector whose diagonal orbit fits in a line.
theorem centered_line_zero {ι α : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (S : Submodule ℝ (Vec ι)) (dim : finrank ℝ S ≤ 1) (y : Vec ι)
    (hy : y ∈ S) (hd : ∀ a, diag (E a) y ∈ S) (mean : ip π root y = 0) : y = 0 := by
  classical
  by_contra! hn
  have hs : Submodule.span ℝ {y} = S := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem y S).mpr hy)
    rw [finrank_span_singleton hn]
    exact dim
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h; exact hn (funext h)
  have hz : ∀ j, j ≠ i → y j = 0 := by
    intro j hj
    by_contra! h
    obtain ⟨a,ha⟩ := sep i j hj.symm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hs.symm ▸ hd a)
    have hci := congrFun hc i
    have hcj := congrFun hc j
    simp only [Pi.smul_apply, smul_eq_mul, diag_apply] at hci hcj
    have ei := mul_right_cancel₀ hi hci
    have ej := mul_right_cancel₀ h hcj
    exact ha (ei.symm.trans ej)
  have hsum : ip π root y = π i * y i := by
    unfold ip
    rw [Finset.sum_eq_single i]
    · simp [root]
    · intro j _ hj; simp [hz j hj]
    · simp
  rw [hsum] at mean
  exact (mul_ne_zero (ne_of_gt (pos i)) hi) mean

theorem image_rank_le_diff {ι : Type*} [Fintype ι] (A B : Submodule ℝ (Vec ι)) (hle : A ≤ B)
    (F : Op ι) (zero : ∀ x ∈ A, F x = 0) :
    finrank ℝ (B.map F) + finrank ℝ A ≤ finrank ℝ B := by
  have hker : A.comap B.subtype ≤ LinearMap.ker (F.domRestrict B) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (zero x hx)
  have hd := Submodule.finrank_mono hker
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hd
  have hr := (F.domRestrict B).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hr
  omega

theorem obs_succ_generated {ι α : Type*} [Fintype α] (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1)
    (K : Op ι) (hK : K root = root) (j : ℕ) (S : Submodule ℝ (Vec ι))
    (h : ∀ a x, x ∈ obs E K j → diag (E a) (K x) ∈ S) : obs E K (j+1) ≤ S := by
  apply Submodule.span_le.mpr
  rintro x ⟨w,hw,rfl⟩
  cases w with
  | nil =>
    change root ∈ S
    have h' : (∑ a, diag (E a) (K root)) = (root : Vec ι) := by rw [sum_diag E hE, hK]
    rw [← h']
    exact S.sum_mem (fun a _ => h a root (root_mem E K j))
  | cons a w =>
    exact h a _ (word_mem E K w (by simp only [List.length_cons] at hw; omega))

theorem fix_next {ι α : Type*} [Fintype ι] [Fintype α] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P Q F : Op ι) (hQ : Q root = root)
    (statP : ∀ x, ip π root (P x) = ip π root x) (statQ : ∀ x, ip π root (Q x) = ip π root x)
    (j : ℕ) (dim : finrank ℝ (obs E Q (j+1)) ≤ finrank ℝ (obs E Q j) + 1)
    (hF : ∀ w : List α, w.length ≤ j+1 → F (word E Q w) = word E P w)
    (fix : ∀ x ∈ obs E Q j, F x = x) : ∀ x ∈ obs E Q (j+1), F x = x := by
  let T : Op ι := F - LinearMap.id
  let S := (obs E Q (j+1)).map T
  have hdim : finrank ℝ S ≤ 1 := by
    have hd := image_rank_le_diff (obs E Q j) (obs E Q (j+1)) (obs_mono E Q (Nat.le_succ j)) T (by intro x hx; simp [T,fix x hx])
    change finrank ℝ S + finrank ℝ (obs E Q j) ≤ finrank ℝ (obs E Q (j+1)) at hd
    omega
  have hzero : ∀ x ∈ obs E Q j, P x = Q x := by
    intro x hx
    let y := P x - Q x
    have hq : Q x ∈ obs E Q (j+1) := by
      rw [← sum_diag E hE (Q x)]
      exact Submodule.sum_mem _ (fun a _ => step_mem E Q j a hx)
    have hy : y ∈ S := by
      refine Submodule.mem_map.mpr ⟨Q x,hq,?_⟩
      simp [T,y,transfer_K E hE P Q F j hF x hx,fix x hx]
    have hd : ∀ a, diag (E a) y ∈ S := by
      intro a
      refine Submodule.mem_map.mpr ⟨diag (E a) (Q x), step_mem E Q j a hx,?_⟩
      simp [T,y,transfer_step E P Q F j hF a x hx,fix x hx,map_sub]
    have hm : ip π root y = 0 := by
      have hh := ip_add_right π root y (Q x)
      have he : y + Q x = P x := sub_add_cancel _ _
      rw [he, statP, statQ] at hh
      linarith
    exact sub_eq_zero.mp (centered_line_zero π pos E sep S hdim y hy hd hm)
  have leker : obs E Q (j+1) ≤ LinearMap.ker T := by
    apply obs_succ_generated E hE Q hQ j
    intro a x hx
    apply LinearMap.mem_ker.mpr
    simp [T,transfer_step E P Q F j hF a x hx,fix x hx,hzero x hx]
  intro x hx
  have hh := LinearMap.mem_ker.mp (leker hx)
  exact sub_eq_zero.mp hh

-- Auxiliary real bilinear algebra for the codimension-one endgame.
theorem ip_sub_right {ι : Type*} [Fintype ι] (π x y z : Vec ι) : ip π x (y-z) = ip π x y - ip π x z := by
  exact (ipLin π x).map_sub y z

theorem ip_sub_left {ι : Type*} [Fintype ι] (π x y z : Vec ι) : ip π (x-y) z = ip π x z - ip π y z := by
  rw [ip_symm π, ip_sub_right, ip_symm π z x, ip_symm π z y]

theorem ip_self_pos {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i) (x : Vec ι) (ne : x ≠ 0) : 0 < ip π x x := by
  have h : 0 ≤ ip π x x := by
    apply Finset.sum_nonneg
    intro i _
    rw [mul_assoc, ← sq]
    exact mul_nonneg (le_of_lt (pos i)) (sq_nonneg _)
  exact lt_of_le_of_ne h (fun eq => ne (ip_self_eq_zero π pos x eq.symm))

theorem decompose {ι : Type*} [Fintype ι] (π : Vec ι) (z : Vec ι) (nz : ip π z z ≠ 0) (x : Vec ι) :
    ∃ u : Vec ι, ∃ t : ℝ, ip π z u = 0 ∧ x = u + t • z := by
  refine ⟨x - (ip π z x / ip π z z) • z, ip π z x / ip π z z, ?_, ?_⟩
  · rw [ip_sub_right, ip_smul_right, div_mul_cancel₀ _ nz, sub_self]
  · exact (sub_add_cancel _ _).symm

theorem orthogonal_line {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i) (z : Vec ι) (nz : ip π z z ≠ 0)
    (v : Vec ι) (h : ∀ u, ip π z u = 0 → ip π u v = 0) : ∃ t : ℝ, v = t • z := by
  obtain ⟨u,t,hu,he⟩ := decompose π z nz v
  have hv := h u hu
  rw [he, ip_add_right, ip_smul_right, ip_symm π u z, hu, mul_zero, add_zero] at hv
  have hz := ip_self_eq_zero π pos u hv
  exact ⟨t, by rw [he,hz,zero_add]⟩

theorem represent_functional {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (f : Vec ι →ₗ[ℝ] ℝ) : ∃ z : Vec ι, ∀ x, f x = ip π z x := by
  classical
  refine ⟨fun i => f (Pi.single i (1 : ℝ)) / π i, ?_⟩
  intro x
  have hsum : (∑ i : ι, x i • (Pi.single i (1 : ℝ) : Vec ι)) = x := by
    ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  conv_lhs => rw [← hsum, map_sum]
  unfold ip
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul]
  rw [mul_comm (π i), div_mul_cancel₀ _ (ne_of_gt (pos i)), mul_comm]

theorem hyperplane_normal {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (U : Submodule ℝ (Vec ι)) (dim : finrank ℝ U + 1 = finrank ℝ (Vec ι)) :
    ∃ z : Vec ι, z ≠ 0 ∧ U = LinearMap.ker (ipLin π z) := by
  have hproper : U < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro eq; rw [eq, finrank_top] at dim; omega
  obtain ⟨f,hf,hU⟩ := U.exists_le_ker_of_lt_top hproper
  obtain ⟨z,hz⟩ := represent_functional π pos f
  have feq : f = ipLin π z := by ext x; exact hz x
  have nz : z ≠ 0 := by
    intro eq; apply hf; ext x; rw [hz,eq,ip_zero_left]; rfl
  refine ⟨z,nz,?_⟩
  rw [← feq]
  apply Submodule.eq_of_le_of_finrank_le hU
  have hr := f.finrank_range_add_finrank_ker
  have hrpos : 0 < finrank ℝ (LinearMap.range f) := by
    by_contra! hh
    have hb := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    apply hf
    ext x
    have h : f x ∈ LinearMap.range f := ⟨x,rfl⟩
    rw [hb, Submodule.mem_bot] at h
    exact h
  omega

-- Scalar heart of the symmetric compression proof, including zero blocks.
theorem scalar_endgame {X : Type*} (b d s v : X → ℝ)
    (outer : ∀ x y, b x * d y = s x * s y)
    (mixed : ∀ x y, (b x - s x)*v y + v x*(d y - s y) = 0)
    (nonzero : ∃ x, v x ≠ 0) : (∀ x, b x = s x) ∧ (∀ x, d x = s x) := by
  obtain ⟨x,hx⟩ := nonzero
  have hs : b x + d x = 2 * s x := by
    have h := mixed x x
    have hh : (b x + d x - 2*s x) * v x = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hx)
  have hprod := outer x x
  have hb : b x = s x := by
    have hsq : (b x - s x)^2 = 0 := by nlinarith [congrArg (fun t => b x*t) hs]
    have hh : b x - s x = 0 := by nlinarith [sq_nonneg (b x-s x)]
    exact sub_eq_zero.mp hh
  have hd : d x = s x := by linarith
  constructor
  · intro y; have h := mixed y x; rw [hd, sub_self, mul_zero, add_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hx)
  · intro y; have h := mixed x y; rw [hb, sub_self, zero_mul, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx)

-- I.2: genuine common hyperplane compression obstruction.
-- The hypotheses are exactly the compression and central-symbol equalities;
-- the subsequent theorem below derives them from word equality.
theorem hyperplane_endgame {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L Q : Op ι) (adj : IsAdj π P L) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (U : Submodule ℝ (Vec ι)) (dim : finrank ℝ U + 1 = finrank ℝ (Vec ι)) (rt : root ∈ U)
    (inj : ∀ x ∈ U, Q x = 0 → x = 0)
    (compress : ∀ x ∈ U, ∀ y ∈ U, ip π x (P y) = ip π x (Q y))
    (central : ∀ a x, x ∈ U → ∀ y, y ∈ U → ip π (L x) (diag (E a) (P y)) = ip π (Q x) (diag (E a) (Q y))) : P = L := by
  classical
  obtain ⟨z,nz,hU⟩ := hyperplane_normal π pos U dim
  have kpos := ip_self_pos π pos z nz
  let k := ip π z z
  have kn : k ≠ 0 := ne_of_gt kpos
  have mem : ∀ x : Vec ι, x ∈ U ↔ ip π z x = 0 := by intro x; rw [hU,LinearMap.mem_ker]; rfl
  have ortho : ∀ x ∈ U, ip π x z = 0 := by intro x hx; rw [ip_symm π]; exact (mem x).mp hx
  let proj : Op ι := LinearMap.id - ((k⁻¹ • ipLin π z).smulRight z)
  have proj_eq : ∀ x, proj x = x - (ip π z x / k) • z := by
    intro x
    change x - (k⁻¹ * ip π z x) • z = _
    rw [div_eq_mul_inv, mul_comm]
  have proj_mem : ∀ x, proj x ∈ U := by
    intro x; apply (mem _).mpr; rw [proj_eq, ip_sub_right, ip_smul_right]; change ip π z x - ip π z x / k * k = 0; rw [div_mul_cancel₀ _ kn, sub_self]
  let C := proj.comp Q
  let coeff (T : Op ι) (x : Vec ι) := ip π z (T x) / k
  let b : U → ℝ := fun x => coeff L x
  let d : U → ℝ := fun x => coeff P x
  let s : U → ℝ := fun x => coeff Q x
  have splitQ : ∀ x : U, Q x = C x + s x • z := by
    intro x; change Q x = proj (Q x) + s x • z
    rw [proj_eq]; exact (sub_add_cancel _ _).symm
  have diffP : ∀ x : U, ∃ t : ℝ, P x - Q x = t • z := by
    intro x; apply orthogonal_line π pos z kn
    intro u hu; rw [ip_sub_right, compress u ((mem u).mpr hu) x x.property, sub_self]
  have diffL : ∀ x : U, ∃ t : ℝ, L x - Q x = t • z := by
    intro x; apply orthogonal_line π pos z kn
    intro u hu
    rw [ip_sub_right, ip_symm π u (L x), ← adj, compress x x.property u ((mem u).mpr hu), sym, ip_symm π (Q x) u, sub_self]
  have splitP : ∀ x : U, P x = C x + d x • z := by
    intro x; obtain ⟨t,ht⟩ := diffP x
    have he : P x = Q x + t • z := by rw [← ht, add_comm, sub_add_cancel]
    have hd : d x = s x + t := by
      change ip π z (P x) / k = ip π z (Q x) / k + t
      rw [he, ip_add_right, ip_smul_right]; change (ip π z (Q x) + t*k) / k = _
      field_simp
    rw [he, splitQ x, hd, add_smul, add_assoc]
  have splitL : ∀ x : U, L x = C x + b x • z := by
    intro x; obtain ⟨t,ht⟩ := diffL x
    have he : L x = Q x + t • z := by rw [← ht, add_comm, sub_add_cancel]
    have hb : b x = s x + t := by
      change ip π z (L x) / k = ip π z (Q x) / k + t
      rw [he, ip_add_right, ip_smul_right]; change (ip π z (Q x) + t*k) / k = _
      field_simp
    rw [he, splitQ x, hb, add_smul, add_assoc]
  have cm : ∀ x, C x ∈ U := fun x => proj_mem (Q x)
  have outer : ∀ x y : U, b x * d y = s x * s y := by
    intro x y
    have hh : ip π (L x) (P y) = ip π (Q x) (Q y) := by
      rw [← sum_diag E hE (P y), ← sum_diag E hE (Q y), ip_sum_right, ip_sum_right]
      exact Finset.sum_congr rfl (fun a _ => central a x x.property y y.property)
    rw [splitL x, splitP y, splitQ x, splitQ y] at hh
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ortho _ (cm _), (mem _).mp (cm _), mul_zero, zero_mul, add_zero, zero_add] at hh
    change ip π (C x) (C y) + d y * (b x * k) = ip π (C x) (C y) + s y * (s x * k) at hh
    apply mul_right_cancel₀ kn
    nlinarith
  let v (a : α) (x : U) := ip π z (diag (E a) (C x))
  have mixed : ∀ a (x y : U), (b x-s x)*v a y + v a x*(d y-s y) = 0 := by
    intro a x y
    have hh := central a x x.property y y.property
    rw [splitL x,splitP y,splitQ x,splitQ y] at hh
    simp only [map_add,map_smul,ip_add_left,ip_add_right,ip_smul_left,ip_smul_right] at hh
    have he := ip_diag π (E a) (C x) z
    rw [ip_symm π (diag (E a) (C x)) z] at he
    rw [he] at hh
    change ip π (C x) (diag (E a) (C y)) + b x * v a y + d y * (v a x + b x * ip π z (diag (E a) z)) = ip π (C x) (diag (E a) (C y)) + s x * v a y + s y * (v a x + s x * ip π z (diag (E a) z)) at hh
    have h := congrArg (fun t => t * ip π z (diag (E a) z)) (outer x y)
    change (b x * d y) * ip π z (diag (E a) z) = (s x * s y) * ip π z (diag (E a) z) at h
    nlinarith only [hh,h]
  let cU : U →ₗ[ℝ] U := (C.domRestrict U).codRestrict U (fun x => cm x)
  have cker : LinearMap.ker cU = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hc : C x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hq : ip π x (Q x) = 0 := by
      rw [splitQ x,hc,zero_add,ip_smul_right,ortho x x.property,mul_zero]
    have hz := inj x x.property ((psd_null π pos Q sym psd x).mp hq)
    rw [Submodule.mem_bot]; exact Subtype.ext hz
  have surj : Function.Surjective cU := by
    apply LinearMap.range_eq_top.mp
    exact Submodule.eq_top_of_finrank_eq (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp cker))
  have nonzero : ∃ a, ∃ x : U, v a x ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have hzv : ∀ a x, v a x = 0 := by
      intro a x
      apply Classical.byContradiction
      intro hx
      exact hn ⟨a,x,hx⟩
    have hline : ∀ a, diag (E a) z ∈ Submodule.span ℝ {z} := by
      intro a
      obtain ⟨t,ht⟩ := orthogonal_line π pos z kn (diag (E a) z) (by
        intro u hu
        obtain ⟨x,hx⟩ := surj ⟨u,(mem u).mpr hu⟩
        have he : C x = u := congrArg Subtype.val hx
        rw [ip_diag, ip_symm π (diag (E a) u) z, ← he]
        exact hzv a x)
      exact Submodule.mem_span_singleton.mpr ⟨t,ht.symm⟩
    have hz := centered_line_zero π pos E sep (Submodule.span ℝ {z}) (by rw [finrank_span_singleton nz]) z (Submodule.subset_span (by simp)) hline (ortho root rt)
    exact nz hz
  obtain ⟨a,ha⟩ := nonzero
  obtain ⟨hb,hd⟩ := scalar_endgame b d s (v a) outer (mixed a) ha
  have eqU : ∀ x : U, P x = L x := by intro x; rw [splitP,splitL,hd,hb]
  have eqZ : P z = L z := by
    have ho : ∀ u, ip π z u = 0 → ip π u (P z - L z) = 0 := by
      intro u hu
      have eu := eqU ⟨u,(mem u).mpr hu⟩
      rw [ip_sub_right, adj, adj_swap adj, eu,sub_self]
    obtain ⟨t,ht⟩ := orthogonal_line π pos z kn _ ho
    have hz : ip π z (P z-L z) = 0 := by rw [ip_sub_right, adj, ip_symm π (L z) z, sub_self]
    rw [ht,ip_smul_right] at hz
    have ht0 := (mul_eq_zero.mp hz).resolve_right kn
    exact sub_eq_zero.mp (by rw [ht,ht0,zero_smul])
  apply LinearMap.ext
  intro x
  obtain ⟨u,t,hu,he⟩ := decompose π z kn x
  rw [he,map_add,map_smul,map_add,map_smul,eqZ,eqU ⟨u,(mem u).mpr hu⟩]

theorem transfer_eval {ι α : Type*} (E : α → Vec ι) (P Q F : Op ι) (j : ℕ)
    (hF : ∀ w : List α, w.length ≤ j → F (word E Q w) = word E P w)
    (c : ShortWord α j →₀ ℝ) : F (evalWords E Q j c) = evalWords E P j c := by
  simp only [evalWords, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  have hw : ∀ w : ShortWord α j, F (word E Q w.val) = word E P w.val := fun w => hF w.val w.property
  simp_rw [hw]

theorem central_pair_eval {ι α : Type*} [Fintype ι] (π : Vec ι) (E : α → Vec ι) (P L Q : Op ι)
    (adj : IsAdj π P L) (sym : IsAdj π Q Q) (hL : L root = root) (hQ : Q root = root)
    (j k : ℕ) (eqword : ∀ w : List α, w.length ≤ j+k+1 → prob π E P w = prob π E Q w)
    (a : α) (c : ShortWord α j →₀ ℝ) (d : ShortWord α k →₀ ℝ) :
    ip π (L (evalWords E L j c)) (diag (E a) (P (evalWords E P k d))) =
    ip π (Q (evalWords E Q j c)) (diag (E a) (Q (evalWords E Q k d))) := by
  simp only [evalWords, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [← central_word π E P L adj hL, ← central_word π E Q Q sym hQ]
  apply eqword
  simp only [List.length_append, List.length_reverse,List.length_cons]
  have hu := u.property
  have hv := v.property
  omega

theorem full_relation_forward {ι α : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (P : Vec ι ≃ₗ[ℝ] Vec ι) (L Q : Op ι)
    (adj : IsAdj π P.toLinearMap L) (sym : IsAdj π Q Q)
    (hL : L root = root) (hQ : Q root = root)
    (j h : ℕ) (full : obs E L h = ⊤)
    (eqword : ∀ w : List α, w.length ≤ h+j → prob π E P.toLinearMap w = prob π E Q w)
    (c : ShortWord α j →₀ ℝ) (hz : Q (evalWords E Q j c) = 0) : evalWords E P.toLinearMap j c = 0 := by
  have ho : ∀ u : List α, u.length ≤ h → ip π (word E L u) (P (evalWords E P.toLinearMap j c)) = 0 := by
    intro u hu
    have he := pair_eval π E P.toLinearMap L Q adj sym hL hQ h j eqword (Finsupp.single ⟨u,hu⟩ 1) c
    rw [evalWords_single, evalWords_single, hz, ip_zero_right] at he
    exact he
  have hh := orthogonal_obs π E L h _ ho (P (evalWords E P.toLinearMap j c)) (by rw [full]; exact Submodule.mem_top)
  have hh' := ip_self_eq_zero π pos _ hh
  apply P.injective
  simpa using hh'

theorem full_transport {ι α : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (P : Vec ι ≃ₗ[ℝ] Vec ι) (L Q : Op ι)
    (adj : IsAdj π P.toLinearMap L) (sym : IsAdj π Q Q)
    (hL : L root = root) (hQ : Q root = root)
    (j h : ℕ) (full : obs E L h = ⊤)
    (eqword : ∀ w : List α, w.length ≤ h+j → prob π E P.toLinearMap w = prob π E Q w) :
    ∃ F : Op ι, ∀ w : List α, w.length ≤ j → F (word E Q w) = word E P.toLinearMap w := by
  let f := evalWords E P.toLinearMap j
  let g := evalWords E Q j
  have hk : LinearMap.ker g ≤ LinearMap.ker f := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    apply full_relation_forward π pos E P L Q adj sym hL hQ j h full eqword c
    change Q (g c) = 0; rw [hc,map_zero]
  obtain ⟨F,hF⟩ := factor_exists f g hk
  refine ⟨F, ?_⟩
  intro w hw
  have h := hF (Finsupp.single ⟨w,hw⟩ 1)
  simpa [f,g,evalWords_single] using h

theorem full_obs_identification {ι α : Type*} [Fintype ι] [Fintype α] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P : Vec ι ≃ₗ[ℝ] Vec ι) (L Q : Op ι)
    (adj : IsAdj π P.toLinearMap L) (sym : IsAdj π Q Q)
    (hL : L root = root) (hQ : Q root = root)
    (m : ℕ) (fullL : obs E L m = ⊤) (fullQ : obs E Q m = ⊤) (surjQ : Function.Surjective Q)
    (eqword : ∀ w : List α, w.length ≤ 2*m+1 → prob π E P.toLinearMap w = prob π E Q w) : P.toLinearMap = Q := by
  obtain ⟨F,hF⟩ := full_transport π pos E P L Q adj sym hL hQ (m+1) m fullL (fun w hw => eqword w (by omega))
  have transK : ∀ x, F (Q x) = P (F x) := by
    intro x; exact transfer_K E hE P.toLinearMap Q F m hF x (by rw [fullQ]; exact Submodule.mem_top)
  have comm : ∀ a x, F (diag (E a) x) = diag (E a) (F x) := by
    intro a x
    obtain ⟨y,rfl⟩ := surjQ x
    rw [transK]
    exact transfer_step E P.toLinearMap Q F m hF a y (by rw [fullQ]; exact Submodule.mem_top)
  let S := LinearMap.ker (F - LinearMap.id)
  have rt : root ∈ S := by
    apply LinearMap.mem_ker.mpr
    have hh := hF [] (by simp)
    change F root = root at hh
    simp [hh]
  have inv : ∀ a x, x ∈ S → diag (E a) x ∈ S := by
    intro a x hx
    have hh := LinearMap.mem_ker.mp hx
    have he : F x = x := sub_eq_zero.mp hh
    apply LinearMap.mem_ker.mpr
    simp [comm,he]
  have ht := invariant_full E sep S rt inv
  have fix : ∀ x, F x = x := by
    intro x
    have hh : x ∈ S := by rw [ht]; exact Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hh)
  apply LinearMap.ext; intro x
  have hh := transK x
  rw [fix,fix] at hh
  exact hh.symm

theorem growth_steps {ι α : Type*} [Fintype ι] [Fintype α] (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (K : Vec ι ≃ₗ[ℝ] Vec ι) (j k : ℕ) (proper : obs E K.toLinearMap (j+k) ≠ ⊤) :
    finrank ℝ (obs E K.toLinearMap j) + k ≤ finrank ℝ (obs E K.toLinearMap (j+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : obs E K.toLinearMap (j+k) ≠ ⊤ := by
      intro ht
      have hh := obs_mono E K.toLinearMap (show j+k ≤ j+(k+1) by omega)
      rw [ht] at hh
      exact proper (top_unique hh)
    have h1 := ih hn
    have h2 := obs_growth E hE sep K (j+k) hn
    rw [show j+(k+1)=j+k+1 by omega]
    omega

theorem rank_curve {ι α : Type*} [Fintype ι] [Fintype α] (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (K : Vec ι ≃ₗ[ℝ] Vec ι) (r m : ℕ) (rnk : finrank ℝ (obs E K.toLinearMap 1) = r)
    (_hm : 1 ≤ m) (dim : r+m = Fintype.card ι) (proper : obs E K.toLinearMap m ≠ ⊤) :
    ∀ j, 1 ≤ j → j ≤ m → finrank ℝ (obs E K.toLinearMap j) = r+j-1 := by
  intro j hj hjm
  have hproper : obs E K.toLinearMap j ≠ ⊤ := by
    intro ht
    have hh := obs_mono E K.toLinearMap hjm
    rw [ht] at hh; exact proper (top_unique hh)
  have hlow := growth_steps E hE sep K 1 (j-1) (by rwa [show 1+(j-1)=j by omega])
  rw [rnk,show 1+(j-1)=j by omega] at hlow
  have hu := growth_steps E hE sep K j (m-j) (by rwa [show j+(m-j)=m by omega])
  rw [show j+(m-j)=m by omega] at hu
  have htop : obs E K.toLinearMap m < ⊤ := lt_of_le_of_ne le_top proper
  have hdim := Submodule.finrank_lt_finrank_of_lt htop
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
  omega

theorem obs_map_inj_rank {ι : Type*} [Fintype ι] (S : Submodule ℝ (Vec ι)) (Q : Op ι)
    (inj : ∀ x ∈ S, Q x = 0 → x = 0) : finrank ℝ (S.map Q) = finrank ℝ S := by
  have ker : LinearMap.ker (Q.domRestrict S) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have h := inj x x.property (LinearMap.mem_ker.mp hx)
    rw [Submodule.mem_bot]; exact Subtype.ext h
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp ker)]

theorem fix_initial {ι α : Type*} [Fintype α] (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1)
    (P Q F : Op ι) (hP : P root = root) (hQ : Q root = root)
    (hF : ∀ w : List α, w.length ≤ 1 → F (word E Q w) = word E P w) : ∀ x ∈ obs E Q 1, F x = x := by
  intro x hx
  rw [obs_one_eq E hE Q hQ] at hx
  apply Submodule.span_induction (p := fun x _ => F x = x) _ _ _ _ hx
  · rintro x ⟨a,rfl⟩
    have he := hF [a] (by simp)
    change F (diag (E a) (Q root)) = diag (E a) (P root) at he
    rw [hQ,hP] at he
    have h : diag (E a) root = E a := by ext i; simp [root]
    simpa only [h] using he
  · simp
  · intro x y _ _ hx hy; simp only [map_add,hx,hy]
  · intro c x _ hx; simp only [map_smul,hx]

theorem fix_curve {ι α : Type*} [Fintype ι] [Fintype α] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P Q F : Op ι) (hP : P root = root) (hQ : Q root = root)
    (statP : ∀ x, ip π root (P x) = ip π root x) (statQ : ∀ x, ip π root (Q x) = ip π root x)
    (r m : ℕ) (hm : 1 ≤ m)
    (curve : ∀ j, 1 ≤ j → j ≤ m → finrank ℝ (obs E Q j) = r+j-1)
    (hF : ∀ w : List α, w.length ≤ m → F (word E Q w) = word E P w) : ∀ x ∈ obs E Q m, F x = x := by
  have hfix : ∀ j, j+1 ≤ m → ∀ x ∈ obs E Q (j+1), F x = x := by
    intro j
    induction j with
    | zero => intro _; exact fix_initial E hE P Q F hP hQ (fun w hw => hF w (by omega))
    | succ j ih =>
      intro hj
      apply fix_next π pos E hE sep P Q F hQ statP statQ (j+1)
      · rw [curve (j+1+1) (by omega) (by omega),curve (j+1) (by omega) (by omega)]; omega
      · intro w hw; exact hF w (by omega)
      · exact ih (by omega)
  have hh := hfix (m-1) (by omega)
  rwa [show m-1+1=m by omega] at hh

-- Exact rank-dependent upper bound for PSD comparators without a kernel
-- encounter in the truncated observable space. In particular all SPD Q.
theorem no_kernel_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L : Vec ι ≃ₗ[ℝ] Vec ι) (Q : Op ι)
    (adj : IsAdj π P.toLinearMap L.toLinearMap) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hP : P root = root) (hL : L root = root) (hQ : Q root = root)
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (inj : ∀ x ∈ obs E Q (Fintype.card ι-r), Q x = 0 → x = 0)
    (nonDB : P.toLinearMap ≠ L.toLinearMap) :
    ∃ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 ∧ prob π E P.toLinearMap w ≠ prob π E Q w := by
  classical
  let m := Fintype.card ι-r
  change ∃ w : List α, w.length ≤ 2*m+1 ∧ prob π E P.toLinearMap w ≠ prob π E Q w
  apply Classical.byContradiction
  intro hn
  have eqword : ∀ w : List α, w.length ≤ 2*m+1 → prob π E P.toLinearMap w = prob π E Q w := by
    intro w hw; apply Classical.byContradiction; intro h; exact hn ⟨w,hw,h⟩
  have eqrev : ∀ w : List α, w.length ≤ 2*m+1 → prob π E L.toLinearMap w = prob π E Q w := by
    intro w hw
    rw [← reverse_word π E P.toLinearMap L.toLinearMap adj hP hL, eqword w.reverse (by simpa using hw), reverse_word π E Q Q sym hQ hQ]
  have hm : 1 ≤ m := by dsimp [m]; omega
  have dim : r+m = Fintype.card ι := by dsimp [m]; omega
  have rP : finrank ℝ (obs E P.toLinearMap 1) = r := by rw [obs_one_eq E hE _ hP,rankE]
  have rL : finrank ℝ (obs E L.toLinearMap 1) = r := by rw [obs_one_eq E hE _ hL,rankE]
  have fullP : obs E P.toLinearMap (m+1) = ⊤ := by simpa [rP,m] using full_horizon E hE sep P
  have fullL : obs E L.toLinearMap (m+1) = ⊤ := by simpa [rL,m] using full_horizon E hE sep L
  have dimP : ∀ j, j ≤ m → finrank ℝ (obs E P.toLinearMap j) = finrank ℝ ((obs E Q j).map Q) := by
    intro j hj
    exact relation_rank π pos E P L.toLinearMap Q adj sym psd hL hQ j (m+1) (by omega) fullL (fun w hw => eqword w (by omega))
  have dimL : ∀ j, j ≤ m → finrank ℝ (obs E L.toLinearMap j) = finrank ℝ ((obs E Q j).map Q) := by
    intro j hj
    exact relation_rank π pos E L P.toLinearMap Q (adj_swap adj) sym psd hP hQ j (m+1) (by omega) fullP (fun w hw => eqrev w (by omega))
  have dimQ : ∀ j, j ≤ m → finrank ℝ ((obs E Q j).map Q) = finrank ℝ (obs E Q j) := by
    intro j hj
    apply obs_map_inj_rank
    intro x hx hz
    exact inj x (obs_mono E Q hj hx) hz
  by_cases ht : obs E P.toLinearMap m = ⊤
  · have hdim := dimP m le_rfl
    rw [ht,finrank_top] at hdim
    have hfL : obs E L.toLinearMap m = ⊤ := Submodule.eq_top_of_finrank_eq ((dimL m le_rfl).trans hdim.symm)
    have hfQ : obs E Q m = ⊤ := Submodule.eq_top_of_finrank_eq ((dimQ m le_rfl).symm.trans hdim.symm)
    have hfMap : (obs E Q m).map Q = ⊤ := Submodule.eq_top_of_finrank_eq hdim.symm
    have surjQ : Function.Surjective Q := by
      apply LinearMap.range_eq_top.mp
      rw [LinearMap.range_eq_map]
      exact (congrArg (Submodule.map Q) hfQ).symm.trans hfMap
    have he := full_obs_identification π pos E hE sep P L.toLinearMap Q adj sym hL hQ m hfL hfQ surjQ eqword
    apply nonDB
    apply LinearMap.ext; intro x
    apply sub_eq_zero.mp
    apply ip_self_eq_zero π pos
    have h : ∀ y, ip π y (P x - L x) = 0 := by
      intro y
      rw [ip_sub_right]
      change ip π y (P.toLinearMap x) - ip π y (L.toLinearMap x) = 0
      rw [he, adj_swap adj,he, sym,sub_self]
    exact h _
  · have curveP := rank_curve E hE sep P r m rP hm dim ht
    have curveQ : ∀ j, 1 ≤ j → j ≤ m → finrank ℝ (obs E Q j) = r+j-1 := by
      intro j hj hjm
      rw [← dimQ j hjm, ← dimP j hjm, curveP j hj hjm]
    obtain ⟨F,Fword,Fker⟩ := transport_exists π pos E P L.toLinearMap Q adj sym psd hL hQ m (m+1) (by omega) fullL (fun w hw => eqword w (by omega))
    obtain ⟨G,Gword,Gker⟩ := transport_exists π pos E L P.toLinearMap Q (adj_swap adj) sym psd hP hQ m (m+1) (by omega) fullP (fun w hw => eqrev w (by omega))
    have statP : ∀ x, ip π root (P.toLinearMap x) = ip π root x := by intro x; rw [adj]; change ip π (L root) x = _; rw [hL]
    have statL : ∀ x, ip π root (L.toLinearMap x) = ip π root x := by intro x; rw [adj_swap adj]; change ip π (P root) x = _; rw [hP]
    have statQ : ∀ x, ip π root (Q x) = ip π root x := by intro x; rw [sym,hQ]
    have fixF := fix_curve π pos E hE sep P.toLinearMap Q F hP hQ statP statQ r m hm curveQ Fword
    have fixG := fix_curve π pos E hE sep L.toLinearMap Q G hL hQ statL statQ r m hm curveQ Gword
    let U := obs E Q m
    have udim : finrank ℝ U + 1 = finrank ℝ (Vec ι) := by
      change finrank ℝ (obs E Q m) + 1 = _
      rw [curveQ m hm le_rfl, Module.finrank_fintype_fun_eq_card]; omega
    have evalF : ∀ c : ShortWord α m →₀ ℝ, evalWords E P.toLinearMap m c = evalWords E Q m c := by
      intro c
      rw [← transfer_eval E P.toLinearMap Q F m Fword c]
      apply fixF
      rw [← evalWords_range]; exact ⟨c,rfl⟩
    have evalG : ∀ c : ShortWord α m →₀ ℝ, evalWords E L.toLinearMap m c = evalWords E Q m c := by
      intro c
      rw [← transfer_eval E L.toLinearMap Q G m Gword c]
      apply fixG
      rw [← evalWords_range]; exact ⟨c,rfl⟩
    have compress : ∀ x ∈ U, ∀ y ∈ U, ip π x (P.toLinearMap y) = ip π x (Q y) := by
      intro x hx y hy
      change x ∈ obs E Q m at hx; change y ∈ obs E Q m at hy
      rw [← evalWords_range] at hx hy
      obtain ⟨c,rfl⟩ := hx; obtain ⟨d,rfl⟩ := hy
      have he := pair_eval π E P.toLinearMap L.toLinearMap Q adj sym hL hQ m m (fun w hw => eqword w (by omega)) c d
      rwa [evalG,evalF] at he
    have central : ∀ a x, x ∈ U → ∀ y, y ∈ U → ip π (L.toLinearMap x) (diag (E a) (P.toLinearMap y)) = ip π (Q x) (diag (E a) (Q y)) := by
      intro a x hx y hy
      change x ∈ obs E Q m at hx; change y ∈ obs E Q m at hy
      rw [← evalWords_range] at hx hy
      obtain ⟨c,rfl⟩ := hx; obtain ⟨d,rfl⟩ := hy
      have he := central_pair_eval π E P.toLinearMap L.toLinearMap Q adj sym hL hQ m m (fun w hw => eqword w (by omega)) a c d
      rwa [evalG,evalF] at he
    exact nonDB (hyperplane_endgame π pos E hE sep P.toLinearMap L.toLinearMap Q adj sym psd U udim (root_mem E Q m) inj compress central)

theorem spd_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L : Vec ι ≃ₗ[ℝ] Vec ι) (Q : Op ι)
    (adj : IsAdj π P.toLinearMap L.toLinearMap) (sym : IsAdj π Q Q)
    (spd : ∀ x, x ≠ 0 → 0 < ip π x (Q x))
    (hP : P root = root) (hL : L root = root) (hQ : Q root = root)
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (nonDB : P.toLinearMap ≠ L.toLinearMap) :
    ∃ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 ∧ prob π E P.toLinearMap w ≠ prob π E Q w := by
  apply no_kernel_upper π pos E hE sep P L Q adj sym _ hP hL hQ r rankE hr _ nonDB
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact le_of_lt (spd x hx)
  · intro x _ hx
    by_contra! h
    have hh := spd x h
    rw [hx,ip_zero_right] at hh
    exact (lt_irrefl 0) hh

-- A real weighted adjoint is constructed rather than assumed as an extra
-- independent invertibility hypothesis on the reverse transition.
noncomputable def weightedAdj {ι : Type*} [Fintype ι] (π : Vec ι) (P : Op ι) : Op ι := by
  classical
  exact {
    toFun := fun x i => ip π x (P (Pi.single i (1 : ℝ))) / π i
    map_add' := by intro x y; ext i; simp [ip_add_left, add_div]
    map_smul' := by intro c x; ext i; simp [ip_smul_left, mul_div_assoc] }

theorem weightedAdj_spec {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i) (P : Op ι) :
    IsAdj π P (weightedAdj π P) := by
  classical
  intro x y
  have hsum : (∑ i : ι, y i • (Pi.single i (1 : ℝ) : Vec ι)) = y := by
    ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  conv_lhs => rw [← hsum, map_sum, ip_sum_right]
  unfold ip at *
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (∑ j, π j * x j * (y i • P (Pi.single i (1 : ℝ))) j) = _
  simp only [Pi.smul_apply, smul_eq_mul]
  change (∑ j, π j * x j * (y i * P (Pi.single i (1 : ℝ)) j)) = π i * ((∑ j, π j * x j * P (Pi.single i (1 : ℝ)) j) / π i) * y i
  rw [mul_comm (π i), div_mul_cancel₀ _ (ne_of_gt (pos i)), Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _; ring

theorem adj_unique {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i) (P L M : Op ι)
    (hL : IsAdj π P L) (hM : IsAdj π P M) : L = M := by
  apply LinearMap.ext; intro x
  apply sub_eq_zero.mp
  apply ip_self_eq_zero π pos
  have hh : ∀ y, ip π (L x - M x) y = 0 := by intro y; rw [ip_sub_left, ← hL, ← hM, sub_self]
  exact hh _

theorem adj_root {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i) (P L : Op ι)
    (adj : IsAdj π P L) (stat : ∀ x, ip π root (P x) = ip π root x) : L root = root := by
  apply sub_eq_zero.mp
  apply ip_self_eq_zero π pos
  have hh : ∀ y, ip π (L root-root) y = 0 := by intro y; rw [ip_sub_left, ← adj, stat, sub_self]
  exact hh _

theorem adj_injective {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i) (P L : Op ι)
    (adj : IsAdj π P L) (surj : Function.Surjective P) : Function.Injective L := by
  have hk : LinearMap.ker L = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    rw [Submodule.mem_bot]
    apply ip_self_eq_zero π pos
    obtain ⟨y, hy⟩ := surj x
    have h := adj x y
    rw [hy,hz,ip_zero_left] at h
    exact h
  exact LinearMap.ker_eq_bot.mp hk

theorem end_inj_surj {ι : Type*} [Fintype ι] (P : Op ι) (h : Function.Injective P) : Function.Surjective P :=
  LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (LinearMap.finrank_range_of_inj h))

-- Paper's scientific contract, with nonsingularity encoded as injectivity
-- in finite dimension, and non-DB encoded as failure of weighted symmetry.
theorem calibrated_spd_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P Q : Op ι) (nonSing : Function.Injective P)
    (statP : ∀ x, ip π root (P x) = ip π root x) (hP : P root = root) (hQ : Q root = root)
    (sym : IsAdj π Q Q) (spd : ∀ x, x ≠ 0 → 0 < ip π x (Q x))
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (nonDB : ¬ IsAdj π P P) :
    ∃ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 ∧ prob π E P w ≠ prob π E Q w := by
  let Pe := LinearEquiv.ofBijective P ⟨nonSing,end_inj_surj P nonSing⟩
  let L := weightedAdj π P
  have adj := weightedAdj_spec π pos P
  have hL := adj_root π pos P L adj statP
  have injL := adj_injective π pos P L adj (end_inj_surj P nonSing)
  let Le := LinearEquiv.ofBijective L ⟨injL,end_inj_surj L injL⟩
  have hne : Pe.toLinearMap ≠ Le.toLinearMap := by
    intro he
    apply nonDB
    change P = L at he
    change IsAdj π P L at adj
    rwa [← he] at adj
  exact spd_upper π pos E hE sep Pe Le Q adj sym spd hP hL hQ r rankE hr hne

theorem nonsingular_psd_is_spd {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (Q : Op ι) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x)) (inj : Function.Injective Q) :
    ∀ x, x ≠ 0 → 0 < ip π x (Q x) := by
  intro x hx
  apply lt_of_le_of_ne (psd x)
  intro he
  apply hx
  have hz := (psd_null π pos Q sym psd x).mp he.symm
  apply inj
  simpa using hz

-- Rank restriction in the general PSD case, without a no-kernel hypothesis.
theorem general_rank_lower {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L : Vec ι ≃ₗ[ℝ] Vec ι) (Q : Op ι)
    (adj : IsAdj π P.toLinearMap L.toLinearMap) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hP : P root = root) (hL : L root = root) (hQ : Q root = root)
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (eqword : ∀ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 → prob π E P.toLinearMap w = prob π E Q w) :
    Fintype.card ι - 1 ≤ finrank ℝ (LinearMap.range Q) := by
  let m := Fintype.card ι-r
  have hm : 1 ≤ m := by dsimp [m]; omega
  have dim : r+m = Fintype.card ι := by dsimp [m]; omega
  have rP : finrank ℝ (obs E P.toLinearMap 1) = r := by rw [obs_one_eq E hE _ hP,rankE]
  have rL : finrank ℝ (obs E L.toLinearMap 1) = r := by rw [obs_one_eq E hE _ hL,rankE]
  have fullL : obs E L.toLinearMap (m+1) = ⊤ := by simpa [rL,m] using full_horizon E hE sep L
  have dimP := relation_rank π pos E P L.toLinearMap Q adj sym psd hL hQ m (m+1) (by omega) fullL (fun w hw => eqword w (by change w.length ≤ 2*m+1; omega))
  have bound : Fintype.card ι - 1 ≤ finrank ℝ (obs E P.toLinearMap m) := by
    by_cases ht : obs E P.toLinearMap m = ⊤
    · rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card]; omega
    · rw [rank_curve E hE sep P r m rP hm dim ht m hm le_rfl]; omega
  rw [dimP] at bound
  have hle : (obs E Q m).map Q ≤ LinearMap.range Q := by rintro _ ⟨y,_,rfl⟩; exact ⟨y,rfl⟩
  exact bound.trans (Submodule.finrank_mono hle)

theorem calibrated_nonsingular_psd_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P Q : Op ι) (nonSing : Function.Injective P)
    (statP : ∀ x, ip π root (P x) = ip π root x) (hP : P root = root) (hQ : Q root = root)
    (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x)) (qinj : Function.Injective Q)
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (nonDB : ¬ IsAdj π P P) :
    ∃ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 ∧ prob π E P w ≠ prob π E Q w :=
  calibrated_spd_upper π pos E hE sep P Q nonSing statP hP hQ sym
    (nonsingular_psd_is_spd π pos Q sym psd qinj) r rankE hr nonDB

-- Any counterexample to the original theorem is necessarily corank one,
-- with a kernel encounter and a full comparator word space at the horizon.
theorem singular_reduction {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L : Vec ι ≃ₗ[ℝ] Vec ι) (Q : Op ι)
    (adj : IsAdj π P.toLinearMap L.toLinearMap) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hP : P root = root) (hL : L root = root) (hQ : Q root = root)
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (nonDB : P.toLinearMap ≠ L.toLinearMap)
    (eqword : ∀ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 → prob π E P.toLinearMap w = prob π E Q w) :
    finrank ℝ (LinearMap.ker Q) = 1 ∧ obs E Q (Fintype.card ι-r) = ⊤ ∧
      finrank ℝ (obs E P.toLinearMap (Fintype.card ι-r)) = Fintype.card ι-1 ∧
      finrank ℝ (obs E L.toLinearMap (Fintype.card ι-r)) = Fintype.card ι-1 := by
  classical
  let m := Fintype.card ι-r
  have hm : 1 ≤ m := by dsimp [m]; omega
  have dim : r+m = Fintype.card ι := by dsimp [m]; omega
  have enc : ∃ z ∈ obs E Q m, Q z = 0 ∧ z ≠ 0 := by
    by_contra! h
    obtain ⟨w,hw,hn⟩ := no_kernel_upper π pos E hE sep P L Q adj sym psd hP hL hQ r rankE hr h nonDB
    exact hn (eqword w hw)
  obtain ⟨z,hz,hqz,hnz⟩ := enc
  have zk : z ∈ LinearMap.ker Q := LinearMap.mem_ker.mpr hqz
  have kr : 1 ≤ finrank ℝ (LinearMap.ker Q) := by
    have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem z (LinearMap.ker Q)).mpr zk)
    rwa [finrank_span_singleton hnz] at h
  have qrank := general_rank_lower π pos E hE sep P L Q adj sym psd hP hL hQ r rankE hr eqword
  have rn := Q.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at rn
  have ker1 : finrank ℝ (LinearMap.ker Q) = 1 := by omega
  have rP : finrank ℝ (obs E P.toLinearMap 1) = r := by rw [obs_one_eq E hE _ hP,rankE]
  have rL : finrank ℝ (obs E L.toLinearMap 1) = r := by rw [obs_one_eq E hE _ hL,rankE]
  have fullP : obs E P.toLinearMap (m+1) = ⊤ := by simpa [rP,m] using full_horizon E hE sep P
  have fullL : obs E L.toLinearMap (m+1) = ⊤ := by simpa [rL,m] using full_horizon E hE sep L
  have eqrev : ∀ w : List α, w.length ≤ 2*m+1 → prob π E L.toLinearMap w = prob π E Q w := by
    intro w hw
    rw [← reverse_word π E P.toLinearMap L.toLinearMap adj hP hL, eqword w.reverse (by simpa [m] using hw), reverse_word π E Q Q sym hQ hQ]
  have dp := relation_rank π pos E P L.toLinearMap Q adj sym psd hL hQ m (m+1) (by omega) fullL (fun w hw => eqword w (by change w.length ≤ 2*m+1; omega))
  have dl := relation_rank π pos E L P.toLinearMap Q (adj_swap adj) sym psd hP hQ m (m+1) (by omega) fullP (fun w hw => eqrev w (by omega))
  have hle : (obs E Q m).map Q ≤ LinearMap.range Q := by rintro _ ⟨y,_,rfl⟩; exact ⟨y,rfl⟩
  have dupper := Submodule.finrank_mono hle
  have dproper : obs E P.toLinearMap m ≠ ⊤ := by
    intro ht
    rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card] at dp
    omega
  have dm := rank_curve E hE sep P r m rP hm dim dproper m hm le_rfl
  have dmap : finrank ℝ ((obs E Q m).map Q) = Fintype.card ι-1 := by omega
  have dr : 1 ≤ finrank ℝ (LinearMap.ker (Q.domRestrict (obs E Q m))) := by
    let v : obs E Q m := ⟨z,hz⟩
    have hv : v ≠ 0 := fun h => hnz (congrArg Subtype.val h)
    have hk : v ∈ LinearMap.ker (Q.domRestrict (obs E Q m)) := LinearMap.mem_ker.mpr hqz
    have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem v _).mpr hk)
    rwa [finrank_span_singleton hv] at h
  have dn := (Q.domRestrict (obs E Q m)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,dmap] at dn
  have topQ : obs E Q m = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have ht := Submodule.finrank_le (obs E Q m)
    rw [Module.finrank_fintype_fun_eq_card] at ht ⊢
    omega
  exact ⟨ker1,topQ,by change finrank ℝ (obs E P.toLinearMap m) = _; omega,by change finrank ℝ (obs E L.toLinearMap m) = _; omega⟩

-- Rank-two geometry used at the first null-line encounter.
theorem two_plane {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (y z : Vec ι) (hy : y ≠ 0) (hz : z ≠ 0) (ort : ip π y z = 0)
    (S : Submodule ℝ (Vec ι)) (hdim : finrank ℝ S ≤ 2) (hys : y ∈ S) (hzs : z ∈ S) :
    S = Submodule.span ℝ {y} ⊔ Submodule.span ℝ {z} := by
  let Y := Submodule.span ℝ {y}
  let Z := Submodule.span ℝ {z}
  have hbot : Y ⊓ Z = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hv.1
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hv.2
    have he : ip π v z = 0 := by rw [← ha,ip_smul_left,ort,mul_zero]
    rw [← hb,ip_smul_left] at he
    have hb0 := (mul_eq_zero.mp he).resolve_right (ne_of_gt (ip_self_pos π pos z hz))
    rw [Submodule.mem_bot,← hb,hb0,zero_smul]
  have hr := Submodule.finrank_sup_add_finrank_inf_eq Y Z
  rw [hbot,finrank_bot,add_zero] at hr
  change finrank ℝ ↥(Y ⊔ Z) = finrank ℝ (Submodule.span ℝ {y}) + finrank ℝ (Submodule.span ℝ {z}) at hr
  rw [finrank_span_singleton hy,finrank_span_singleton hz] at hr
  symm
  apply Submodule.eq_of_le_of_finrank_le (sup_le ((Submodule.span_singleton_le_iff_mem y S).mpr hys) ((Submodule.span_singleton_le_iff_mem z S).mpr hzs))
  exact hdim.trans_eq hr.symm

theorem diagonal_span {ι α : Type*} (E : α → Vec ι) (y : Vec ι) :
    (Submodule.span ℝ (Set.range E)).map (diag y) = Submodule.span ℝ (Set.range fun a => diag (E a) y) := by
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨x,⟨a,rfl⟩,rfl⟩
    exact ⟨a,by ext i; simp [mul_comm]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨E a,⟨a,rfl⟩,by ext i; simp [mul_comm]⟩

theorem image_kernel_exact {ι : Type*} [Fintype ι] (A B : Submodule ℝ (Vec ι)) (leAB : A ≤ B)
    (T : Op ι) (zeroA : ∀ x ∈ A, T x = 0)
    (dimB : finrank ℝ B ≤ finrank ℝ A + 2) (rankT : 2 ≤ finrank ℝ (B.map T)) :
    ∀ x ∈ B, T x = 0 → x ∈ A := by
  have hk : A.comap B.subtype ≤ LinearMap.ker (T.domRestrict B) := by
    intro x hx; exact LinearMap.mem_ker.mpr (zeroA x hx)
  have rn := (T.domRestrict B).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at rn
  have hdim : finrank ℝ (LinearMap.ker (T.domRestrict B)) ≤ finrank ℝ (A.comap B.subtype) := by
    rw [(Submodule.comapSubtypeEquivOfLe leAB).finrank_eq]; omega
  have he := Submodule.eq_of_le_of_finrank_le hk hdim
  intro x hx htx
  have h : (⟨x,hx⟩ : B) ∈ LinearMap.ker (T.domRestrict B) := LinearMap.mem_ker.mpr htx
  rw [← he] at h
  exact h

-- A nonzero centered diagonal orbit cannot have dimension below two.
theorem diagonal_orbit_rank {ι α : Type*} [Fintype ι] [Fintype α] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (y : Vec ι) (hy : y ≠ 0) (mean : ip π root y = 0) :
    2 ≤ finrank ℝ (Submodule.span ℝ (Set.range fun a => diag (E a) y)) := by
  let S := Submodule.span ℝ (Set.range fun a => diag (E a) y)
  have hd : ∀ a, diag (E a) y ∈ S := fun a => Submodule.subset_span ⟨a,rfl⟩
  have hys : y ∈ S := by
    rw [← sum_diag E hE y]; exact S.sum_mem (fun a _ => hd a)
  by_contra! h
  exact hy (centered_line_zero π pos E sep S (by dsimp [S]; omega) y hys hd mean)

-- Comparing the two diagonal orbits on the support of their shared null line.
theorem orbit_agreement {ι α : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (y v z g : Vec ι) (hz : z ≠ 0)
    (hy : ip π y z = 0) (_hv : ip π v z = 0) (hyg : diag g y = -z) (hvg : diag g v = -z)
    (mean : ip π root (y-v) = 0)
    (dy : ∀ a, ∃ c b : ℝ, diag (E a) y = c • y + b • z)
    (dv : ∀ a, ∃ c b : ℝ, diag (E a) v = c • v + b • z) : y = v := by
  have support : ∀ i, z i ≠ 0 → y i = v i ∧ y i ≠ 0 := by
    intro i hi
    have h1 := congrFun hyg i
    have h2 := congrFun hvg i
    simp only [diag_apply,Pi.neg_apply] at h1 h2
    have hg : g i ≠ 0 := by intro h; rw [h,zero_mul] at h1; exact hi (neg_eq_zero.mp h1.symm)
    exact ⟨mul_left_cancel₀ hg (h1.trans h2.symm), by intro h; rw [h,mul_zero] at h1; exact hi (neg_eq_zero.mp h1.symm)⟩
  have ha : ∀ a, ∃ c : ℝ, diag (E a) (y-v) = c • (y-v) := by
    intro a
    obtain ⟨c,b,h1⟩ := dy a
    obtain ⟨d,e,h2⟩ := dv a
    have equ : ∀ i, z i ≠ 0 → (c-d)*y i+(b-e)*z i=0 := by
      intro i hi
      have l := congrFun h1 i
      have r := congrFun h2 i
      simp only [diag_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at l r
      rw [← (support i hi).1] at r
      linarith
    have zpair : ip π ((c-d) • y+(b-e) • z) z = 0 := by
      unfold ip
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : z i = 0
      · simp [hi]
      · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,equ i hi,mul_zero,zero_mul]
    rw [ip_add_left,ip_smul_left,ip_smul_left,hy,mul_zero,zero_add] at zpair
    have he : b=e := sub_eq_zero.mp ((mul_eq_zero.mp zpair).resolve_right (ne_of_gt (ip_self_pos π pos z hz)))
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by by_contra! hh; exact hz (funext hh)
    have eqi := equ i hi
    rw [he,sub_self,zero_mul,add_zero] at eqi
    have hc : c=d := sub_eq_zero.mp ((mul_eq_zero.mp eqi).resolve_right (support i hi).2)
    refine ⟨c,?_⟩
    rw [map_sub,h1,h2,← hc,← he]
    ext i; simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  apply sub_eq_zero.mp
  apply centered_line_zero π pos E sep (Submodule.span ℝ {y-v}) _ (y-v) (Submodule.subset_span (Set.mem_singleton _)) _ mean
  · by_cases h : y-v=0
    · rw [h,Submodule.span_zero_singleton,finrank_bot]; omega
    · rw [finrank_span_singleton h]
  · intro a; obtain ⟨c,hc⟩ := ha a; exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩

theorem encounter_agreement {ι α : Type*} [Fintype ι] [Fintype α] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L Q F G : Op ι) (sym : IsAdj π Q Q) (hQ : Q root = root) (j : ℕ)
    (dim : finrank ℝ (obs E Q (j+1)) ≤ finrank ℝ (obs E Q j) + 2)
    (hF : ∀ w : List α, w.length ≤ j+1 → F (word E Q w) = word E P w)
    (hG : ∀ w : List α, w.length ≤ j+1 → G (word E Q w) = word E L w)
    (fixF : ∀ x ∈ obs E Q j, F x = x) (fixG : ∀ x ∈ obs E Q j, G x = x)
    (z : Vec ι) (hz : z ∈ obs E Q (j+1)) (hnz : z ≠ 0) (qz : Q z = 0) (fz : F z = 0) (gz : G z = 0)
    (ortP : ∀ x ∈ obs E Q j, ∀ v ∈ obs E Q j, ip π (P x-Q x) v = 0)
    (ortL : ∀ x ∈ obs E Q j, ∀ v ∈ obs E Q j, ip π (L x-Q x) v = 0) :
    ∀ x ∈ obs E Q (j+1), F x = G x := by
  let V := obs E Q j
  let B := obs E Q (j+1)
  let T : Op ι := F - LinearMap.id
  let R : Op ι := G - LinearMap.id
  let Y := B.map T
  let Z := B.map R
  have leVB : V ≤ B := obs_mono E Q (Nat.le_succ j)
  have zeroT : ∀ x ∈ V, T x = 0 := by intro x hx; simp [T,fixF x hx]
  have zeroR : ∀ x ∈ V, R x = 0 := by intro x hx; simp [R,fixG x hx]
  have dY : finrank ℝ Y ≤ 2 := by
    have hh := image_rank_le_diff V B leVB T zeroT
    change finrank ℝ B ≤ finrank ℝ V + 2 at dim
    change finrank ℝ Y + finrank ℝ V ≤ finrank ℝ B at hh; omega
  have dZ : finrank ℝ Z ≤ 2 := by
    have hh := image_rank_le_diff V B leVB R zeroR
    change finrank ℝ B ≤ finrank ℝ V + 2 at dim
    change finrank ℝ Z + finrank ℝ V ≤ finrank ℝ B at hh; omega
  have tz : T z = -z := by simp [T,fz]
  have rz : R z = -z := by simp [R,gz]
  have nzy : -z ∈ Y := Submodule.mem_map.mpr ⟨z,hz,tz⟩
  have nzz : -z ∈ Z := Submodule.mem_map.mpr ⟨z,hz,rz⟩
  have memzy : z ∈ Y := by simpa only [neg_neg] using Y.neg_mem nzy
  have memzz : z ∈ Z := by simpa only [neg_neg] using Z.neg_mem nzz
  have tstep : ∀ x ∈ V, ∀ a, T (diag (E a) (Q x)) = diag (E a) (P x-Q x) := by
    intro x hx a; simp [T,transfer_step E P Q F j hF a x hx,fixF x hx,map_sub]
  have rstep : ∀ x ∈ V, ∀ a, R (diag (E a) (Q x)) = diag (E a) (L x-Q x) := by
    intro x hx a; simp [R,transfer_step E L Q G j hG a x hx,fixG x hx,map_sub]
  have tspan : ∀ x ∈ V, Submodule.span ℝ (Set.range fun a => diag (E a) (P x-Q x)) ≤ Y := by
    intro x hx; apply Submodule.span_le.mpr; rintro _ ⟨a,rfl⟩
    exact Submodule.mem_map.mpr ⟨diag (E a) (Q x),step_mem E Q j a hx,tstep x hx a⟩
  have rspan : ∀ x ∈ V, Submodule.span ℝ (Set.range fun a => diag (E a) (L x-Q x)) ≤ Z := by
    intro x hx; apply Submodule.span_le.mpr; rintro _ ⟨a,rfl⟩
    exact Submodule.mem_map.mpr ⟨diag (E a) (Q x),step_mem E Q j a hx,rstep x hx a⟩
  have meanP : ∀ x ∈ V, ip π root (P x-Q x) = 0 := by intro x hx; rw [ip_symm]; exact ortP x hx root (root_mem E Q j)
  have meanL : ∀ x ∈ V, ip π root (L x-Q x) = 0 := by intro x hx; rw [ip_symm]; exact ortL x hx root (root_mem E Q j)
  have someY : ∃ x ∈ V, P x-Q x ≠ 0 := by
    by_contra! he
    have hker : B ≤ LinearMap.ker T := by
      apply obs_succ_generated E hE Q hQ j
      intro a x hx; apply LinearMap.mem_ker.mpr; rw [tstep x hx, he x hx, map_zero]
    have h := LinearMap.mem_ker.mp (hker hz)
    rw [tz] at h; exact hnz (neg_eq_zero.mp h)
  obtain ⟨x0,hx0,hy0⟩ := someY
  have rankY : 2 ≤ finrank ℝ Y := (diagonal_orbit_rank π pos E hE sep (P x0-Q x0) hy0 (meanP x0 hx0)).trans (Submodule.finrank_mono (tspan x0 hx0))
  have kerT := image_kernel_exact V B leVB T zeroT dim rankY
  have common : ∀ x ∈ V, P x-Q x = L x-Q x := by
    intro x hx
    let y := P x-Q x
    let v := L x-Q x
    by_cases hy : y = 0
    · have hd : ∀ a, diag (E a) v = 0 := by
        intro a
        have ht := tstep x hx a
        change T (diag (E a) (Q x)) = diag (E a) y at ht
        rw [hy,map_zero] at ht
        exact (rstep x hx a).symm.trans (zeroR _ (kerT _ (step_mem E Q j a hx) ht))
      have hv : v=0 := by rw [← sum_diag E hE v]; simp only [hd,Finset.sum_const_zero]
      exact hy.trans hv.symm
    · have spanY : Submodule.span ℝ (Set.range fun a => diag (E a) y) = Y :=
        Submodule.eq_of_le_of_finrank_le (tspan x hx) (dY.trans (diagonal_orbit_rank π pos E hE sep y hy (meanP x hx)))
      have hmem : -z ∈ (Submodule.span ℝ (Set.range E)).map (diag y) := by rw [diagonal_span,spanY]; exact nzy
      obtain ⟨g,hg,hgy⟩ := Submodule.mem_map.mp hmem
      have dgy : diag g y = -z := by ext i; have he := congrFun hgy i; simpa [mul_comm] using he
      have gen : diag g (Q x) ∈ B ∧ T (diag g (Q x)) = diag g y ∧ R (diag g (Q x)) = diag g v := by
        apply Submodule.span_induction (p := fun g _ => diag g (Q x) ∈ B ∧ T (diag g (Q x)) = diag g y ∧ R (diag g (Q x)) = diag g v) _ _ _ _ hg
        · rintro g ⟨a,rfl⟩; exact ⟨step_mem E Q j a hx,tstep x hx a,rstep x hx a⟩
        · have zdiag : ∀ u : Vec ι, diag 0 u = 0 := by intro u; ext i; simp
          simp [zdiag]
        · intro a b _ _ ha hb
          have ad : ∀ u : Vec ι, diag (a+b) u = diag a u + diag b u := by intro u; ext i; simp [add_mul]
          simp only [ad,map_add,ha.2.1,ha.2.2,hb.2.1,hb.2.2]
          exact ⟨B.add_mem ha.1 hb.1,trivial,trivial⟩
        · intro c a _ ha
          have sd : ∀ u : Vec ι, diag (c • a) u = c • diag a u := by intro u; ext i; simp [mul_assoc]
          simp only [sd,map_smul,ha.2.1,ha.2.2]
          exact ⟨B.smul_mem c ha.1,trivial,trivial⟩
      have wd : z-diag g (Q x) ∈ V := by
        apply kerT _ (B.sub_mem hz gen.1)
        rw [map_sub,tz,gen.2.1,dgy,sub_self]
      have dgv : diag g v = -z := by
        have hh := zeroR _ wd
        rw [map_sub,rz,gen.2.2] at hh
        exact (sub_eq_zero.mp hh).symm
      have hv : v ≠ 0 := by intro h; rw [h,map_zero] at dgv; exact hnz (neg_eq_zero.mp dgv.symm)
      have oy : ip π y z = 0 := by
        have hh := ortP x hx _ wd
        change ip π y (z-diag g (Q x)) = 0 at hh
        rw [ip_sub_right,ip_diag,dgy] at hh
        have hq : ip π (-z) (Q x) = 0 := by rw [sym,map_neg,qz,neg_zero,ip_zero_left]
        rw [hq,sub_zero] at hh; exact hh
      have ov : ip π v z = 0 := by
        have hh := ortL x hx _ wd
        change ip π v (z-diag g (Q x)) = 0 at hh
        rw [ip_sub_right,ip_diag,dgv] at hh
        have hq : ip π (-z) (Q x) = 0 := by rw [sym,map_neg,qz,neg_zero,ip_zero_left]
        rw [hq,sub_zero] at hh; exact hh
      have ymem : y ∈ Y := by rw [← sum_diag E hE y]; exact Y.sum_mem (fun a _ => tspan x hx (Submodule.subset_span ⟨a,rfl⟩))
      have vmem : v ∈ Z := by rw [← sum_diag E hE v]; exact Z.sum_mem (fun a _ => rspan x hx (Submodule.subset_span ⟨a,rfl⟩))
      have twoY := two_plane π pos y z hy hnz oy Y dY ymem memzy
      have twoZ := two_plane π pos v z hv hnz ov Z dZ vmem memzz
      have coef : ∀ (u : Vec ι) (S : Submodule ℝ (Vec ι)), S = Submodule.span ℝ {u} ⊔ Submodule.span ℝ {z} → (∀ a, diag (E a) u ∈ S) → ∀ a, ∃ c b : ℝ, diag (E a) u = c • u+b • z := by
        intro u S eq hs a
        have ha := hs a; rw [eq] at ha
        obtain ⟨s,hs,t,ht,he⟩ := Submodule.mem_sup.mp ha
        obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hs
        obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp ht
        exact ⟨c,b,by rw [hc,hb,he]⟩
      exact orbit_agreement π pos E sep y v z g hnz oy ov dgy dgv
        (by rw [ip_sub_right,meanP x hx,meanL x hx,sub_self])
        (coef y Y twoY (fun a => tspan x hx (Submodule.subset_span ⟨a,rfl⟩)))
        (coef v Z twoZ (fun a => rspan x hx (Submodule.subset_span ⟨a,rfl⟩)))
  have leker : B ≤ LinearMap.ker (F-G) := by
    apply obs_succ_generated E hE Q hQ j
    intro a x hx
    apply LinearMap.mem_ker.mpr
    change F (diag (E a) (Q x)) - G (diag (E a) (Q x)) = 0
    rw [transfer_step E P Q F j hF a x hx,transfer_step E L Q G j hG a x hx,fixF x hx,fixG x hx]
    have he : P x=L x := by have h := common x hx; exact sub_left_inj.mp h
    rw [he,sub_self]
  intro x hx
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (leker hx))

theorem agree_next {ι α : Type*} [Fintype ι] [Fintype α] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (E : α → Vec ι) (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L Q F G : Op ι) (hQ : Q root = root)
    (statP : ∀ x, ip π root (P x) = ip π root x) (statL : ∀ x, ip π root (L x) = ip π root x)
    (j : ℕ) (dim : finrank ℝ (obs E Q (j+1)) ≤ finrank ℝ (obs E Q j) + 1)
    (hF : ∀ w : List α, w.length ≤ j+1 → F (word E Q w) = word E P w)
    (hG : ∀ w : List α, w.length ≤ j+1 → G (word E Q w) = word E L w)
    (agree : ∀ x ∈ obs E Q j, F x = G x) : ∀ x ∈ obs E Q (j+1), F x = G x := by
  let T : Op ι := F-G
  let S := (obs E Q (j+1)).map T
  have hdim : finrank ℝ S ≤ 1 := by
    have hd := image_rank_le_diff (obs E Q j) (obs E Q (j+1)) (obs_mono E Q (Nat.le_succ j)) T (by intro x hx; simp [T,agree x hx])
    change finrank ℝ S + finrank ℝ (obs E Q j) ≤ finrank ℝ (obs E Q (j+1)) at hd; omega
  have hzero : ∀ x ∈ obs E Q j, P (F x) = L (F x) := by
    intro x hx
    let y := P (F x)-L (F x)
    have hq : Q x ∈ obs E Q (j+1) := by
      rw [← sum_diag E hE (Q x)]; exact Submodule.sum_mem _ (fun a _ => step_mem E Q j a hx)
    have hy : y ∈ S := by
      refine Submodule.mem_map.mpr ⟨Q x,hq,?_⟩
      simp [T,y,transfer_K E hE P Q F j hF x hx,transfer_K E hE L Q G j hG x hx,agree x hx]
    have hd : ∀ a, diag (E a) y ∈ S := by
      intro a; refine Submodule.mem_map.mpr ⟨diag (E a) (Q x),step_mem E Q j a hx,?_⟩
      simp [T,y,transfer_step E P Q F j hF a x hx,transfer_step E L Q G j hG a x hx,agree x hx,map_sub]
    have hm : ip π root y = 0 := by dsimp [y]; rw [ip_sub_right,statP,statL,sub_self]
    exact sub_eq_zero.mp (centered_line_zero π pos E sep S hdim y hy hd hm)
  have leker : obs E Q (j+1) ≤ LinearMap.ker T := by
    apply obs_succ_generated E hE Q hQ j
    intro a x hx; apply LinearMap.mem_ker.mpr
    simp only [T,LinearMap.sub_apply,transfer_step E P Q F j hF a x hx,transfer_step E L Q G j hG a x hx]
    rw [← agree x hx,hzero x hx,sub_self]
  intro x hx; exact sub_eq_zero.mp (LinearMap.mem_ker.mp (leker hx))

theorem map_rank_kernel_line {ι : Type*} [Fintype ι] (Q : Op ι) (ker1 : finrank ℝ (LinearMap.ker Q) = 1)
    (S : Submodule ℝ (Vec ι)) (z : Vec ι) (hz : z ∈ S) (qz : Q z = 0) (nz : z ≠ 0) :
    finrank ℝ S = finrank ℝ (S.map Q)+1 := by
  have ks : LinearMap.ker Q = Submodule.span ℝ {z} := by
    symm; apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem z (LinearMap.ker Q)).mpr (LinearMap.mem_ker.mpr qz))
    rw [ker1,finrank_span_singleton nz]
  have kle : LinearMap.ker Q ≤ S := by rw [ks]; exact (Submodule.span_singleton_le_iff_mem z S).mpr hz
  have eqk : LinearMap.ker (Q.domRestrict S) = (LinearMap.ker Q).comap S.subtype := by ext x; rfl
  have rn := (Q.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,eqk,(Submodule.comapSubtypeEquivOfLe kle).finrank_eq,ker1] at rn
  exact rn.symm

-- Under the full original observation contract, agreement through the bound
-- and non-DB force the I.3 common surjection on the entire state space.
theorem singular_common_transport {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L : Vec ι ≃ₗ[ℝ] Vec ι) (Q : Op ι)
    (adj : IsAdj π P.toLinearMap L.toLinearMap) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hP : P root = root) (hL : L root = root) (hQ : Q root = root)
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (nonDB : P.toLinearMap ≠ L.toLinearMap)
    (eqword : ∀ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 → prob π E P.toLinearMap w = prob π E Q w) :
    ∃ F : Op ι,
      (∀ w : List α, w.length ≤ Fintype.card ι-r → F (word E Q w) = word E P.toLinearMap w ∧ F (word E Q w) = word E L.toLinearMap w) ∧
      LinearMap.ker F = LinearMap.ker Q ∧ F root = root ∧ (∀ x, ip π root (F x) = ip π root x) ∧
      (∀ x y, ip π (F x) (P (F y)) = ip π x (Q y)) ∧
      (∀ a x y, ip π (L (F x)) (diag (E a) (P (F y))) = ip π (Q x) (diag (E a) (Q y))) := by
  classical
  let m := Fintype.card ι-r
  have hm : 1 ≤ m := by dsimp [m]; omega
  have dim : r+m = Fintype.card ι := by dsimp [m]; omega
  obtain ⟨ker1,topQ,dp,dl⟩ := singular_reduction π pos E hE sep P L Q adj sym psd hP hL hQ r rankE hr nonDB eqword
  change obs E Q m = ⊤ at topQ
  change finrank ℝ (obs E P.toLinearMap m) = _ at dp
  change finrank ℝ (obs E L.toLinearMap m) = _ at dl
  have rP : finrank ℝ (obs E P.toLinearMap 1) = r := by rw [obs_one_eq E hE _ hP,rankE]
  have rL : finrank ℝ (obs E L.toLinearMap 1) = r := by rw [obs_one_eq E hE _ hL,rankE]
  have fullP : obs E P.toLinearMap (m+1) = ⊤ := by simpa [rP,m] using full_horizon E hE sep P
  have fullL : obs E L.toLinearMap (m+1) = ⊤ := by simpa [rL,m] using full_horizon E hE sep L
  have eqrev : ∀ w : List α, w.length ≤ 2*m+1 → prob π E L.toLinearMap w = prob π E Q w := by
    intro w hw
    rw [← reverse_word π E P.toLinearMap L.toLinearMap adj hP hL, eqword w.reverse (by simpa [m] using hw), reverse_word π E Q Q sym hQ hQ]
  have dproper : obs E P.toLinearMap m ≠ ⊤ := by
    intro ht; rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card] at dp; omega
  have curveP := rank_curve E hE sep P r m rP hm dim dproper
  have eff : ∀ j, 1 ≤ j → j ≤ m → finrank ℝ ((obs E Q j).map Q) = r+j-1 := by
    intro j hj hjm
    rw [← relation_rank π pos E P L.toLinearMap Q adj sym psd hL hQ j (m+1) (by omega) fullL (fun w hw => eqword w (by change w.length ≤ 2*m+1; omega)),curveP j hj hjm]
  obtain ⟨F,Fword,Fker⟩ := transport_exists π pos E P L.toLinearMap Q adj sym psd hL hQ m (m+1) (by omega) fullL (fun w hw => eqword w (by change w.length ≤ 2*m+1; omega))
  obtain ⟨G,Gword,Gker⟩ := transport_exists π pos E L P.toLinearMap Q (adj_swap adj) sym psd hP hQ m (m+1) (by omega) fullP (fun w hw => eqrev w (by omega))
  have statP : ∀ x, ip π root (P.toLinearMap x) = ip π root x := by intro x; rw [adj]; change ip π (L root) x = _; rw [hL]
  have statL : ∀ x, ip π root (L.toLinearMap x) = ip π root x := by intro x; rw [adj_swap adj]; change ip π (P root) x = _; rw [hP]
  have statQ : ∀ x, ip π root (Q x) = ip π root x := by intro x; rw [sym,hQ]
  have enc : ∃ j : ℕ, j ≤ m ∧ ∃ z ∈ obs E Q j, Q z = 0 ∧ z ≠ 0 := by
    have hk : LinearMap.ker Q ≠ ⊥ := by intro h; rw [h,finrank_bot] at ker1; omega
    obtain ⟨z,hz,hnz⟩ := (Submodule.ne_bot_iff _).mp hk
    exact ⟨m,le_rfl,z,by rw [topQ]; trivial,LinearMap.mem_ker.mp hz,hnz⟩
  let e := Nat.find enc
  have he := Nat.find_spec enc
  change e ≤ m ∧ ∃ z ∈ obs E Q e, Q z=0 ∧ z≠0 at he
  obtain ⟨hem,z,hz,qz,nz⟩ := he
  have e2 : 2 ≤ e := by
    by_cases hl : e ≤ 1
    · have h1 := obs_mono E Q hl hz
      have hf := fix_initial E hE P.toLinearMap Q F hP hQ (fun w hw => Fword w (hw.trans hm)) z h1
      have hk := (Fker z (obs_mono E Q hem hz)).mpr qz
      exact False.elim (nz (hf.symm.trans hk))
    · omega
  let k := e-1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hke : k+1=e := by dsimp [k]; omega
  have hkm : k ≤ m := by omega
  have preinj : ∀ j, j ≤ k → ∀ x ∈ obs E Q j, Q x=0 → x=0 := by
    intro j hj x hx hqx
    by_cases nx : x=0
    · exact nx
    · have hn := Nat.find_min enc (show j < e by omega)
      exact False.elim (hn ⟨by omega,x,hx,hqx,nx⟩)
  have precurve : ∀ j, 1 ≤ j → j ≤ k → finrank ℝ (obs E Q j) = r+j-1 := by
    intro j hj hjk
    rw [← obs_map_inj_rank (obs E Q j) Q (preinj j hjk),eff j hj (by omega)]
  have postcurve : ∀ j, e ≤ j → j ≤ m → finrank ℝ (obs E Q j) = r+j := by
    intro j hej hjm
    rw [map_rank_kernel_line Q ker1 (obs E Q j) z (obs_mono E Q hej hz) qz nz,eff j (by omega) hjm]; omega
  have fixF := fix_curve π pos E hE sep P.toLinearMap Q F hP hQ statP statQ r k hk precurve (fun w hw => Fword w (hw.trans hkm))
  have fixG := fix_curve π pos E hE sep L.toLinearMap Q G hL hQ statL statQ r k hk precurve (fun w hw => Gword w (hw.trans hkm))
  have compression : ∀ x ∈ obs E Q k, ∀ y ∈ obs E Q k, ip π x (P.toLinearMap y) = ip π x (Q y) := by
    intro x hx y hy
    have fx := fixG x hx; have fy := fixF y hy
    rw [← evalWords_range] at hx hy
    obtain ⟨c,rfl⟩ := hx; obtain ⟨d,rfl⟩ := hy
    rw [transfer_eval E L.toLinearMap Q G k (fun w hw => Gword w (hw.trans hkm))] at fx
    rw [transfer_eval E P.toLinearMap Q F k (fun w hw => Fword w (hw.trans hkm))] at fy
    have h := pair_eval π E P.toLinearMap L.toLinearMap Q adj sym hL hQ k k (fun w hw => eqword w (by change w.length ≤ 2*m+1; omega)) c d
    rwa [fx,fy] at h
  have ortP : ∀ x ∈ obs E Q k, ∀ v ∈ obs E Q k, ip π (P.toLinearMap x-Q x) v = 0 := by
    intro x hx v hv; rw [ip_symm,ip_sub_right,compression v hv x hx,sub_self]
  have ortL : ∀ x ∈ obs E Q k, ∀ v ∈ obs E Q k, ip π (L.toLinearMap x-Q x) v = 0 := by
    intro x hx v hv; rw [ip_sub_left,← adj,← sym,compression x hx v hv,sub_self]
  have hdim : finrank ℝ (obs E Q (k+1)) ≤ finrank ℝ (obs E Q k)+2 := by
    rw [hke,postcurve e le_rfl hem,precurve k hk le_rfl]; omega
  have zm : z ∈ obs E Q m := obs_mono E Q hem hz
  have agreeE : ∀ x ∈ obs E Q e, F x = G x := by
    rw [← hke]
    exact encounter_agreement π pos E hE sep P.toLinearMap L.toLinearMap Q F G sym hQ k hdim
      (fun w hw => Fword w (by omega)) (fun w hw => Gword w (by omega)) fixF fixG z (by rwa [hke]) nz qz ((Fker z zm).mpr qz) ((Gker z zm).mpr qz) ortP ortL
  have agree : ∀ t, e+t ≤ m → ∀ x ∈ obs E Q (e+t), F x = G x := by
    intro t; induction t with
    | zero => simpa using (fun _ : e ≤ m => agreeE)
    | succ t ih =>
      intro ht
      rw [show e+(t+1)=e+t+1 by omega] at ht ⊢
      apply agree_next π pos E hE sep P.toLinearMap L.toLinearMap Q F G hQ statP statL (e+t)
      · rw [postcurve (e+t+1) (by omega) ht,postcurve (e+t) (by omega) (by omega)]; omega
      · intro w hw; exact Fword w (hw.trans ht)
      · intro w hw; exact Gword w (hw.trans ht)
      · exact ih (by omega)
  have am := agree (m-e) (by omega)
  rw [show e+(m-e)=m by omega,topQ] at am
  have FG : ∀ x, F x = G x := fun x => am x (by trivial)
  have fm : ∀ x, x ∈ obs E Q m := by intro x; rw [topQ]; trivial
  have mean : ∀ x, ip π root (F x) = ip π root x := fun x => transfer_mean π E P.toLinearMap Q F m Fword (fun w hw => eqword w (by change w.length ≤ 2*m+1; omega)) x (fm x)
  refine ⟨F,?_,?_,?_,mean,?_,?_⟩
  · intro w hw; exact ⟨Fword w hw, (FG _).trans (Gword w hw)⟩
  · ext x; exact Fker x (fm x)
  · exact Fword [] (by simp)
  · intro x y
    obtain ⟨c,hc⟩ : x ∈ LinearMap.range (evalWords E Q m) := by rw [evalWords_range]; exact fm x
    obtain ⟨d,hd⟩ : y ∈ LinearMap.range (evalWords E Q m) := by rw [evalWords_range]; exact fm y
    rw [← hc,← hd,FG (evalWords E Q m c),transfer_eval E L.toLinearMap Q G m Gword,transfer_eval E P.toLinearMap Q F m Fword]
    exact pair_eval π E P.toLinearMap L.toLinearMap Q adj sym hL hQ m m (fun w hw => eqword w (by change w.length ≤ 2*m+1; omega)) c d
  · intro a x y
    obtain ⟨c,hc⟩ : x ∈ LinearMap.range (evalWords E Q m) := by rw [evalWords_range]; exact fm x
    obtain ⟨d,hd⟩ : y ∈ LinearMap.range (evalWords E Q m) := by rw [evalWords_range]; exact fm y
    rw [← hc,← hd,FG (evalWords E Q m c),transfer_eval E L.toLinearMap Q G m Gword,transfer_eval E P.toLinearMap Q F m Fword]
    exact central_pair_eval π E P.toLinearMap L.toLinearMap Q adj sym hL hQ m m (fun w hw => eqword w (by change w.length ≤ 2*m+1; omega)) a c d

-- I.4: determinant identity for the last diagonal inverse entry of two
-- coordinate systems with the same codimension-one compression.
theorem bottom_inverse_eq {H U : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (S T : (U × ℝ) ≃ₗ[ℝ] H) (D : H ≃ₗ[ℝ] H)
    (top : ∀ x : U, (S.symm (D (S (x,0)))).1 = (T.symm (D (T (x,0)))).1) :
    (S.symm (D.symm (S (0,1)))).2 = (T.symm (D.symm (T (0,1)))).2 := by
  classical
  let K := Module.Free.ChooseBasisIndex ℝ U
  let b := Module.Free.chooseBasis ℝ U
  let B := b.prod (Basis.singleton Unit ℝ)
  let B1 := B.map S
  let B2 := B.map T
  let X := LinearMap.toMatrix B1 B1 D.toLinearMap
  let Y := LinearMap.toMatrix B2 B2 D.toLinearMap
  let Xi := LinearMap.toMatrix B1 B1 D.symm.toLinearMap
  let Yi := LinearMap.toMatrix B2 B2 D.symm.toLinearMap
  let M := LinearMap.toMatrix B1 B2 (LinearMap.id : H →ₗ[ℝ] H)
  let N := LinearMap.toMatrix B2 B1 (LinearMap.id : H →ₗ[ℝ] H)
  have MN : M*N=1 := by dsimp [M,N]; rw [← LinearMap.toMatrix_comp]; simpa only [LinearMap.id_comp] using LinearMap.toMatrix_id B2
  have NM : N*M=1 := by dsimp [M,N]; rw [← LinearMap.toMatrix_comp]; simpa only [LinearMap.id_comp] using LinearMap.toMatrix_id B1
  have hY : Y = M*X*N := by
    dsimp [Y,M,X,N]; rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]; simp
  have deteq : X.det = Y.det := by
    rw [hY,Matrix.det_mul_comm (M*X) N,← Matrix.mul_assoc,NM,Matrix.one_mul]
  have invX : Xi*X=1 := by
    dsimp [Xi,X]; rw [← LinearMap.toMatrix_comp]
    have he : D.symm.toLinearMap.comp D.toLinearMap = LinearMap.id := by ext x; simp
    rw [he,LinearMap.toMatrix_id]
  have invY : Yi*Y=1 := by
    dsimp [Yi,Y]; rw [← LinearMap.toMatrix_comp]
    have he : D.symm.toLinearMap.comp D.toLinearMap = LinearMap.id := by ext x; simp
    rw [he,LinearMap.toMatrix_id]
  have nx : X.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse invX
  have ny : Y.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse invY
  let last : K ⊕ Unit := Sum.inr ()
  have block : ∀ i j : K, X (Sum.inl i) (Sum.inl j) = Y (Sum.inl i) (Sum.inl j) := by
    intro i j
    simp only [X,Y,LinearMap.toMatrix_apply',B1,B2,Basis.map_apply]
    change B.repr (S.symm (D (S (B (Sum.inl j))))) (Sum.inl i) = B.repr (T.symm (D (T (B (Sum.inl j))))) (Sum.inl i)
    simp only [B,Basis.prod_repr_inl,Basis.prod_apply,Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply]
    rw [top]
  have update_det (A : Matrix (K ⊕ Unit) (K ⊕ Unit) ℝ) :
      (A.updateRow last (Pi.single last 1)).det = (Matrix.of (fun i j : K => A (Sum.inl i) (Sum.inl j))).det := by
    have he : A.updateRow last (Pi.single last 1) = Matrix.fromBlocks (Matrix.of (fun i j : K => A (Sum.inl i) (Sum.inl j))) (Matrix.of (fun (i : K) (j : Unit) => A (Sum.inl i) (Sum.inr j))) 0 1 := by
      -- The off-diagonal block can have arbitrary entries.
      ext i j
      cases i <;> cases j <;> simp [last,Matrix.updateRow_apply,Matrix.fromBlocks,Pi.single_apply]
    rw [he,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  have adj_eq : X.adjugate last last = Y.adjugate last last := by
    rw [Matrix.adjugate_apply,Matrix.adjugate_apply,update_det,update_det]
    congr 1; ext i j; exact block i j
  have inv_eq : Xi last last = Yi last last := by
    rw [← Matrix.inv_eq_left_inv invX,← Matrix.inv_eq_left_inv invY]
    rw [Matrix.nonsing_inv_apply X (isUnit_iff_ne_zero.mpr nx),Matrix.nonsing_inv_apply Y (isUnit_iff_ne_zero.mpr ny)]
    simp only [Matrix.smul_apply,smul_eq_mul]
    -- Unit inverses are reciprocals of the determinants.
    have hx : (↑(isUnit_iff_ne_zero.mpr nx).unit⁻¹ : ℝ) = X.det⁻¹ := by simp
    have hy : (↑(isUnit_iff_ne_zero.mpr ny).unit⁻¹ : ℝ) = Y.det⁻¹ := by simp
    rw [hx,hy,deteq,adj_eq]
  simp only [Xi,Yi,LinearMap.toMatrix_apply',B1,B2,Basis.map_apply] at inv_eq
  change B.repr (S.symm (D.symm (S (B last)))) last = B.repr (T.symm (D.symm (T (B last)))) last at inv_eq
  simpa only [last,B,Basis.prod_repr_inr,Basis.prod_apply,Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,Basis.singleton_apply,Basis.singleton_repr] using inv_eq

-- Root-resolvent cross identity; no analytic continuation or eigenvalue
-- division is assumed. All inverses here are actual finite-dimensional maps.
theorem root_inverse_product {H U : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (S T : (U × ℝ) ≃ₗ[ℝ] H) (D : H ≃ₗ[ℝ] H)
    (top : ∀ x : U, (S.symm (D (S (x,0)))).1 = (T.symm (D (T (x,0)))).1)
    (u : U) (rt : S (u,0) = T (u,0)) (f : H →ₗ[ℝ] ℝ)
    (fs : ∀ x : U, f (S (x,0)) = f (T (x,0)))
    (nz : (T.symm (D.symm (T (0,1)))).2 ≠ 0) :
    (S.symm (D.symm (S (u,0)))).2 * f (D.symm (S (0,1))) =
    (T.symm (D.symm (T (u,0)))).2 * f (D.symm (T (0,1))) := by
  let h := S (u,0)
  let r := S (0,1)
  let w := T (0,1)
  let d := (T.symm (D.symm w)).2
  have deq : (S.symm (D.symm r)).2 = d := bottom_inverse_eq S T D top
  have hd : d ≠ 0 := nz
  let ts := (S.symm (D.symm h)).2
  let tt := (T.symm (D.symm h)).2
  let vs := D.symm h - (ts/d) • D.symm r
  let vt := D.symm h - (tt/d) • D.symm w
  have zs : (S.symm vs).2 = 0 := by
    simp only [vs,map_sub,map_smul,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,deq]
    change ts-ts/d*d=0; rw [div_mul_cancel₀ _ hd,sub_self]
  have zt : (T.symm vt).2 = 0 := by
    simp only [vt,map_sub,map_smul,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
    change tt-tt/d*d=0; rw [div_mul_cancel₀ _ hd,sub_self]
  let xs := (S.symm vs).1
  let xt := (T.symm vt).1
  have es : S (xs,0) = vs := by
    have he : (xs,0) = S.symm vs := by ext <;> simp [xs,zs]
    rw [he,LinearEquiv.apply_symm_apply]
  have et : T (xt,0) = vt := by
    have he : (xt,0) = T.symm vt := by ext <;> simp [xt,zt]
    rw [he,LinearEquiv.apply_symm_apply]
  have ps : (S.symm (D (S (xs,0)))).1 = u := by
    rw [es]; simp only [vs,map_sub,map_smul,LinearEquiv.apply_symm_apply,h,r,LinearEquiv.symm_apply_apply,Prod.fst_sub,Prod.smul_fst,smul_zero,sub_zero]
  have pt : (T.symm (D (T (xt,0)))).1 = u := by
    rw [et]; simp only [vt,map_sub,map_smul,LinearEquiv.apply_symm_apply,h,rt,w,LinearEquiv.symm_apply_apply,Prod.fst_sub,Prod.smul_fst,smul_zero,sub_zero]
  let M : U →ₗ[ℝ] U := (LinearMap.fst ℝ U ℝ).comp (T.symm.toLinearMap.comp (D.toLinearMap.comp (T.toLinearMap.comp (LinearMap.inl ℝ U ℝ))))
  have inj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hzero : (T.symm (D (T (x,0)))).1 = 0 := LinearMap.mem_ker.mp hx
    let a := (T.symm (D (T (x,0)))).2
    have he : T.symm (D (T (x,0))) = (0,a) := by ext <;> simp [hzero,a]
    have he' := congrArg T he
    simp only [LinearEquiv.apply_symm_apply] at he'
    have hw : T (0,a) = a • w := by
      have hpair : a • ((0,1) : U × ℝ) = (0,a) := by simp
      rw [← hpair,map_smul]
    rw [hw] at he'
    have hr := congrArg (fun v => T.symm (D.symm v)) he'
    simp only [LinearEquiv.symm_apply_apply,map_smul] at hr
    have ha := congrArg Prod.snd hr
    simp only [Prod.smul_snd,smul_eq_mul] at ha
    change 0 = a*d at ha
    have a0 := (mul_eq_zero.mp ha.symm).resolve_right hd
    rw [a0,zero_smul] at hr
    rw [Submodule.mem_bot]
    exact congrArg Prod.fst hr
  have eqx : xs=xt := inj (by change (T.symm (D (T (xs,0)))).1 = (T.symm (D (T (xt,0)))).1; rw [← top,ps,pt])
  have eqv : f vs = f vt := by rw [← es,← et,eqx]; exact fs xt
  simp only [vs,vt,map_sub,map_smul,smul_eq_mul] at eqv
  have hp : ts*f (D.symm r)=tt*f (D.symm w) := by
    have he : ts/d*f (D.symm r)=tt/d*f (D.symm w) := by linarith
    field_simp at he
    exact he
  simpa only [ts,tt,h,rt,r,w] using hp

-- A rational sum with distinct poles and a nonzero residue is nonzero off a
-- finite exceptional set. This avoids analytic assumptions on the spectrum.
noncomputable def rationalNumerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e a : Vec ι) : Polynomial ℝ := ∑ i, Polynomial.C (a i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (e j))

theorem rational_numerator_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e a : Vec ι) (lam : ℝ) (hn : ∀ i, lam ≠ e i) :
    (rationalNumerator e a).eval lam = (∑ i, a i / (lam-e i)) * ∏ i, (lam-e i) := by
  simp only [rationalNumerator,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.mul_prod_erase Finset.univ (fun j => lam-e j) (Finset.mem_univ i)]
  field_simp [sub_ne_zero.mpr (hn i)]; ring

theorem rational_numerator_nonzero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e a : Vec ι) (sep : Function.Injective e) (nz : ∃ i, a i ≠ 0) : rationalNumerator e a ≠ 0 := by
  obtain ⟨i,hi⟩ := nz
  intro h
  have he : (rationalNumerator e a).eval (e i) = a i * ∏ j ∈ Finset.univ.erase i, (e i-e j) := by
    simp only [rationalNumerator,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X]
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      have hz : ∏ k ∈ Finset.univ.erase j, (e i-e k) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm,Finset.mem_univ i⟩); simp
      rw [hz,mul_zero]
    · simp
  rw [h,Polynomial.eval_zero] at he
  have hprod : (∏ j ∈ Finset.univ.erase i, (e i-e j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro j hj; exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (sep h).symm)
  exact (mul_ne_zero hi hprod) he.symm

-- A finite exceptional set cannot cover a nonempty real interval; use an
-- explicit injection of naturals into that interval rather than topology.
theorem exists_interval_avoid (s : Finset ℝ) (a b : ℝ) (hab : a < b) : ∃ x, a < x ∧ x < b ∧ x ∉ s := by
  let f : ℕ → ℝ := fun n => a+(b-a)/(n+2)
  have inj : Function.Injective f := by
    intro n m h
    have hn : (n:ℝ)+2 ≠ 0 := by positivity
    have hm : (m:ℝ)+2 ≠ 0 := by positivity
    change a+(b-a)/((n:ℝ)+2)=a+(b-a)/((m:ℝ)+2) at h
    have h' : (b-a)/((n:ℝ)+2)=(b-a)/((m:ℝ)+2) := by linarith
    have hh := (div_eq_div_iff hn hm).mp h'
    have hm0 : (b-a)*((m:ℝ)-(n:ℝ))=0 := by linarith [hh]
    have eq : (n:ℝ)=(m:ℝ) := by have h := (mul_eq_zero.mp hm0).resolve_left (by linarith : b-a ≠ 0); linarith
    exact_mod_cast eq
  have hfin : (f ⁻¹' (↑s : Set ℝ)).Finite := s.finite_toSet.preimage inj.injOn
  obtain ⟨n,hn⟩ := Finset.exists_not_mem hfin.toFinset
  have hden : 1 < (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < b-a := by linarith
  refine ⟨f n,?_,?_,?_⟩
  · dsimp [f]; linarith [div_pos hp (by linarith : 0 < (n:ℝ)+2)]
  · dsimp [f]; have h := (div_lt_iff₀ (by linarith : 0 < (n:ℝ)+2)).mpr (by nlinarith [mul_pos hp (show 0 < (n:ℝ)+2-1 by linarith)] : b-a < (b-a)*((n:ℝ)+2)); linarith
  · intro h; exact hn (hfin.mem_toFinset.mpr h)

theorem separating_emission {ι α : Type*} [Fintype ι] (E : α → Vec ι)
    (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j) :
    ∃ e ∈ Submodule.span ℝ (Set.range E), Function.Injective e := by
  classical
  let U := Submodule.span ℝ (Set.range E)
  have aux : ∀ s : Finset (ι × ι), (∀ p ∈ s, p.1 ≠ p.2) → ∃ e ∈ U, ∀ p ∈ s, e p.1 ≠ e p.2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0,U.zero_mem,by simp⟩
    | @insert p s hps ih =>
      intro hs
      obtain ⟨e,he,hsE⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      obtain ⟨a,ha⟩ := sep p.1 p.2 (hs p (Finset.mem_insert_self _ _))
      let bad := (insert p s).image (fun q => -(e q.1-e q.2)/(E a q.1-E a q.2))
      obtain ⟨t,ht⟩ := Finset.exists_not_mem bad
      refine ⟨e+t • E a,U.add_mem he (U.smul_mem t (Submodule.subset_span ⟨a,rfl⟩)),?_⟩
      intro q hq h
      have hd : e q.1-e q.2+t*(E a q.1-E a q.2)=0 := by
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h; linarith
      by_cases hn : E a q.1-E a q.2=0
      · rw [hn,mul_zero,add_zero] at hd
        have hqs : q ∈ s := by
          rcases Finset.mem_insert.mp hq with h | h
          · subst q; exact False.elim (ha (sub_eq_zero.mp hn))
          · exact h
        exact hsE q hqs (sub_eq_zero.mp hd)
      · have heq : t=-(e q.1-e q.2)/(E a q.1-E a q.2) := by apply (eq_div_iff hn).mpr; linarith
        apply ht; rw [heq]; exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  let s := Finset.univ.filter (fun p : ι × ι => p.1 ≠ p.2)
  obtain ⟨e,he,hs⟩ := aux s (fun p hp => (Finset.mem_filter.mp hp).2)
  refine ⟨e,he,?_⟩
  intro i j h
  by_cases hn : i=j
  · exact hn
  · exact False.elim (hs (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩) h)

noncomputable def diagonalShift {ι : Type*} (e : Vec ι) (l : ℝ) (hn : ∀ i, l ≠ e i) : Vec ι ≃ₗ[ℝ] Vec ι :=
  LinearEquiv.ofLinear (diag (fun i => l-e i)) (diag (fun i => (l-e i)⁻¹))
    (by ext x i; simp [mul_assoc,sub_ne_zero.mpr (hn i)])
    (by ext x i; simp [mul_assoc,sub_ne_zero.mpr (hn i)])

theorem diagonalShift_symm_apply {ι : Type*} (e : Vec ι) (l : ℝ) (hn : ∀ i, l ≠ e i) (x : Vec ι) (i : ι) :
    (diagonalShift e l hn).symm x i = (l-e i)⁻¹*x i := rfl

theorem diagonalShift_apply {ι : Type*} (e : Vec ι) (l : ℝ) (hn : ∀ i, l ≠ e i) (x : Vec ι) :
    diagonalShift e l hn x = l • x-diag e x := by ext i; change (l-e i)*x i = l*x i-e i*x i; ring

theorem diagonalShift_selfadj {ι : Type*} [Fintype ι] (π e : Vec ι) (l : ℝ) (hn : ∀ i, l ≠ e i) (x y : Vec ι) :
    ip π x ((diagonalShift e l hn).symm y) = ip π ((diagonalShift e l hn).symm x) y := by
  exact ip_diag π _ x y

theorem rational_ip_eval {ι : Type*} [Fintype ι] (π e x y : Vec ι) (l : ℝ) (hn : ∀ i, l ≠ e i) :
    ip π x ((diagonalShift e l hn).symm y) = ∑ i, (π i*x i*y i)/(l-e i) := by
  unfold ip; apply Finset.sum_congr rfl; intro i _; rw [diagonalShift_symm_apply]; ring

-- Nonzero vectors z,w give nonzero rational numerators for <1,Rz>
-- and <w,Rw>. Thus a finite forbidden set is sufficient.
theorem resolvent_generic {ι : Type*} [Fintype ι] (π : Vec ι) (pos : ∀ i, 0 < π i)
    (e z w : Vec ι) (sep : Function.Injective e) (nz : z ≠ 0) (nw : w ≠ 0) :
    ∃ bad : Finset ℝ, ∀ l, l ∉ bad → ∃ hn : ∀ i, l ≠ e i,
      ip π root ((diagonalShift e l hn).symm z) ≠ 0 ∧ ip π w ((diagonalShift e l hn).symm w) ≠ 0 := by
  classical
  let a : Vec ι := fun i => π i*root i*z i
  let b : Vec ι := fun i => π i*w i*w i
  have ha : ∃ i, a i ≠ 0 := by
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by by_contra! h; exact nz (funext h)
    exact ⟨i,by dsimp [a,root]; exact mul_ne_zero (mul_ne_zero (ne_of_gt (pos i)) one_ne_zero) hi⟩
  have hb : ∃ i, b i ≠ 0 := by
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by by_contra! h; exact nw (funext h)
    exact ⟨i,mul_ne_zero (mul_ne_zero (ne_of_gt (pos i)) hi) hi⟩
  have pa := Polynomial.finite_setOf_isRoot (rational_numerator_nonzero e a sep ha)
  have pb := Polynomial.finite_setOf_isRoot (rational_numerator_nonzero e b sep hb)
  let bad := Finset.univ.image e ∪ pa.toFinset ∪ pb.toFinset
  refine ⟨bad,?_⟩
  intro l hl
  have hn : ∀ i, l ≠ e i := by
    intro i he; apply hl; apply Finset.mem_union_left; apply Finset.mem_union_left; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩
  refine ⟨hn,?_,?_⟩
  · intro h
    rw [rational_ip_eval] at h
    change (∑ i, a i / (l-e i))=0 at h
    have he := rational_numerator_eval e a l hn
    rw [h,zero_mul] at he
    exact hl (Finset.mem_union_left _ (Finset.mem_union_right _ (pa.mem_toFinset.mpr he)))
  · intro h
    rw [rational_ip_eval] at h
    change (∑ i, b i / (l-e i))=0 at h
    have he := rational_numerator_eval e b l hn
    rw [h,zero_mul] at he
    exact hl (Finset.mem_union_right _ (pb.mem_toFinset.mpr he))

-- Real affine factors with a shared intercept cannot have a nonnegative
-- product outside a finite set unless their slopes are identical.
theorem affine_negative_avoid (b d : ℝ) (hne : b ≠ d) (bad : Finset ℝ) :
    ∃ x, x ∉ bad ∧ (1-b*x)*(1-d*x) < 0 := by
  let x0 : ℝ := if b+d=0 then 2/b else 2/(b+d)
  have neg : (1-b*x0)*(1-d*x0) < 0 := by
    by_cases h : b+d=0
    · have nb : b ≠ 0 := by intro hb; apply hne; linarith
      have hd : d = -b := by linarith
      simp only [x0,h,if_true]
      rw [hd]
      have hh : b*(2/b)=2 := by field_simp
      rw [hh,neg_mul,hh]; norm_num
    · simp only [x0,h,if_false]
      have he : (1-b*(2/(b+d)))*(1-d*(2/(b+d))) = -((b-d)/(b+d))^2 := by field_simp; ring
      rw [he]; exact neg_neg_of_pos (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) h))
  let p := 1-b*x0
  let q := 1-d*x0
  let eps := min (|p| /(2*(|b| +1))) (|q| /(2*(|d| +1)))
  have pn : p ≠ 0 := by intro h; change p*q < 0 at neg; rw [h,zero_mul] at neg; linarith
  have qn : q ≠ 0 := by intro h; change p*q < 0 at neg; rw [h,mul_zero] at neg; linarith
  have ep : 0 < eps := by dsimp [eps]; exact lt_min (div_pos (abs_pos.mpr pn) (by positivity)) (div_pos (abs_pos.mpr qn) (by positivity))
  obtain ⟨x,hlo,hhi,hnot⟩ := exists_interval_avoid bad (x0-eps) (x0+eps) (by linarith)
  have hab : |x-x0| < eps := abs_lt.mpr ⟨by linarith,by linarith⟩
  have bounds (a v : ℝ) (vn : v ≠ 0) (hle : eps ≤ |v| /(2*(|a| +1))) : |a*(x-x0)| < |v| := by
    rw [abs_mul]
    have h1 : |a| *|x-x0| ≤ |a| *eps := mul_le_mul_of_nonneg_left (le_of_lt hab) (abs_nonneg _)
    have h2 : |a| *eps ≤ |a| *(|v| /(2*(|a| +1))) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have h3 : |a| *(|v| /(2*(|a| +1))) < |v| := by
      rw [← mul_div_assoc]; apply (div_lt_iff₀ (by positivity : 0 < 2*(|a| +1))).mpr
      nlinarith [abs_nonneg a,abs_pos.mpr vn, mul_nonneg (abs_nonneg a) (abs_nonneg v)]
    exact lt_of_le_of_lt (h1.trans h2) h3
  have hp := abs_lt.mp (bounds b p pn (min_le_left _ _))
  have hq := abs_lt.mp (bounds d q qn (min_le_right _ _))
  refine ⟨x,hnot,?_⟩
  rcases mul_neg_iff.mp neg with h | h
  · have hp0 : 0 < p := h.1
    have hq0 : q < 0 := h.2
    rw [abs_of_pos hp0] at hp
    rw [abs_of_neg hq0] at hq
    apply mul_neg_of_pos_of_neg <;> dsimp [p,q] at hp hq <;> linarith
  · have hp0 : p < 0 := h.1
    have hq0 : 0 < q := h.2
    rw [abs_of_neg hp0] at hp
    rw [abs_of_pos hq0] at hq
    apply mul_neg_of_neg_of_pos <;> dsimp [p,q] at hp hq <;> linarith

-- Complete a hyperplane embedding by a complementary vector. The bottom
-- coordinate is explicitly computed by the annihilating functional.
noncomputable def extendEmbedding {ι : Type*} [Fintype ι] (U : Submodule ℝ (Vec ι))
    (dim : finrank ℝ U+1=finrank ℝ (Vec ι)) (X : U →ₗ[ℝ] Vec ι) (inj : Function.Injective X)
    (r : Vec ι) (f : Vec ι →ₗ[ℝ] ℝ) (ann : ∀ x, f (X x)=0) (nz : f r≠0) : (U × ℝ) ≃ₗ[ℝ] Vec ι := by
  let S : (U × ℝ) →ₗ[ℝ] Vec ι := X.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight r)
  have ker : LinearMap.ker S=⊥ := by
    apply le_antisymm _ bot_le
    rintro ⟨x,t⟩ hx
    have he : X x+t • r=0 := LinearMap.mem_ker.mp hx
    have ht := congrArg f he
    rw [map_add,map_smul,ann,map_zero,zero_add,smul_eq_mul] at ht
    have ht0 := (mul_eq_zero.mp ht).resolve_right nz
    rw [ht0,zero_smul,add_zero] at he
    have hx0 : x=0 := inj (by simpa using he)
    rw [Submodule.mem_bot,hx0,ht0]; rfl
  have hinj := LinearMap.ker_eq_bot.mp ker
  have hsurj : Function.Surjective S := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_prod,Module.finrank_self,dim]
  exact LinearEquiv.ofBijective S ⟨hinj,hsurj⟩

theorem extendEmbedding_apply {ι : Type*} [Fintype ι] (U : Submodule ℝ (Vec ι))
    (dim : finrank ℝ U+1=finrank ℝ (Vec ι)) (X : U →ₗ[ℝ] Vec ι) (inj : Function.Injective X)
    (r : Vec ι) (f : Vec ι →ₗ[ℝ] ℝ) (ann : ∀ x, f (X x)=0) (nz : f r≠0) (x : U) (t : ℝ) :
    extendEmbedding U dim X inj r f ann nz (x,t)=X x+t • r := rfl

theorem extendEmbedding_bottom {ι : Type*} [Fintype ι] (U : Submodule ℝ (Vec ι))
    (dim : finrank ℝ U+1=finrank ℝ (Vec ι)) (X : U →ₗ[ℝ] Vec ι) (inj : Function.Injective X)
    (r : Vec ι) (f : Vec ι →ₗ[ℝ] ℝ) (ann : ∀ x, f (X x)=0) (nz : f r≠0) (y : Vec ι) :
    ((extendEmbedding U dim X inj r f ann nz).symm y).2 = f y/f r := by
  let S := extendEmbedding U dim X inj r f ann nz
  obtain ⟨⟨x,t⟩,he⟩ := S.surjective y
  rw [← he,LinearEquiv.symm_apply_apply]
  change t=f (S (x,t))/f r
  rw [show S (x,t)=X x+t • r from rfl,map_add,map_smul,ann,zero_add,smul_eq_mul,mul_div_cancel_right₀ _ nz]

-- A version of the oblique endgame that uses full diagonal resolvents.
-- Scaling is asymmetric (no matrix square roots): the dual left vector is
-- divided by the Gram scalar g, and the orthogonal comparator basis need
-- not be orthonormal inside its hyperplane.
theorem oblique_resolvent_obstruction {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i=1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (U : Submodule ℝ (Vec ι)) (dim : finrank ℝ U+1=finrank ℝ (Vec ι)) (rt : root ∈ U)
    (z : Vec ι) (zu : ip π z z=1) (mem : ∀ x : Vec ι, x ∈ U ↔ ip π z x=0)
    (A B W : U →ₗ[ℝ] Vec ι) (b d : U →ₗ[ℝ] ℝ)
    (aform : ∀ x : U, A x=(x : Vec ι)+b x • z) (bform : ∀ x : U, B x=(x : Vec ι)+d x • z)
    (winj : Function.Injective W) (art : A ⟨root,rt⟩=root) (brt : B ⟨root,rt⟩=root) (wrt : W ⟨root,rt⟩=root)
    (wmean : ∀ x : U, ip π root (W x)=ip π root x)
    (central : ∀ a (x y : U), ip π (A x) (diag (E a) (B y))=ip π (W x) (diag (E a) (W y))) : b=d := by
  classical
  have ort : ∀ x : U, ip π z x=0 := fun x => (mem x).mp x.property
  have ort' : ∀ x : U, ip π x z=0 := by intro x; rw [ip_symm]; exact ort x
  have zn : z≠0 := by intro h; rw [h,ip_zero_left] at zu; norm_num at zu
  have gram : ∀ x y : U, ip π (A x) (B y)=ip π (W x) (W y) := by
    intro x y; rw [← sum_diag E hE (B y),← sum_diag E hE (W y),ip_sum_right,ip_sum_right]
    exact Finset.sum_congr rfl (fun a _ => central a x y)
  have gram0 : ∀ x y : U, ip π (W x) (W y)=ip π x y+b x*d y := by
    intro x y; rw [← gram,aform,bform]; simp only [ip_add_left,ip_add_right,ip_smul_left,ip_smul_right,ort,ort',zu]; ring
  have bd : ∀ x y : U, b x*d y=b y*d x := by
    intro x y; have h := gram0 x y; have h' := gram0 y x; rw [ip_symm π (W y) (W x),ip_symm π (y : Vec ι) x] at h'; linarith
  apply Classical.byContradiction
  intro hn
  obtain ⟨x0,hx0⟩ : ∃ x : U, b x-d x≠0 := by
    by_contra! h; apply hn; ext x; exact sub_eq_zero.mp (h x)
  let h : U →ₗ[ℝ] ℝ := b-d
  let beta := b x0/h x0
  let delta := d x0/h x0
  have hx : h x0≠0 := hx0
  have bcoef : ∀ x, b x=beta*h x := by
    intro x; dsimp [beta]; change b x = b x0/(b x0-d x0)*(b x-d x)
    field_simp [hx0]; nlinarith [bd x x0]
  -- The coefficients are extracted from symmetry, including zero blocks.
  have dcoef : ∀ x, d x=delta*h x := by
    intro x; dsimp [delta]; change d x = d x0/(b x0-d x0)*(b x-d x)
    field_simp [hx0]; nlinarith [bd x x0]
  have nebd : beta≠delta := by
    intro he; have hh := bcoef x0; rw [he,← dcoef] at hh; exact hx0 (sub_eq_zero.mpr hh)
  let pr : Op ι := LinearMap.id - (ipLin π z).smulRight z
  have pr_eq : ∀ x, pr x=x-ip π z x • z := fun x => rfl
  have pr_mem : ∀ x, pr x∈U := by intro x; apply (mem _).mpr; rw [pr_eq,ip_sub_right,ip_smul_right,zu,mul_one,sub_self]
  let prU : Vec ι →ₗ[ℝ] U := pr.codRestrict U pr_mem
  obtain ⟨u,hu⟩ := represent_functional π pos (h.comp prU)
  have uz : ip π u z=0 := by
    rw [← hu]; change h (prU z)=0
    have he : prU z=0 := by apply Subtype.ext; change pr z=0; rw [pr_eq,zu,one_smul,sub_self]
    rw [he,map_zero]
  have uU : u∈U := (mem u).mpr (by rw [ip_symm]; exact uz)
  have urepr : ∀ x : U, h x=ip π u x := by
    intro x; rw [← hu]; change h x=h (prU x)
    have he : prU x=x := by apply Subtype.ext; change pr x=(x : Vec ι); rw [pr_eq,ort,zero_smul,sub_zero]
    rw [he]
  have un : u≠0 := by intro eq; apply hx; rw [urepr,eq,ip_zero_left]
  have urt : ip π root u=0 := by
    have h1 := congrArg (ip π z) (aform ⟨root,rt⟩)
    have h2 := congrArg (ip π z) (bform ⟨root,rt⟩)
    rw [art,ip_add_right,ip_smul_right,zu,mul_one] at h1
    rw [brt,ip_add_right,ip_smul_right,zu,mul_one] at h2
    rw [ip_symm,← urepr ⟨root,rt⟩]
    change b ⟨root,rt⟩-d ⟨root,rt⟩=0
    linarith
  let k := ip π u u
  have kp : 0<k := ip_self_pos π pos u un
  let g := 1+beta*delta*k
  have gp : 0<g := by
    have hh := gram0 ⟨u,uU⟩ ⟨u,uU⟩
    rw [bcoef,dcoef,urepr] at hh
    change ip π (W ⟨u,uU⟩) (W ⟨u,uU⟩)=k+(beta*k)*(delta*k) at hh
    have wn : W ⟨u,uU⟩≠0 := by intro eq; apply un; have he := winj (eq.trans (map_zero W).symm); exact congrArg Subtype.val he
    have hp := ip_self_pos π pos _ wn
    have hk : 0<k*g := by dsimp [g]; nlinarith
    exact pos_of_mul_pos_right hk (le_of_lt kp)
  have gn := ne_of_gt gp
  obtain ⟨e,he,ese⟩ := separating_emission E sep
  have centE : ∀ x y : U, ip π (A x) (diag e (B y))=ip π (W x) (diag e (W y)) := by
    intro x y
    apply Submodule.span_induction (p := fun e _ => ip π (A x) (diag e (B y))=ip π (W x) (diag e (W y))) _ _ _ _ he
    · rintro _ ⟨a,rfl⟩; exact central a x y
    · have hz : ∀ x : Vec ι, diag 0 x=0 := by intro x; ext i; simp
      simp [hz]
    · intro a b _ _ ha hb; have hd : ∀ x : Vec ι, diag (a+b) x=diag a x+diag b x := by intro x; ext i; simp [add_mul]
      simp only [hd,ip_add_right,ha,hb]
    · intro c a _ ha; have hd : ∀ x : Vec ι, diag (c • a) x=c • diag a x := by intro x; ext i; simp [mul_assoc]
      simp only [hd,ip_smul_right,ha]
  let v (x : U) := ip π z (diag e x)
  have mixed : ∀ x y : U, h x*v y=h y*v x := by
    intro x y
    have hh := centE x y; have hh' := centE y x
    have hw := ip_diag π e (W y) (W x)
    rw [ip_symm π (diag e (W y)) (W x)] at hw
    rw [hw] at hh'
    rw [aform,bform,map_add,map_smul] at hh hh'
    simp only [ip_add_left,ip_add_right,ip_smul_left,ip_smul_right] at hh hh'
    -- Expand each pairing and cancel the symmetric diagonal term and b*d.
    have base := ip_diag π e (x : Vec ι) y
    rw [ip_symm π (diag e x) y] at base
    have vx := ip_diag π e (x : Vec ι) z; rw [ip_symm π (diag e x) z] at vx
    have vy := ip_diag π e (y : Vec ι) z; rw [ip_symm π (diag e y) z] at vy
    dsimp [v]
    rw [vx] at hh; rw [vy] at hh'
    have hp := congrArg (fun c => c*ip π z (diag e z)) (bd x y)
    change (b x-d x)*v y=(b y-d y)*v x
    dsimp [v] at *
    nlinarith only [hh,hh',base,hp]
  let c := v x0/h x0
  have vcoef : ∀ x : U, v x=c*h x := by intro x; dsimp [c]; field_simp [hx]; nlinarith [mixed x x0]
  obtain ⟨t,ht⟩ := orthogonal_line π pos z (by rw [zu]; norm_num) (diag e z-c • u) (by
    intro x hxz
    have hh := vcoef ⟨x,(mem x).mpr hxz⟩
    rw [urepr] at hh
    rw [ip_sub_right,ip_smul_right,ip_diag,ip_symm π (diag e x) z,ip_symm π x u]
    exact sub_eq_zero.mpr hh)
  have Dz : diag e z=c • u+t • z := by rw [← ht,add_comm,sub_add_cancel]
  have cn : c≠0 := by
    intro hc
    have hez : diag e z∈Submodule.span ℝ {z} := by rw [Dz,hc,zero_smul,zero_add]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    exact zn (centered_line_zero π pos (fun _ : Unit => e) (fun i j h => ⟨(),fun eq => h (ese eq)⟩) (Submodule.span ℝ {z}) (by rw [finrank_span_singleton zn]) z (Submodule.subset_span (by simp)) (fun _ => hez) (ort' ⟨root,rt⟩))
  let r := z-beta • u
  let l := g⁻¹ • (z-delta • u)
  have lr : ip π l r=1 := by
    dsimp [l,r]; rw [ip_smul_left,ip_sub_left,ip_sub_right,ip_smul_right,ip_smul_left,ip_sub_right,ip_smul_right,zu,uz,ip_symm π z u,uz]; change g⁻¹*(1-beta*0-delta*(0-beta*k))=1
    have he : 1-beta*0-delta*(0-beta*k)=g := by dsimp [g]; ring
    rw [he,inv_mul_cancel₀ gn]
  have Ar : ∀ x : U, ip π (A x) r=0 := by
    intro x; rw [aform,ip_add_left]; dsimp [r]; rw [ip_sub_right,ip_smul_right,ort',ip_smul_left,ip_sub_right,ip_smul_right,zu,ip_symm π z u,uz,bcoef,urepr,ip_symm π x u]; ring
  have lB : ∀ x : U, ip π l (B x)=0 := by
    intro x; rw [bform]; dsimp [l]; rw [ip_smul_left,ip_sub_left,ip_add_right,ip_smul_right,ort,zu,ip_smul_left,ip_add_right,ip_smul_right,uz,dcoef,urepr]; ring
  have binj : Function.Injective B := by
    intro x y he
    have hB : B (x-y)=0 := by rw [map_sub,he,sub_self]
    have hh : ip π (W (x-y)) (W (x-y))=0 := by rw [← gram,hB,ip_zero_right]
    have hw := ip_self_eq_zero π pos _ hh
    exact sub_eq_zero.mp (winj (hw.trans (map_zero W).symm))
  obtain ⟨w,wn,hW⟩ := hyperplane_normal π pos (LinearMap.range W) (by rw [LinearMap.finrank_range_of_inj winj,dim])
  have wW : ∀ x : U, ip π w (W x)=0 := by intro x; have hh : W x∈LinearMap.range W := ⟨x,rfl⟩; rw [hW,LinearMap.mem_ker] at hh; exact hh
  have wp := ip_self_pos π pos w wn
  let S := extendEmbedding U dim B binj r (ipLin π l) lB (by change ip π l r≠0; rw [lr]; norm_num)
  let T := extendEmbedding U dim W winj w (ipLin π w) wW (ne_of_gt wp)
  have sapply : ∀ x t, S (x,t)=B x+t • r := fun x t => rfl
  have tapply : ∀ x t, T (x,t)=W x+t • w := fun x t => rfl
  have sbot : ∀ x, (S.symm x).2=ip π l x := by intro x; rw [extendEmbedding_bottom]; change ip π l x/ip π l r=ip π l x; rw [lr,div_one]
  have tbot : ∀ x, (T.symm x).2=ip π w x/ip π w w := fun x => extendEmbedding_bottom U dim W winj w (ipLin π w) wW (ne_of_gt wp) x
  have top : ∀ y : U, (S.symm (diag e (S (y,0)))).1=(T.symm (diag e (T (y,0)))).1 := by
    intro y
    let x1 := S.symm (diag e (S (y,0)))
    let x2 := T.symm (diag e (T (y,0)))
    have h1 : B x1.1+x1.2 • r=diag e (B y) := by rw [← sapply]; change S x1=diag e (B y); dsimp [x1]; rw [LinearEquiv.apply_symm_apply,sapply,zero_smul,add_zero]
    have h2 : W x2.1+x2.2 • w=diag e (W y) := by rw [← tapply]; change T x2=diag e (W y); dsimp [x2]; rw [LinearEquiv.apply_symm_apply,tapply,zero_smul,add_zero]
    have eq : ∀ x : U, ip π (W x) (W x1.1)=ip π (W x) (W x2.1) := by
      intro x; rw [← gram]; have hh := centE x y; rw [← h1,← h2,ip_add_right,ip_add_right,ip_smul_right,ip_smul_right,Ar,ip_symm π (W x) w,wW,mul_zero,mul_zero,add_zero,add_zero] at hh; exact hh
    have hh := eq (x1.1-x2.1)
    have hz : ip π (W (x1.1-x2.1)) (W (x1.1-x2.1))=0 := by rw [map_sub W,ip_sub_right]; rw [map_sub W] at hh; exact sub_eq_zero.mpr hh
    exact sub_eq_zero.mp (winj ((ip_self_eq_zero π pos _ hz).trans (map_zero W).symm))
  have sr : S (⟨root,rt⟩,0)=root := by rw [sapply,brt,zero_smul,add_zero]
  have tr : T (⟨root,rt⟩,0)=root := by rw [tapply,wrt,zero_smul,add_zero]
  have smean : ∀ x : U, ip π root (S (x,0))=ip π root (T (x,0)) := by
    intro x; rw [sapply,tapply,zero_smul,zero_smul,add_zero,add_zero,wmean,bform,ip_add_right,ip_smul_right,ort' ⟨root,rt⟩,mul_zero,add_zero]
  obtain ⟨bad,hbad⟩ := resolvent_generic π pos e z w ese zn wn
  let bad' := bad.image (fun s => (s-t)/c)
  obtain ⟨s,hs,hneg⟩ := affine_negative_avoid beta delta nebd bad'
  let lam := t+c*s
  have hlam : lam∉bad := by
    intro hh; apply hs; apply Finset.mem_image.mpr; refine ⟨lam,hh,?_⟩; dsimp [lam]; field_simp
  obtain ⟨hn,fn,qn⟩ := hbad lam hlam
  let D := diagonalShift e lam hn
  have topD : ∀ y : U, (S.symm (D (S (y,0)))).1=(T.symm (D (T (y,0)))).1 := by
    intro y; rw [diagonalShift_apply,diagonalShift_apply,map_sub,map_sub,map_smul,map_smul,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,Prod.fst_sub,Prod.fst_sub,Prod.smul_fst]
    rw [top]
  have tnon : (T.symm (D.symm (T (0,1)))).2≠0 := by rw [tapply,map_zero,one_smul,zero_add,tbot]; exact div_ne_zero qn (ne_of_gt wp)
  have prod := root_inverse_product S T D topD ⟨root,rt⟩ (sr.trans tr.symm) (ipLin π root) smean tnon
  rw [sr,tr,sbot,tbot,sapply,tapply,map_zero,map_zero,one_smul,one_smul,zero_add,zero_add] at prod
  change ip π l (D.symm root)*ip π root (D.symm r) = ip π w (D.symm root)/ip π w w*ip π root (D.symm w) at prod
  have fr : ip π root (D.symm u)=s*ip π root (D.symm z) := by
    have hh := D.symm_apply_apply z
    rw [diagonalShift_apply,Dz,map_sub,map_add,map_smul,map_smul,map_smul] at hh
    have he := congrArg (ip π root) hh
    rw [ip_sub_right,ip_add_right,ip_smul_right,ip_smul_right,ip_smul_right,ort' ⟨root,rt⟩] at he
    change lam*ip π root (D.symm z)-(c*ip π root (D.symm u)+t*ip π root (D.symm z))=0 at he
    dsimp [lam] at he
    apply mul_left_cancel₀ cn; nlinarith
  have prodL : ip π l (D.symm root)*ip π root (D.symm r) = g⁻¹*((1-delta*s)*(1-beta*s))*(ip π root (D.symm z))^2 := by
    rw [diagonalShift_selfadj π e lam hn l root,ip_symm π (D.symm l) root]
    dsimp [l,r]; rw [map_smul,map_sub,map_smul,map_sub,map_smul,ip_smul_right,ip_sub_right,ip_smul_right,ip_sub_right,ip_smul_right,fr]; ring
  have prodR : ip π w (D.symm root)/ip π w w*ip π root (D.symm w)≥0 := by
    rw [diagonalShift_selfadj π e lam hn w root,ip_symm π (D.symm w) root]
    rw [div_mul_eq_mul_div,← sq]; exact div_nonneg (sq_nonneg _) (le_of_lt wp)
  rw [prodL] at prod
  have negL : g⁻¹*((1-delta*s)*(1-beta*s))*(ip π root (D.symm z))^2<0 := by
    apply mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (inv_pos.mpr gp) (by rw [mul_comm]; exact hneg))
    exact sq_pos_of_ne_zero fn
  linarith

-- I.4: pull the common transport back to a common hyperplane.
theorem singular_endgame {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L Q F : Op ι) (adj : IsAdj π P L) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hP : P root = root) (hL : L root = root)
    (ker1 : finrank ℝ (LinearMap.ker Q) = 1) (kerF : LinearMap.ker F = LinearMap.ker Q)
    (frt : F root = root) (fmean : ∀ x, ip π root (F x) = ip π root x)
    (compress : ∀ x y, ip π (F x) (P (F y)) = ip π x (Q y))
    (central : ∀ a x y, ip π (L (F x)) (diag (E a) (P (F y))) = ip π (Q x) (diag (E a) (Q y))) : P=L := by
  classical
  let U := LinearMap.range F
  have dim : finrank ℝ U + 1 = finrank ℝ (Vec ι) := by
    have hh := F.finrank_range_add_finrank_ker
    rwa [kerF,ker1] at hh
  have rt : root ∈ U := ⟨root,frt⟩
  obtain ⟨z0,nz0,hU⟩ := hyperplane_normal π pos U dim
  let k := Real.sqrt (ip π z0 z0)
  have kp : 0 < k := Real.sqrt_pos.2 (ip_self_pos π pos z0 nz0)
  have kn := ne_of_gt kp
  let z := k⁻¹ • z0
  have zu : ip π z z = 1 := by
    dsimp [z]; rw [ip_smul_left,ip_smul_right]
    have hh : k^2 = ip π z0 z0 := Real.sq_sqrt (le_of_lt (ip_self_pos π pos z0 nz0))
    rw [← hh]; field_simp; ring
  have zn : ip π z z ≠ 0 := by rw [zu]; norm_num
  have mem : ∀ x : Vec ι, x ∈ U ↔ ip π z x = 0 := by
    intro x; rw [hU,LinearMap.mem_ker]; change ip π z0 x=0 ↔ ip π z x=0
    dsimp [z]; rw [ip_smul_left,mul_eq_zero]; simp [kn]
  have ort : ∀ x : U, ip π z x = 0 := fun x => (mem x).mp x.property
  have ort' : ∀ x : U, ip π x z = 0 := by intro x; rw [ip_symm]; exact ort x
  let pr : Op ι := LinearMap.id - (ipLin π z).smulRight z
  have pr_eq : ∀ x, pr x=x-ip π z x • z := fun x => rfl
  have pr_mem : ∀ x, pr x ∈ U := by intro x; apply (mem _).mpr; rw [pr_eq,ip_sub_right,ip_smul_right,zu,mul_one,sub_self]
  let prU : Vec ι →ₗ[ℝ] U := pr.codRestrict U pr_mem
  have pr_pair : ∀ (u : U) x, ip π u (pr x)=ip π u x := by intro u x; rw [pr_eq,ip_sub_right,ip_smul_right,ort',mul_zero,sub_zero]
  let C : U →ₗ[ℝ] U := prU.comp (P.domRestrict U)
  have Cval : ∀ u : U, (C u : Vec ι)=pr (P u) := fun u => rfl
  have Cpair : ∀ u v : U, ip π u (C v)=ip π u (P v) := by intro u v; rw [Cval,pr_pair]
  have plpair : ∀ u v : U, ip π u (L v)=ip π u (P v) := by
    rintro ⟨u,⟨x,rfl⟩⟩ ⟨v,⟨y,rfl⟩⟩
    change ip π (F x) (L (F y)) = ip π (F x) (P (F y))
    rw [adj_swap adj,ip_symm π (P (F x)) (F y),compress,compress,sym,ip_symm π (Q y) x]
  have CLval : ∀ u : U, (C u : Vec ι)=pr (L u) := by
    intro u
    have hh : pr (L u)-pr (P u)∈U := U.sub_mem (pr_mem _) (pr_mem _)
    have he : ∀ v : U, ip π v (pr (L u)-pr (P u))=0 := by intro v; rw [ip_sub_right,pr_pair,pr_pair,plpair,sub_self]
    have hz := ip_self_eq_zero π pos _ (he ⟨_,hh⟩)
    exact (sub_eq_zero.mp hz).symm
  have Cpos : ∀ u : U, u ≠ 0 → 0 < ip π u (C u) := by
    rintro ⟨u,⟨x,rfl⟩⟩ ne
    rw [Cpair]; change 0 < ip π (F x) (P (F x)); rw [compress]
    apply lt_of_le_of_ne (psd x)
    intro he
    have hq := (psd_null π pos Q sym psd x).mp he.symm
    have hf : F x=0 := by apply LinearMap.mem_ker.mp; rw [kerF]; exact LinearMap.mem_ker.mpr hq
    exact ne (Subtype.ext hf)
  have Cker : LinearMap.ker C=⊥ := by
    apply le_antisymm _ bot_le; intro u hu; rw [Submodule.mem_bot]
    apply Classical.byContradiction
    intro h
    have hp := Cpos u h
    rw [LinearMap.mem_ker.mp hu] at hp
    change 0 < ip π (u : Vec ι) 0 at hp
    rw [ip_zero_right] at hp; exact lt_irrefl 0 hp
  have Cinj := LinearMap.ker_eq_bot.mp Cker
  have Csurj : Function.Surjective C := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (LinearMap.finrank_range_of_inj Cinj))
  let Ce := LinearEquiv.ofBijective C ⟨Cinj,Csurj⟩
  let Ci := Ce.symm
  have invC : ∀ u : U, C (Ci u)=u := Ce.apply_symm_apply
  have Crt : C ⟨root,rt⟩=⟨root,rt⟩ := by
    apply Subtype.ext; rw [Cval,hP,pr_eq,ort ⟨root,rt⟩,zero_smul,sub_zero]
  have Cirt : Ci ⟨root,rt⟩=⟨root,rt⟩ := Cinj (by rw [invC,Crt])
  let A : U →ₗ[ℝ] Vec ι := (L.domRestrict U).comp Ci.toLinearMap
  let B : U →ₗ[ℝ] Vec ι := (P.domRestrict U).comp Ci.toLinearMap
  let b : U →ₗ[ℝ] ℝ := (ipLin π z).comp A
  let d : U →ₗ[ℝ] ℝ := (ipLin π z).comp B
  have Aval : ∀ u : U, A u=L (Ci u) := fun u => rfl
  have Bval : ∀ u : U, B u=P (Ci u) := fun u => rfl
  have aform : ∀ u : U, A u=(u : Vec ι)+b u • z := by
    intro u
    have hh := CLval (Ci u); rw [invC] at hh
    change (u : Vec ι)=pr (A u) at hh
    rw [pr_eq] at hh
    change (u : Vec ι)=A u-b u • z at hh
    rw [hh,sub_add_cancel]
  have bform : ∀ u : U, B u=(u : Vec ι)+d u • z := by
    intro u
    have hh := Cval (Ci u); rw [invC] at hh
    change (u : Vec ι)=pr (B u) at hh
    rw [pr_eq] at hh
    change (u : Vec ι)=B u-d u • z at hh
    rw [hh,sub_add_cancel]
  have art : A ⟨root,rt⟩=root := by rw [Aval,Cirt,hL]
  have brt : B ⟨root,rt⟩=root := by rw [Bval,Cirt,hP]
  let Fa := weightedAdj π F
  have fadj : IsAdj π F Fa := weightedAdj_spec π pos F
  let W : U →ₗ[ℝ] Vec ι := Fa.domRestrict U
  have Wval : ∀ u : U, W u=Fa u := fun u => rfl
  have winj : Function.Injective W := by
    have hk : LinearMap.ker W=⊥ := by
      apply le_antisymm _ bot_le; rintro ⟨u,⟨x,rfl⟩⟩ hu
      rw [Submodule.mem_bot]
      have hz : Fa (F x)=0 := LinearMap.mem_ker.mp hu
      have h := fadj (F x) x
      rw [hz,ip_zero_left] at h
      exact Subtype.ext (ip_self_eq_zero π pos _ h)
    exact LinearMap.ker_eq_bot.mp hk
  have wrt : W ⟨root,rt⟩=root := adj_root π pos F Fa fadj fmean
  have wmean : ∀ u : U, ip π root (W u)=ip π root u := by
    intro u; rw [Wval,adj_swap fadj,frt]
  have qform : ∀ x : Vec ι, Q x = W (C ⟨F x,⟨x,rfl⟩⟩) := by
    intro x
    have he : ∀ y, ip π y (Q x-W (C ⟨F x,⟨x,rfl⟩⟩))=0 := by
      intro y; rw [ip_sub_right,Wval,adj_swap fadj,← compress]
      have hh := Cpair ⟨F y,⟨y,rfl⟩⟩ ⟨F x,⟨x,rfl⟩⟩
      change ip π (F y) (C ⟨F x,⟨x,rfl⟩⟩) = ip π (F y) (P (F x)) at hh
      rw [hh,sub_self]
    exact sub_eq_zero.mp (ip_self_eq_zero π pos _ (he _))
  have centU : ∀ a (x y : U), ip π (A x) (diag (E a) (B y)) = ip π (W x) (diag (E a) (W y)) := by
    intro a x y
    obtain ⟨v,hv⟩ := (Ci x).property
    obtain ⟨w,hw⟩ := (Ci y).property
    have hvs : (⟨F v,⟨v,rfl⟩⟩ : U)=Ci x := Subtype.ext hv
    have hws : (⟨F w,⟨w,rfl⟩⟩ : U)=Ci y := Subtype.ext hw
    have hh := central a v w
    rw [qform v,qform w,hvs,hws,invC,invC,hv,hw] at hh
    exact hh
  have bde := oblique_resolvent_obstruction π pos E hE sep U dim rt z zu mem A B W b d aform bform winj art brt wrt wmean centU
  have eqU : ∀ u : U, P u=L u := by
    intro u
    obtain ⟨v,hv⟩ := Ci.surjective u
    have hh : A v=B v := by rw [aform,bform,bde]
    rw [Aval,Bval,hv] at hh
    exact hh.symm
  have eqZ : P z = L z := by
    have ho : ∀ u, ip π z u=0 → ip π u (P z-L z)=0 := by
      intro u hu; have eu := eqU ⟨u,(mem u).mpr hu⟩
      rw [ip_sub_right,adj,adj_swap adj,eu,sub_self]
    obtain ⟨t,ht⟩ := orthogonal_line π pos z zn _ ho
    have hz : ip π z (P z-L z)=0 := by rw [ip_sub_right,adj,ip_symm π (L z) z,sub_self]
    rw [ht,ip_smul_right,zu,mul_one] at hz
    exact sub_eq_zero.mp (by rw [ht,hz,zero_smul])
  apply LinearMap.ext; intro x
  obtain ⟨u,t,hu,he⟩ := decompose π z zn x
  rw [he,map_add P,map_add L,map_smul P t z,map_smul L t z,eqZ,eqU ⟨u,(mem u).mpr hu⟩]

-- Full general PSD comparison horizon, no injectivity assumption on Q.
theorem general_psd_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P L : Vec ι ≃ₗ[ℝ] Vec ι) (Q : Op ι)
    (adj : IsAdj π P.toLinearMap L.toLinearMap) (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (hP : P root = root) (hL : L root = root) (hQ : Q root = root)
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (nonDB : P.toLinearMap ≠ L.toLinearMap) :
    ∃ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 ∧ prob π E P.toLinearMap w ≠ prob π E Q w := by
  classical
  apply Classical.byContradiction; intro hn
  have eqword : ∀ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 → prob π E P.toLinearMap w = prob π E Q w := by
    intro w hw; by_contra h; exact hn ⟨w,hw,h⟩
  obtain ⟨ker1,_,_,_⟩ := singular_reduction π pos E hE sep P L Q adj sym psd hP hL hQ r rankE hr nonDB eqword
  obtain ⟨F,_,kerF,frt,fmean,compress,central⟩ := singular_common_transport π pos E hE sep P L Q adj sym psd hP hL hQ r rankE hr nonDB eqword
  exact nonDB (singular_endgame π pos E hE sep P.toLinearMap L.toLinearMap Q F adj sym psd hP hL ker1 kerF frt fmean compress central)

-- Final scientific statement: weighted non-selfadjointness is detailed-balance failure.
theorem calibrated_psd_upper {ι α : Type*} [Fintype ι] [Fintype α]
    (π : Vec ι) (pos : ∀ i, 0 < π i) (E : α → Vec ι)
    (hE : ∀ i, ∑ a, E a i = 1) (sep : ∀ i j : ι, i ≠ j → ∃ a, E a i ≠ E a j)
    (P Q : Op ι) (nonSing : Function.Injective P)
    (statP : ∀ x, ip π root (P x) = ip π root x) (hP : P root = root) (hQ : Q root = root)
    (sym : IsAdj π Q Q) (psd : ∀ x, 0 ≤ ip π x (Q x))
    (r : ℕ) (rankE : finrank ℝ (Submodule.span ℝ (Set.range E)) = r) (hr : r < Fintype.card ι)
    (nonDB : ¬ IsAdj π P P) :
    ∃ w : List α, w.length ≤ 2*(Fintype.card ι-r)+1 ∧ prob π E P w ≠ prob π E Q w := by
  let Pe := LinearEquiv.ofBijective P ⟨nonSing,end_inj_surj P nonSing⟩
  let L := weightedAdj π P
  have adj := weightedAdj_spec π pos P
  have hL := adj_root π pos P L adj statP
  have injL := adj_injective π pos P L adj (end_inj_surj P nonSing)
  let Le := LinearEquiv.ofBijective L ⟨injL,end_inj_surj L injL⟩
  have hne : Pe.toLinearMap ≠ Le.toLinearMap := by
    intro he; apply nonDB
    change P=L at he; change IsAdj π P L at adj; rwa [← he] at adj
  exact general_psd_upper π pos E hE sep Pe Le Q adj sym psd hP hL hQ r rankE hr hne

end LF01
#print axioms LF01.invariant_full
#print axioms LF01.plateau_full
#print axioms LF01.obs_growth
#print axioms LF01.full_horizon

#print axioms LF01.obs_one_eq
#print axioms LF01.split_word
#print axioms LF01.central_word
#print axioms LF01.reverse_word
#print axioms LF01.psd_null

#print axioms LF01.pair_eval
#print axioms LF01.relations_iff
#print axioms LF01.relation_rank

#print axioms LF01.transport_exists
#print axioms LF01.transfer_step
#print axioms LF01.transfer_K
#print axioms LF01.transfer_obs
#print axioms LF01.transfer_mean
#print axioms LF01.centered_line_zero
#print axioms LF01.fix_next

#print axioms LF01.hyperplane_normal
#print axioms LF01.scalar_endgame
#print axioms LF01.hyperplane_endgame

#print axioms LF01.central_pair_eval
#print axioms LF01.full_obs_identification
#print axioms LF01.rank_curve
#print axioms LF01.fix_curve

#print axioms LF01.no_kernel_upper
#print axioms LF01.spd_upper

#print axioms LF01.weightedAdj_spec
#print axioms LF01.calibrated_spd_upper
#print axioms LF01.nonsingular_psd_is_spd
#print axioms LF01.general_rank_lower

#print axioms LF01.calibrated_nonsingular_psd_upper
#print axioms LF01.singular_reduction

#print axioms LF01.two_plane
#print axioms LF01.diagonal_span
#print axioms LF01.image_kernel_exact
#print axioms LF01.diagonal_orbit_rank
#print axioms LF01.orbit_agreement

#print axioms LF01.encounter_agreement

#print axioms LF01.agree_next
#print axioms LF01.map_rank_kernel_line
#print axioms LF01.singular_common_transport

#print axioms LF01.bottom_inverse_eq

#print axioms LF01.root_inverse_product
#print axioms LF01.rational_numerator_eval
#print axioms LF01.rational_numerator_nonzero
#print axioms LF01.exists_interval_avoid

#print axioms LF01.separating_emission
#print axioms LF01.diagonalShift_selfadj
#print axioms LF01.resolvent_generic
#print axioms LF01.affine_negative_avoid

#print axioms LF01.extendEmbedding_bottom
#print axioms LF01.oblique_resolvent_obstruction

#print axioms LF01.singular_endgame
#print axioms LF01.general_psd_upper
#print axioms LF01.calibrated_psd_upper
#check LF01.calibrated_psd_upper
#check LF01.calibrated_nonsingular_psd_upper
#check LF01.no_kernel_upper
#check LF01.singular_reduction
#check LF01.singular_common_transport
#check LF01.oblique_resolvent_obstruction
#check LF01.singular_endgame
