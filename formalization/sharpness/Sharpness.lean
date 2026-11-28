import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix BigOperators
noncomputable section
namespace LF02

abbrev Mode (j : ℕ) := Fin (j+2)
abbrev Vec (j : ℕ) := Mode j → ℝ
abbrev Mat (j : ℕ) := Matrix (Mode j) (Mode j) ℝ

def low (j : ℕ) : Mode j := ⟨j, by omega⟩
def high (j : ℕ) : Mode j := ⟨j+1, by omega⟩
def e (j : ℕ) : Vec j := Pi.single 0 1

def diagWeight {j : ℕ} (δ : ℝ) (i : Mode j) : ℝ := if i = 0 then 1 else δ

def jump {j : ℕ} (δ b : ℝ) (v : Vec j) : Vec j :=
  (fun i => diagWeight δ i * v i) +
    Pi.single (low j) (δ*b*v (high j)) +
    Pi.single (high j) (-δ*b*v (low j))

def Supported {j : ℕ} (k : ℕ) (v : Vec j) : Prop := ∀ i, k < i.val → v i = 0

def Band {j : ℕ} (A : Mat j) : Prop := ∀ i l, i.val > l.val+1 ∨ l.val > i.val+1 → A i l = 0

def Symm {j : ℕ} (A : Mat j) : Prop := ∀ i l, A i l = A l i

lemma low_ne_high (j : ℕ) : low j ≠ high j := by
  intro h; have := congrArg Fin.val h; simp [low, high] at this
lemma low_ne_zero {j : ℕ} (hj : 0 < j) : low j ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [low] at this; omega
lemma high_ne_zero (j : ℕ) : high j ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [high] at this

lemma e_support (j : ℕ) : Supported 0 (e j) := by
  intro i hi
  have hn : i ≠ 0 := by intro h; subst i; simp at hi
  simp [e, Pi.single_eq_of_ne hn]

lemma jump_e {j : ℕ} (hj : 0 < j) (δ b : ℝ) : jump δ b (e j) = e j := by
  funext i
  have hl := low_ne_zero hj
  have hh := high_ne_zero j
  by_cases h : i = 0
  · subst i; simp [jump, diagWeight, e, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hh]
  · simp [jump, diagWeight, e, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hh, Pi.single_eq_of_ne h]

lemma jump_eq_diag_of_support {j k : ℕ} {v : Vec j} (h : Supported k v) (hk : k < j) (δ b : ℝ) :
    jump δ b v = fun i => diagWeight δ i * v i := by
  have hl : v (low j) = 0 := h _ hk
  have hh : v (high j) = 0 := h _ (by simp [high]; omega)
  simp [jump, hl, hh]

lemma jump_support {j k : ℕ} {v : Vec j} (h : Supported k v) (hk : k < j) (δ b : ℝ) : Supported k (jump δ b v) := by
  rw [jump_eq_diag_of_support h hk]
  intro i hi; simp [h i hi]

lemma band_support {j k : ℕ} {A : Mat j} {v : Vec j} (hA : Band A) (hv : Supported k v) :
    Supported (k+1) (A *ᵥ v) := by
  intro i hi
  simp only [mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : k < l.val
  · simp [hv l h]
  · rw [hA i l (Or.inl (by omega)), zero_mul]

lemma band_frontier {j k : ℕ} {A : Mat j} {v : Vec j} (hA : Band A) (hv : Supported k v)
    (hk : k+1 < j+2) :
    (A *ᵥ v) ⟨k+1,hk⟩ = A ⟨k+1,hk⟩ ⟨k,by omega⟩ * v ⟨k,by omega⟩ := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (⟨k,by omega⟩ : Mode j)]
  · intro l _ hl
    have hn : l.val ≠ k := by intro he; apply hl; apply Fin.ext; exact he
    by_cases h : k < l.val
    · simp [hv l h]
    · rw [hA ⟨k+1,hk⟩ l (Or.inl (by change k+1 > l.val+1; omega)), zero_mul]
  · simp

lemma jump_adjoint {j : ℕ} (δ b : ℝ) (u v : Vec j) :
    u ⬝ᵥ jump δ b v = jump δ (-b) u ⬝ᵥ v := by
  simp only [jump, dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct]
  have h : u ⬝ᵥ (fun i => diagWeight δ i * v i) = (fun i => diagWeight δ i * u i) ⬝ᵥ v := by
    unfold dotProduct; apply Finset.sum_congr rfl; intro i _; ring
  rw [h]; ring

lemma band_symm_adjoint {j : ℕ} {A : Mat j} (hA : Symm A) (u v : Vec j) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
  have h : Aᵀ = A := Matrix.ext (fun i l => hA l i)
  rw [h]

-- Ordered emission list. The trailing transition acts on the stationary constant mode.
def run {j : ℕ} (δ b : ℝ) : List (Mat j) → Vec j → Vec j
  | [], v => v
  | A::w, v => A *ᵥ jump δ b (run δ b w v)

def obs {j : ℕ} (δ b : ℝ) (w : List (Mat j)) : ℝ := e j ⬝ᵥ run δ b w (e j)

lemma run_append {j : ℕ} (δ b : ℝ) (u w : List (Mat j)) (v : Vec j) :
    run δ b (u ++ w) v = run δ b u (run δ b w v) := by
  induction u with
  | nil => rfl
  | cons A u ih => simp [run, ih]

lemma run_local {j : ℕ} (δ b : ℝ) (w : List (Mat j)) (hw : ∀ A ∈ w, Band A)
    (hlen : w.length ≤ j) :
    Supported w.length (run δ b w (e j)) ∧ run δ b w (e j) = run δ 0 w (e j) := by
  induction w with
  | nil => exact ⟨e_support j, rfl⟩
  | cons A w ih =>
    have hk : w.length < j := by simp at hlen; omega
    have h := ih (fun B hB => hw B (by simp [hB])) (by omega)
    constructor
    · exact band_support (hw A (by simp)) (jump_support h.1 hk δ b)
    · simp only [run]; rw [jump_eq_diag_of_support h.1 hk, ← h.2, jump_eq_diag_of_support h.1 hk]

-- Transpose of the emission/transition product, with the outside K removed on e.
lemma transfer {j : ℕ} (hj : 0 < j) (δ b : ℝ) (w : List (Mat j))
    (hw : ∀ A ∈ w, Symm A) (v : Vec j) :
    e j ⬝ᵥ run δ b w v = jump δ (-b) (run δ (-b) w.reverse (e j)) ⬝ᵥ v := by
  induction w using List.reverseRecOn generalizing v with
  | nil => simp [run, jump_e hj]
  | append_singleton w A ih =>
    have hW : ∀ B ∈ w, Symm B := fun B hB => hw B (by simp [hB])
    have hA : Symm A := hw A (by simp)
    rw [run_append, ih hW]
    simp only [run, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [band_symm_adjoint hA, jump_adjoint]

lemma split_obs {j : ℕ} (hj : 0 < j) (δ b : ℝ) (u w : List (Mat j))
    (hu : ∀ A ∈ u, Symm A) :
    obs δ b (u ++ w) = run δ (-b) u.reverse (e j) ⬝ᵥ jump δ b (run δ b w (e j)) := by
  rw [obs, run_append, transfer hj δ b u hu, jump_adjoint]

lemma center_one {j : ℕ} (δ b : ℝ) {u v : Vec j} (hu : Supported j u) (hv : Supported j v) :
    u ⬝ᵥ jump δ b v = u ⬝ᵥ jump δ 0 v := by
  have huH := hu (high j) (by simp [high])
  have hvH := hv (high j) (by simp [high])
  simp [jump, dotProduct_add, dotProduct_single, huH, hvH]

lemma supported_mono {j k l : ℕ} {v : Vec j} (h : Supported k v) (hkl : k ≤ l) : Supported l v := by
  intro i hi; exact h i (by omega)

-- General all-word equality for two lists of length at most j, not just all-D moments.
theorem short_split {j : ℕ} (hj : 0 < j) (δ b : ℝ) (u w : List (Mat j))
    (hu : ∀ A ∈ u, Band A ∧ Symm A) (hw : ∀ A ∈ w, Band A ∧ Symm A)
    (hul : u.length ≤ j) (hwl : w.length ≤ j) :
    obs δ b (u ++ w) = obs δ 0 (u ++ w) := by
  have hru : ∀ A ∈ u.reverse, Band A := fun A hA => (hu A (by simpa using hA)).1
  have hU := run_local δ (-b) u.reverse hru (by simpa using hul)
  have hW := run_local δ b w (fun A hA => (hw A hA).1) hwl
  rw [split_obs hj δ b u w (fun A hA => (hu A hA).2), split_obs hj δ 0 u w (fun A hA => (hu A hA).2)]
  rw [center_one δ b (supported_mono hU.1 (by simpa using hul)) (supported_mono hW.1 hwl), hU.2, hW.2, neg_zero]

-- Uniform quantification over every short list (including empty lists and arbitrary symmetric banded letters).
theorem short_words {j : ℕ} (hj : 0 < j) (δ b : ℝ) (w : List (Mat j))
    (hw : ∀ A ∈ w, Band A ∧ Symm A) (hlen : w.length ≤ 2*j) :
    obs δ b w = obs δ 0 w := by
  have ht : (w.take j).length ≤ j := by simp
  have hd : (w.drop j).length ≤ j := by simp; omega
  have ht' : ∀ A ∈ w.take j, Band A ∧ Symm A := fun A h => hw A (List.mem_of_mem_take h)
  have hd' : ∀ A ∈ w.drop j, Band A ∧ Symm A := fun A h => hw A (List.mem_of_mem_drop h)
  simpa only [List.take_append_drop] using short_split hj δ b (w.take j) (w.drop j) ht' hd' ht hd


lemma jump_terminal {j : ℕ} (δ b : ℝ) {v : Vec j} (hv : Supported j v) :
    jump δ b v = jump δ 0 v + Pi.single (high j) (-δ*b*v (low j)) := by
  have h := hv (high j) (by simp [high])
  simp [jump, h]

lemma jump_zero_apply {j : ℕ} (δ : ℝ) (v : Vec j) (i : Mode j) :
    jump δ 0 v i = diagWeight δ i * v i := by simp [jump]

lemma center_two {j : ℕ} (δ b : ℝ) {u v : Vec j} (hu : Supported j u) (hv : Supported j v) :
    u ⬝ᵥ jump δ b (jump δ b v) = u ⬝ᵥ jump δ 0 (jump δ 0 v) -
      (δ*b)^2 * u (low j) * v (low j) := by
  have h1 : jump δ 0 u (high j) = 0 := by rw [jump_zero_apply, hu _ (by simp [high]), mul_zero]
  have h2 : jump δ 0 v (high j) = 0 := by rw [jump_zero_apply, hv _ (by simp [high]), mul_zero]
  rw [jump_adjoint δ b, jump_adjoint δ 0, neg_zero, jump_terminal δ (-b) hu, jump_terminal δ b hv]
  simp only [dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct, Pi.single_eq_same, h1, h2, Pi.add_apply]
  simp [h1]
  ring

lemma replicate_frontier {j : ℕ} (hj : 0 < j) (δ : ℝ) (A : Mat j) (hA : Band A)
    (c : ℕ → ℝ) (hc : ∀ k (hk : k+1 < j+2), A ⟨k+1,hk⟩ ⟨k,by omega⟩ = c k)
    (k : ℕ) (hk : k ≤ j) :
    run δ 0 (List.replicate k A) (e j) ⟨k,by omega⟩ = δ^(k-1) * ∏ t ∈ Finset.range k, c t := by
  induction k with
  | zero => simp [run, e, show (⟨0,by omega⟩ : Mode j) = 0 from rfl]
  | succ k ih =>
    have hk' : k ≤ j := by omega
    have hs : Supported k (run δ 0 (List.replicate k A) (e j)) := by
      have h := run_local δ 0 (List.replicate k A) (by intro B hB; simp at hB; rcases hB with ⟨_,rfl⟩; exact hA) (by simpa using hk')
      simpa using h.1
    have hs' := jump_support hs (by omega : k < j) δ 0
    rw [List.replicate_succ, run, band_frontier hA hs' (by omega), hc, jump_zero_apply, ih hk', Finset.prod_range_succ]
    by_cases h : k = 0
    · subst k; simp [diagWeight, show (⟨0,by omega⟩ : Mode j) = 0 from rfl]
    · have hz : (⟨k,by omega⟩ : Mode j) ≠ 0 := by intro eq; have := congrArg Fin.val eq; simp at this; omega
      have hp : k = (k-1)+1 := by omega
      simp only [diagWeight, if_neg hz, Nat.add_sub_cancel]
      have hpow : δ^k = δ^(k-1)*δ := by conv_lhs => rw [hp, pow_succ]
      rw [hpow]
      ring

-- Exact selected-position difference, in a window of 2j+1 positions.
theorem middle_gap_difference {j : ℕ} (hj : 0 < j) (δ b : ℝ) (A : Mat j)
    (hA : Band A) (hS : Symm A) (c : ℕ → ℝ)
    (hc : ∀ k (hk : k+1 < j+2), A ⟨k+1,hk⟩ ⟨k,by omega⟩ = c k) :
    obs δ b (List.replicate j A ++ [1] ++ List.replicate j A) -
      obs δ 0 (List.replicate j A ++ [1] ++ List.replicate j A) =
      -(δ*b)^2 * (δ^(j-1) * ∏ t ∈ Finset.range j, c t)^2 := by
  let w := List.replicate j A
  have hB : ∀ B ∈ w, Band B := by intro B h; simp [w] at h; rcases h with ⟨_,rfl⟩; exact hA
  have hSy : ∀ B ∈ w, Symm B := by intro B h; simp [w] at h; rcases h with ⟨_,rfl⟩; exact hS
  have hLen : w.length ≤ j := by simp [w]
  have hrev : w.reverse = w := by simp [w]
  have hb := run_local δ b w hB hLen
  have hn := run_local δ (-b) w hB hLen
  have h0 := run_local δ 0 w hB hLen
  have hs : Supported j (run δ 0 w (e j)) := supported_mono h0.1 hLen
  change obs δ b (w ++ [1] ++ w) - obs δ 0 (w ++ [1] ++ w) = _
  rw [List.append_assoc, split_obs hj δ b w ([1] ++ w) hSy, split_obs hj δ 0 w ([1] ++ w) hSy]
  simp only [hrev, List.singleton_append, run, one_mulVec, neg_zero]
  rw [hb.2, hn.2, center_two δ b hs hs]
  have hf := replicate_frontier hj δ A hA c hc j le_rfl
  change run δ 0 w (e j) (low j) = _ at hf
  rw [hf]
  ring

lemma middle_sum {j : ℕ} (hj : 0 < j) (δ b : ℝ) (A : Mat j) (w : List (Mat j))
    (hw : ∀ B ∈ w, Symm B) :
    obs δ b (w ++ [A] ++ w) + obs δ b (w ++ [1-A] ++ w) =
    obs δ b (w ++ [1] ++ w) := by
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  rw [split_obs hj δ b w ([A] ++ w) hw, split_obs hj δ b w ([1-A] ++ w) hw,
    split_obs hj δ b w ([1] ++ w) hw]
  simp only [List.singleton_append, run, sub_mulVec, one_mulVec]
  -- linearity of the explicit jump and dot product
  have hlin (x y : Vec j) : jump δ b (x-y) = jump δ b x - jump δ b y := by
    funext i
    by_cases hl : i = low j
    · subst i; simp [jump, Pi.single_eq_of_ne (low_ne_high j), mul_sub]; ring
    · by_cases hh : i = high j
      · subst i; simp [jump, Pi.single_eq_of_ne (Ne.symm (low_ne_high j)), mul_sub]; ring
      · simp [jump, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hh, mul_sub]
  rw [hlin, dotProduct_sub]
  ring

-- At least one of the two actual binary words (central D or I-D) differs.
theorem first_binary_difference {j : ℕ} (hj : 0 < j) (δ b : ℝ) (hδ : δ ≠ 0) (hb : b ≠ 0)
    (A : Mat j) (hA : Band A) (hS : Symm A) (c : ℕ → ℝ)
    (hc : ∀ k (hk : k+1 < j+2), A ⟨k+1,hk⟩ ⟨k,by omega⟩ = c k)
    (hc0 : ∀ k < j, c k ≠ 0) :
    ∃ B : Mat j, (B = A ∨ B = 1-A) ∧
      obs δ b (List.replicate j A ++ [B] ++ List.replicate j A) ≠
      obs δ 0 (List.replicate j A ++ [B] ++ List.replicate j A) := by
  let w := List.replicate j A
  have hSy : ∀ B ∈ w, Symm B := by intro B h; simp [w] at h; rcases h with ⟨_,rfl⟩; exact hS
  have hgap := middle_gap_difference hj δ b A hA hS c hc
  have hp : (∏ t ∈ Finset.range j, c t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t ht => hc0 t (Finset.mem_range.mp ht))
  have hne : obs δ b (w ++ [1] ++ w) ≠ obs δ 0 (w ++ [1] ++ w) := by
    intro h
    rw [show obs δ b (List.replicate j A ++ [1] ++ List.replicate j A) = obs δ 0 (List.replicate j A ++ [1] ++ List.replicate j A) from h, sub_self] at hgap
    exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero hδ hb))) (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hδ) hp))) hgap.symm
  by_cases h : obs δ b (w ++ [A] ++ w) = obs δ 0 (w ++ [A] ++ w)
  · refine ⟨1-A, Or.inr rfl, ?_⟩
    intro h'
    apply hne
    rw [← middle_sum hj δ b A w hSy, ← middle_sum hj δ 0 A w hSy, h, h']
  · exact ⟨A, Or.inl rfl, h⟩


-- Matrix version of the explicit sampled transition in Jacobi coordinates.
def jumpM {j : ℕ} (δ b : ℝ) : Mat j :=
  diagonal (diagWeight δ) +
  vecMulVec (Pi.single (low j) (δ*b)) (Pi.single (high j) 1) +
  vecMulVec (Pi.single (high j) (-δ*b)) (Pi.single (low j) 1)

lemma outer_mulVec {j : ℕ} (u v w : Vec j) :
    vecMulVec u v *ᵥ w = fun i => u i * (v ⬝ᵥ w) := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]

lemma jumpM_apply {j : ℕ} (δ b : ℝ) (v : Vec j) : jumpM δ b *ᵥ v = jump δ b v := by
  rw [jumpM, add_mulVec, add_mulVec, outer_mulVec, outer_mulVec, single_dotProduct, single_dotProduct]
  funext i
  by_cases hl : i = low j
  · subst i; simp [jump, mulVec_diagonal, Pi.single_eq_of_ne (low_ne_high j)]
  · by_cases hh : i = high j
    · subst i; simp [jump, mulVec_diagonal, Pi.single_eq_of_ne (Ne.symm (low_ne_high j))]
    · simp [jump, mulVec_diagonal, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hh]

lemma jumpM_transpose {j : ℕ} (δ b : ℝ) : (jumpM δ b : Mat j)ᵀ = jumpM δ (-b) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  -- Equality follows by pairing against each coordinate of an arbitrary vector.
  funext k
  have h := jump_adjoint δ b (Pi.single i (1:ℝ) : Vec j) (Pi.single k (1:ℝ) : Vec j)
  rw [← jumpM_apply, ← jumpM_apply] at h
  simp only [single_dotProduct, one_mul, dotProduct_single, mul_one, mulVec_single_one] at h
  simpa only [mulVec_single_one, transpose_apply] using h

lemma jumpM_isUnit {j : ℕ} (hj : 0 < j) (δ b : ℝ) (hδ : δ ≠ 0) : IsUnit (jumpM δ b : Mat j) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have hz : jump δ b (u-v) = 0 := by
    rw [← jumpM_apply, mulVec_sub, huv, sub_self]
  let w := u-v
  have hlow := congrFun hz (low j)
  have hhigh := congrFun hz (high j)
  simp [jump, diagWeight, low_ne_zero hj, Pi.single_eq_of_ne (low_ne_high j)] at hlow
  simp [jump, diagWeight, high_ne_zero j, Pi.single_eq_of_ne (Ne.symm (low_ne_high j))] at hhigh
  have a : w (low j) + b*w (high j) = 0 := by
    change δ * w (low j) + δ*b*w (high j) = 0 at hlow
    apply (mul_eq_zero.mp (show δ * (w (low j) + b*w (high j)) = 0 by linarith)).resolve_left hδ
  have c : w (high j) - b*w (low j) = 0 := by
    change δ * w (high j) + -(δ*b*w (low j)) = 0 at hhigh
    apply (mul_eq_zero.mp (show δ * (w (high j) - b*w (low j)) = 0 by linarith)).resolve_left hδ
  have hpos : 0 < 1+b^2 := by nlinarith [sq_nonneg b]
  have hb0 : (1+b^2)*w (high j) = 0 := by nlinarith [congrArg (fun z : ℝ => b*z) a]
  have hh : w (high j) = 0 := (mul_eq_zero.mp hb0).resolve_left (ne_of_gt hpos)
  have hl : w (low j) = 0 := by rw [hh, mul_zero, add_zero] at a; exact a
  have hw : w = 0 := by
    funext i
    by_cases h1 : i = low j
    · simpa [h1] using hl
    by_cases h2 : i = high j
    · simpa [h2] using hh
    have hi := congrFun hz i
    have hi' : diagWeight δ i * w i = 0 := by simpa [jump, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, w] using hi
    have hdi : diagWeight δ i ≠ 0 := by by_cases h : i = 0 <;> simp [diagWeight, h, hδ]
    exact (mul_eq_zero.mp hi').resolve_left hdi
  exact sub_eq_zero.mp hw

lemma jumpM_nonsymmetric {j : ℕ} (hj : 0 < j) (δ b : ℝ) (hδ : δ ≠ 0) (hb : b ≠ 0) :
    ¬ Symm (jumpM δ b : Mat j) := by
  intro h
  have h' := h (low j) (high j)
  simp [jumpM, vecMulVec_apply, diagonal_apply_ne _ (low_ne_high j), diagonal_apply_ne _ (Ne.symm (low_ne_high j)), Pi.single_eq_of_ne (low_ne_high j), Pi.single_eq_of_ne (Ne.symm (low_ne_high j))] at h'
  have hn := mul_ne_zero hδ hb
  apply hn
  linarith

lemma jumpM_spd {j : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    Symm (jumpM δ 0 : Mat j) ∧ ∀ v : Vec j, v ≠ 0 → 0 < v ⬝ᵥ (jumpM δ 0 *ᵥ v) := by
  constructor
  · intro i k
    have h := jumpM_transpose (j:=j) δ 0
    rw [neg_zero] at h
    exact (congrArg (fun A : Mat j => A i k) h).symm
  · intro v hv
    rw [jumpM_apply]
    simp only [dotProduct, jump_zero_apply]
    have hn (i : Mode j) : 0 < diagWeight δ i := by by_cases h : i=0 <;> simp [diagWeight,h,hδ]
    have ht (i : Mode j) : 0 ≤ v i * (diagWeight δ i * v i) := by
      rw [← mul_assoc, mul_comm (v i) (diagWeight δ i), mul_assoc]
      exact mul_nonneg (le_of_lt (hn i)) (mul_self_nonneg _)
    have he : ∃ i, v i ≠ 0 := by
      by_contra! h; apply hv; funext i; exact h i
    obtain ⟨i, hi⟩ := he
    apply Finset.sum_pos' (fun k _ => ht k)
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [← mul_assoc, mul_comm (v i) (diagWeight δ i), mul_assoc]
    exact mul_pos (hn i) (mul_self_pos.mpr hi)


-- The basis interface is NOT an assumption about word-law equality.
-- It specifies the weighted orthonormal Jacobi frame; its existence is a separate obligation.
structure Frame (j : ℕ) where
  pi : Vec j
  x : Vec j
  C : Mat j
  B : Mat j
  pi_pos : ∀ i, 0 < pi i
  pi_sum : ∑ i, pi i = 1
  x_pos : ∀ i, 0 < x i
  x_lt : ∀ i, x i < 1
  x_inj : Function.Injective x
  CB : C * B = 1
  BC : B * C = 1
  B_eq : B = Cᵀ * diagonal pi
  C_zero : ∀ i, C i 0 = 1
  band : Band (B * diagonal x * C)
  edge : ∀ k (hk : k+1 < j+2), (B * diagonal x * C) ⟨k+1,hk⟩ ⟨k,by omega⟩ ≠ 0

-- Avoid field projection ambiguity: mode diagonal of the binary sensor.
def D {j : ℕ} (F : Frame j) : Mat j := F.B * diagonal F.x * F.C

def stateP {j : ℕ} (F : Frame j) (δ b : ℝ) : Mat j := F.C * jumpM δ b * F.B

def stateWord {j : ℕ} (F : Frame j) (δ b : ℝ) : List (Vec j) → Vec j
  | [] => 1
  | a::w => diagonal a *ᵥ (stateP F δ b *ᵥ stateWord F δ b w)

def stateObs {j : ℕ} (F : Frame j) (δ b : ℝ) (w : List (Vec j)) : ℝ := F.pi ⬝ᵥ stateWord F δ b w

def letter {j : ℕ} (F : Frame j) (a : Bool) : Vec j := if a then F.x else 1-F.x

def modeLetter {j : ℕ} (F : Frame j) (a : Bool) : Mat j := if a then D F else 1-D F

def binaryObs {j : ℕ} (F : Frame j) (δ b : ℝ) (w : List Bool) : ℝ := stateObs F δ b (w.map (letter F))

lemma C_e {j : ℕ} (F : Frame j) : F.C *ᵥ e j = 1 := by
  funext i; simpa [e, mulVec_single_one] using F.C_zero i
lemma e_B {j : ℕ} (F : Frame j) : e j ᵥ* F.B = F.pi := by
  funext i
  simp [e, F.B_eq, single_one_vecMul, mul_diagonal, F.C_zero]
lemma B_one {j : ℕ} (F : Frame j) : F.B *ᵥ (1 : Vec j) = e j := by
  rw [← C_e F, mulVec_mulVec, F.BC, one_mulVec]
lemma pi_C {j : ℕ} (F : Frame j) : F.pi ᵥ* F.C = e j := by
  rw [← e_B F, vecMul_vecMul, F.BC, vecMul_one]
lemma e_jumpM {j : ℕ} (hj : 0 < j) (δ b : ℝ) : e j ᵥ* jumpM δ b = e j := by
  rw [← mulVec_transpose, jumpM_transpose, jumpM_apply, jump_e hj]
lemma stateP_stoch {j : ℕ} (F : Frame j) (hj : 0 < j) (δ b : ℝ) : stateP F δ b *ᵥ (1 : Vec j) = 1 := by
  rw [stateP, ← mulVec_mulVec, B_one F, ← mulVec_mulVec, jumpM_apply, jump_e hj, C_e F]
lemma stateP_stationary {j : ℕ} (F : Frame j) (hj : 0 < j) (δ b : ℝ) : F.pi ᵥ* stateP F δ b = F.pi := by
  rw [stateP, ← vecMul_vecMul, ← vecMul_vecMul, pi_C F, e_jumpM hj, e_B F]
lemma stateP_unit {j : ℕ} (F : Frame j) (hj : 0 < j) (δ b : ℝ) (hδ : δ ≠ 0) : IsUnit (stateP F δ b) := by
  have hC : IsUnit F.C := (Matrix.isUnit_iff_isUnit_det F.C).mpr (Matrix.isUnit_det_of_right_inverse F.CB)
  have hB : IsUnit F.B := (Matrix.isUnit_iff_isUnit_det F.B).mpr (Matrix.isUnit_det_of_right_inverse F.BC)
  exact (hC.mul (jumpM_isUnit hj δ b hδ)).mul hB

lemma D_symm {j : ℕ} (F : Frame j) : Symm (D F) := by
  have h : (D F)ᵀ = D F := by
    rw [D, F.B_eq, transpose_mul, transpose_mul, diagonal_transpose, transpose_mul, diagonal_transpose, transpose_transpose]
    simp only [Matrix.mul_assoc]
    have hcomm : diagonal F.x * diagonal F.pi = diagonal F.pi * diagonal F.x := by
      simp only [diagonal_mul_diagonal]
      exact congrArg diagonal (funext (fun i => mul_comm (F.x i) (F.pi i)))
    rw [← Matrix.mul_assoc (diagonal F.x) (diagonal F.pi), hcomm, Matrix.mul_assoc]
  intro i k
  exact (congrArg (fun A : Mat j => A i k) h).symm

lemma modeLetter_band_symm {j : ℕ} (F : Frame j) (a : Bool) : Band (modeLetter F a) ∧ Symm (modeLetter F a) := by
  cases a
  · simp only [modeLetter, Bool.false_eq_true, if_false]
    constructor
    · intro i k h
      have hne : i ≠ k := by intro he; subst k; omega
      simp [Matrix.sub_apply, Matrix.one_apply_ne hne, F.band i k h, D]
    · intro i k
      simp only [Matrix.sub_apply]
      rw [D_symm F i k]
      by_cases he : i = k
      · subst k; rfl
      · simp [Matrix.one_apply_ne he, Matrix.one_apply_ne (Ne.symm he)]
  · exact ⟨F.band, D_symm F⟩

lemma conjugate_letter {j : ℕ} (F : Frame j) (a : Bool) :
    F.B * diagonal (letter F a) * F.C = modeLetter F a := by
  cases a
  · simp only [letter, modeLetter, Bool.false_eq_true, if_false, diagonal_sub]
    have hd : diagonal (1-F.x) = (1 : Mat j) - diagonal F.x := by
      rw [← diagonal_one, diagonal_sub]; rfl
    rw [hd, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, F.BC, D]
  · rfl

lemma stateP_C {j : ℕ} (F : Frame j) (δ b : ℝ) : stateP F δ b * F.C = F.C * jumpM δ b := by
  rw [stateP, mul_assoc, F.BC, mul_one]
lemma letter_C {j : ℕ} (F : Frame j) (a : Bool) : diagonal (letter F a) * F.C = F.C * modeLetter F a := by
  rw [← conjugate_letter, ← mul_assoc, ← mul_assoc, F.CB, one_mul]

lemma stateWord_coord {j : ℕ} (F : Frame j) (δ b : ℝ) (w : List Bool) :
    stateWord F δ b (w.map (letter F)) = F.C *ᵥ run δ b (w.map (modeLetter F)) (e j) := by
  induction w with
  | nil => simp [stateWord, run, C_e F]
  | cons a w ih =>
    simp only [List.map_cons, stateWord, run, ih]
    rw [mulVec_mulVec _ (stateP F δ b) F.C, stateP_C, ← mulVec_mulVec, mulVec_mulVec _ (diagonal (letter F a)) F.C, letter_C, ← mulVec_mulVec, jumpM_apply]

lemma binaryObs_coord {j : ℕ} (F : Frame j) (δ b : ℝ) (w : List Bool) :
    binaryObs F δ b w = obs δ b (w.map (modeLetter F)) := by
  rw [binaryObs, stateObs, stateWord_coord, dotProduct_mulVec, pi_C, obs]

-- This is a theorem about actual finite-state word probabilities, conditional on the frame.
theorem frame_short_words {j : ℕ} (F : Frame j) (hj : 0 < j) (δ b : ℝ) (w : List Bool)
    (hlen : w.length ≤ 2*j) : binaryObs F δ b w = binaryObs F δ 0 w := by
  rw [binaryObs_coord, binaryObs_coord]
  apply short_words hj δ b
  · intro A hA
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hA
    exact modeLetter_band_symm F a
  · simpa using hlen

theorem frame_first_word {j : ℕ} (F : Frame j) (hj : 0 < j) (δ b : ℝ) (hδ : δ ≠ 0) (hb : b ≠ 0) :
    ∃ w : List Bool, w.length = 2*j+1 ∧ binaryObs F δ b w ≠ binaryObs F δ 0 w := by
  let c (k : ℕ) : ℝ := if hk : k+1 < j+2 then D F ⟨k+1,hk⟩ ⟨k,by omega⟩ else 0
  have hc : ∀ k (hk : k+1 < j+2), D F ⟨k+1,hk⟩ ⟨k,by omega⟩ = c k := by intro k hk; unfold c; rw [dif_pos hk]
  have hc0 : ∀ k < j, c k ≠ 0 := by
    intro k hk
    have h : k+1 < j+2 := by omega
    unfold c; rw [dif_pos h]; exact F.edge k h
  obtain ⟨B,hB,hne⟩ := first_binary_difference hj δ b hδ hb (D F) F.band (D_symm F) c hc hc0
  obtain ⟨a,ha⟩ : ∃ a : Bool, modeLetter F a = B := by
    rcases hB with h | h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,h.symm⟩
  refine ⟨List.replicate j true ++ [a] ++ List.replicate j true, ?_, ?_⟩
  · simp; omega
  · rw [binaryObs_coord,binaryObs_coord]
    simpa [List.map_append,List.map_replicate,modeLetter, ← ha] using hne


lemma jumpM_affine {j : ℕ} (δ b : ℝ) :
    (jumpM δ b : Mat j) = jumpM 0 b + δ • (jumpM 1 b - jumpM 0 b) := by
  apply Matrix.ext
  intro i k
  simp only [jumpM, diagWeight, diagonal_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring

lemma jumpM_zero {j : ℕ} (b : ℝ) : (jumpM 0 b : Mat j) = vecMulVec (e j) (e j) := by
  apply Matrix.ext
  intro i k
  simp only [jumpM, diagWeight, e, diagonal_apply, Matrix.add_apply, vecMulVec_apply, Pi.single_apply]
  split_ifs <;> simp_all

lemma mul_outer {j : ℕ} (A : Mat j) (u v : Vec j) :
    A * vecMulVec u v = vecMulVec (A *ᵥ u) v := by
  apply Matrix.ext
  intro i k
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
lemma outer_mul {j : ℕ} (A : Mat j) (u v : Vec j) :
    vecMulVec u v * A = vecMulVec u (v ᵥ* A) := by
  apply Matrix.ext
  intro i k
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

def J {j : ℕ} (F : Frame j) : Mat j := vecMulVec (1 : Vec j) F.pi
lemma stateP_zero {j : ℕ} (F : Frame j) (b : ℝ) : stateP F 0 b = J F := by
  rw [stateP,jumpM_zero,mul_outer,outer_mul,C_e F,e_B F,J]
lemma stateP_affine {j : ℕ} (F : Frame j) (δ b : ℝ) :
    stateP F δ b = J F + δ • (stateP F 1 b - J F) := by
  rw [← stateP_zero F b]
  conv_lhs => rw [stateP,jumpM_affine,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul]
  rfl

-- Uniform positivity on a finite set of affine entry functions.
theorem finite_affine_pos {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∀ i, 0 < a i + δ*b i := by
  classical
  have hs (s : Finset ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∀ i ∈ s, 0 < a i + δ*b i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε,hε,he⟩ := ih
      have hpos : 0 < |b i|+1 := by positivity
      let t := a i / (|b i|+1)
      have ht : 0 < t := div_pos (ha i) hpos
      refine ⟨min ε t, lt_min hε ht, ?_⟩
      intro δ hδ hmin k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · have hdt : δ < t := lt_of_lt_of_le hmin (min_le_right _ _)
        have hmul : δ*(|b k|+1) < a k := (lt_div_iff₀ hpos).mp hdt
        have hneg : δ*(-|b k|) ≤ δ*b k := mul_le_mul_of_nonneg_left (neg_abs_le _) (le_of_lt hδ)
        nlinarith
      · exact he δ hδ (lt_of_lt_of_le hmin (min_le_left _ _)) k hk
  obtain ⟨ε,hε,he⟩ := hs Finset.univ
  exact ⟨ε,hε,fun δ hd hlt i => he δ hd hlt i (Finset.mem_univ i)⟩

theorem stateP_eventually_positive {j : ℕ} (F : Frame j) (b : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∀ i k, 0 < stateP F δ b i k := by
  let a : Mode j × Mode j → ℝ := fun p => F.pi p.2
  let d : Mode j × Mode j → ℝ := fun p => stateP F 1 b p.1 p.2 - F.pi p.2
  obtain ⟨ε,hε,h⟩ := finite_affine_pos a d (fun p => F.pi_pos p.2)
  refine ⟨ε,hε,?_⟩
  intro δ hδ hlt i k
  rw [stateP_affine]
  simpa [a,d,J,vecMulVec_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] using h δ hδ hlt (i,k)

-- Exact weighted detailed balance, and its equivalence to mode symmetry.
def DB {j : ℕ} (F : Frame j) (P : Mat j) : Prop := diagonal F.pi * P = Pᵀ * diagonal F.pi

lemma B_trans {j : ℕ} (F : Frame j) : F.Bᵀ = diagonal F.pi * F.C := by
  rw [F.B_eq,transpose_mul,diagonal_transpose,transpose_transpose]
lemma weighted_left {j : ℕ} (F : Frame j) (δ b : ℝ) :
    diagonal F.pi * stateP F δ b = F.Bᵀ * jumpM δ b * F.B := by
  calc
    _ = (diagonal F.pi * F.C) * jumpM δ b * F.B := by simp only [stateP,Matrix.mul_assoc]
    _ = _ := by rw [← B_trans F]

lemma weighted_right {j : ℕ} (F : Frame j) (δ b : ℝ) :
    (stateP F δ b)ᵀ * diagonal F.pi = F.Bᵀ * (jumpM δ b)ᵀ * F.B := by
  calc
    _ = F.Bᵀ * (jumpM δ b)ᵀ * (F.Cᵀ * diagonal F.pi) := by simp only [stateP,transpose_mul,Matrix.mul_assoc]
    _ = _ := by rw [← F.B_eq]

lemma stateP_DB_iff {j : ℕ} (F : Frame j) (δ b : ℝ) :
    DB F (stateP F δ b) ↔ (jumpM δ b : Mat j) = (jumpM δ b : Mat j)ᵀ := by
  rw [DB,weighted_left,weighted_right]
  constructor
  · intro h
    have hcb : F.Cᵀ * F.Bᵀ = 1 := by rw [← transpose_mul, F.BC, transpose_one]
    have cancel (X : Mat j) : F.Cᵀ * (F.Bᵀ * X * F.B) * F.C = X := by
      calc
        _ = (F.Cᵀ * F.Bᵀ) * X * (F.B * F.C) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcb,F.BC,Matrix.one_mul,Matrix.mul_one]
    calc
      _ = F.Cᵀ * (F.Bᵀ * jumpM δ b * F.B) * F.C := (cancel _).symm
      _ = F.Cᵀ * (F.Bᵀ * (jumpM δ b)ᵀ * F.B) * F.C := by rw [h]
      _ = _ := cancel _
  · intro h; exact congrArg (fun X : Mat j => F.Bᵀ * X * F.B) h

lemma stateP_spd {j : ℕ} (F : Frame j) (δ : ℝ) (hδ : 0 < δ) :
    DB F (stateP F δ 0) ∧ ∀ v : Vec j, v ≠ 0 → 0 < v ⬝ᵥ (diagonal F.pi * stateP F δ 0) *ᵥ v := by
  constructor
  · exact (stateP_DB_iff F δ 0).mpr (by rw [jumpM_transpose, neg_zero])
  · intro v hv
    have hBv : F.B *ᵥ v ≠ 0 := by
      intro h
      have hh := congrArg (fun w : Vec j => F.C *ᵥ w) h
      change F.C *ᵥ (F.B *ᵥ v) = F.C *ᵥ 0 at hh
      rw [mulVec_mulVec,F.CB,one_mulVec,mulVec_zero] at hh
      exact hv hh
    rw [weighted_left,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
    exact (jumpM_spd δ hδ).2 _ hBv

-- Joint state-space theorem: every admissible frame yields the actual discrete-time model.
theorem conditional_binary_sharpness {j : ℕ} (F : Frame j) (hj : 0 < j) (b : ℝ) (hb : b ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ i k, 0 < stateP F δ b i k ∧ 0 < stateP F δ 0 i k) ∧
      stateP F δ b *ᵥ (1 : Vec j) = 1 ∧ stateP F δ 0 *ᵥ (1 : Vec j) = 1 ∧
      F.pi ᵥ* stateP F δ b = F.pi ∧ F.pi ᵥ* stateP F δ 0 = F.pi ∧
      IsUnit (stateP F δ b) ∧ IsUnit (stateP F δ 0) ∧
      ¬ DB F (stateP F δ b) ∧ DB F (stateP F δ 0) ∧
      (∀ v : Vec j, v ≠ 0 → 0 < v ⬝ᵥ (diagonal F.pi * stateP F δ 0) *ᵥ v) ∧
      (∀ w : List Bool, w.length ≤ 2*j → binaryObs F δ b w = binaryObs F δ 0 w) ∧
      (∃ w : List Bool, w.length = 2*j+1 ∧ binaryObs F δ b w ≠ binaryObs F δ 0 w) := by
  obtain ⟨ε,hε,he⟩ := stateP_eventually_positive F b
  obtain ⟨ε',hε',he'⟩ := stateP_eventually_positive F 0
  let δ : ℝ := min 1 (min ε ε') / 2
  have hm : 0 < min 1 (min ε ε') := lt_min zero_lt_one (lt_min hε hε')
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hdm : δ < min 1 (min ε ε') := by dsimp [δ]; linarith
  have hd1 : δ < 1 := lt_of_lt_of_le hdm (min_le_left _ _)
  have hde : δ < ε := lt_of_lt_of_le hdm ((min_le_right _ _).trans (min_le_left _ _))
  have hde' : δ < ε' := lt_of_lt_of_le hdm ((min_le_right _ _).trans (min_le_right _ _))
  have hδ := ne_of_gt hd
  refine ⟨δ,hd,hd1,fun i k => ⟨he δ hd hde i k,he' δ hd hde' i k⟩,
    stateP_stoch F hj δ b,stateP_stoch F hj δ 0,stateP_stationary F hj δ b,stateP_stationary F hj δ 0,
    stateP_unit F hj δ b hδ,stateP_unit F hj δ 0 hδ,?_,(stateP_spd F δ hd).1,(stateP_spd F δ hd).2,
    fun w hw => frame_short_words F hj δ b w hw,frame_first_word F hj δ b hδ hb⟩
  intro h
  have heq := (stateP_DB_iff F δ b).mp h
  apply jumpM_nonsymmetric hj δ b hδ hb
  intro i k
  exact congrArg (fun A : Mat j => A i k) heq


-- Elementary weighted Gram-Schmidt; avoids importing the uncached analytic inner-product stack.
def ip {j : ℕ} (π u v : Vec j) : ℝ := ∑ i, π i * (u i * v i)
lemma ip_symm {j : ℕ} (π u v : Vec j) : ip π u v = ip π v u := by
  unfold ip; apply Finset.sum_congr rfl; intro i _; ring
lemma ip_zero_right {j : ℕ} (π u : Vec j) : ip π u 0 = 0 := by simp [ip]
lemma ip_add_right {j : ℕ} (π u v w : Vec j) : ip π u (v+w) = ip π u v + ip π u w := by
  simp only [ip,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma ip_sub_right {j : ℕ} (π u v w : Vec j) : ip π u (v-w) = ip π u v - ip π u w := by
  simp only [ip,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma ip_smul_right {j : ℕ} (π u v : Vec j) (a : ℝ) : ip π u (a • v) = a * ip π u v := by
  simp only [ip,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring
lemma ip_smul_left {j : ℕ} (π u v : Vec j) (a : ℝ) : ip π (a • u) v = a * ip π u v := by
  rw [ip_symm π (a • u), ip_smul_right, ip_symm π v]
lemma ip_sum_right {j : ℕ} {ι : Type*} (π u : Vec j) (s : Finset ι) (v : ι → Vec j) :
    ip π u (∑ i ∈ s,v i) = ∑ i ∈ s, ip π u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_zero_right]
  | insert i s h ih => rw [Finset.sum_insert h,ip_add_right,ih,Finset.sum_insert h]
lemma ip_self_pos {j : ℕ} (π u : Vec j) (hp : ∀ i,0<π i) (hu : u ≠ 0) : 0 < ip π u u := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; apply hu; funext i; exact h i
  unfold ip
  exact Finset.sum_pos' (fun k _ => mul_nonneg (le_of_lt (hp k)) (mul_self_nonneg _))
    ⟨i,Finset.mem_univ i,mul_pos (hp i) (mul_self_pos.mpr hi)⟩

def powV {j : ℕ} (x : Vec j) (k : Mode j) : Vec j := fun i => x i ^ k.val
lemma powV_independent {j : ℕ} (x : Vec j) (hx : Function.Injective x) : LinearIndependent ℝ (powV x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hv : ∀ i : Mode j, (∑ l : Mode j, g l * x i ^ l.val) = 0 := by
    intro i
    have h := congrFun hg i
    simpa [powV,Finset.sum_apply] using h
  have h := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hx hv
  exact congrFun h k

def gs {j : ℕ} (π x : Vec j) (k : Mode j) : Vec j :=
  powV x k - ∑ i : ↥(Finset.Iio k), (ip π (gs π x i) (powV x k) / ip π (gs π x i) (gs π x i)) • gs π x i
termination_by k.val
decreasing_by
  have h : (i : Mode j) < k := Finset.mem_Iio.mp i.2
  exact h

lemma gs_def {j : ℕ} (π x : Vec j) (k : Mode j) :
    gs π x k = powV x k - ∑ i ∈ Finset.Iio k, (ip π (gs π x i) (powV x k) / ip π (gs π x i) (gs π x i)) • gs π x i := by
  rw [← Finset.sum_attach,Finset.attach_eq_univ,gs]

lemma gs_orth_lt {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) :
    ∀ a b : Mode j, a < b → ip π (gs π x a) (gs π x b) = 0 := by
  intro a b hab
  revert a
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a hab
    rw [gs_def π x b,ip_sub_right,ip_sum_right]
    simp only [ip_smul_right]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_Iio.mpr hab)]
    · by_cases ha : gs π x a = 0
      · rw [ha]; simp [ip,ip_zero_right]
      · have hpos := ip_self_pos π (gs π x a) hp ha
        rw [div_mul_cancel₀ _ (ne_of_gt hpos),sub_self]
    · intro i hi hia
      have hi' : i < b := Finset.mem_Iio.mp hi
      have hzero : ip π (gs π x a) (gs π x i) = 0 := by
        rcases lt_or_gt_of_ne hia with h | h
        · rw [ip_symm]; exact ih a hab i h
        · exact ih i hi' a h
      rw [hzero,mul_zero]

lemma gs_orth {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) {a b : Mode j} (hab : a ≠ b) :
    ip π (gs π x a) (gs π x b) = 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact gs_orth_lt π x hp a b h
  · rw [ip_symm]; exact gs_orth_lt π x hp b a h

lemma gs_mem_span {j : ℕ} (π x : Vec j) : ∀ k : Mode j,
    gs π x k ∈ Submodule.span ℝ (powV x '' Set.Iic k) := by
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rw [gs_def]
    have hk : powV x k ∈ Submodule.span ℝ (powV x '' Set.Iic k) := Submodule.subset_span ⟨k,Set.mem_Iic.mpr le_rfl,rfl⟩
    apply Submodule.sub_mem _ hk
    apply Submodule.sum_mem
    intro i hi
    have hik : i < k := Finset.mem_Iio.mp hi
    apply Submodule.smul_mem
    exact Submodule.span_mono (Set.image_subset _ (Set.Iic_subset_Iic.mpr hik.le)) (ih i hik)

lemma gs_ne_zero {j : ℕ} (π x : Vec j) (hx : Function.Injective x) (k : Mode j) : gs π x k ≠ 0 := by
  intro hz
  rw [gs_def,sub_eq_zero] at hz
  have hmem : powV x k ∈ Submodule.span ℝ (powV x '' Set.Iio k) := by
    rw [hz]
    apply Submodule.sum_mem
    intro i hi
    have hik : i < k := Finset.mem_Iio.mp hi
    apply Submodule.smul_mem
    exact Submodule.span_mono (Set.image_subset _ (fun a ha => lt_of_le_of_lt ha hik)) (gs_mem_span π x i)
  exact (powV_independent x hx).not_mem_span_image (by simp : k ∉ Set.Iio k) hmem

lemma gs_ip_pow_lt {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) {a b : Mode j} (h : a < b) :
    ip π (gs π x b) (powV x a) = 0 := by
  have hdecomp : powV x a = gs π x a + ∑ i ∈ Finset.Iio a, (ip π (gs π x i) (powV x a) / ip π (gs π x i) (gs π x i)) • gs π x i := by
    rw [gs_def π x a,sub_add_cancel]
  rw [hdecomp,ip_add_right,gs_orth π x hp h.ne',ip_sum_right,zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  rw [ip_smul_right,gs_orth π x hp (lt_trans (Finset.mem_Iio.mp hi) h).ne',mul_zero]


lemma gs_ip_span_lt {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (b : Mode j) {v : Vec j}
    (hv : v ∈ Submodule.span ℝ (powV x '' Set.Iio b)) : ip π (gs π x b) v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h => obtain ⟨a,ha,rfl⟩ := h; exact gs_ip_pow_lt π x hp ha
  | zero => exact ip_zero_right π _
  | add u v _ _ hu hv => rw [ip_add_right,hu,hv,add_zero]
  | smul a v _ hv => rw [ip_smul_right,hv,mul_zero]

def xmul {j : ℕ} (x v : Vec j) : Vec j := fun s => x s * v s
lemma xmul_zero {j : ℕ} (x : Vec j) : xmul x 0 = 0 := by
  funext s; simp [xmul]
lemma xmul_add {j : ℕ} (x u v : Vec j) : xmul x (u+v) = xmul x u + xmul x v := by
  funext s; simp [xmul,mul_add]
lemma xmul_sub {j : ℕ} (x u v : Vec j) : xmul x (u-v) = xmul x u - xmul x v := by
  funext s; simp [xmul,mul_sub]
lemma xmul_smul {j : ℕ} (x v : Vec j) (a : ℝ) : xmul x (a • v) = a • xmul x v := by
  funext s; simp [xmul]; ring
lemma xmul_sum {j : ℕ} {ι : Type*} (x : Vec j) (s : Finset ι) (v : ι → Vec j) :
    xmul x (∑ i ∈ s,v i) = ∑ i ∈ s,xmul x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xmul_zero]
  | insert i s h ih => rw [Finset.sum_insert h,xmul_add,ih,Finset.sum_insert h]
lemma xmul_pow {j : ℕ} (x : Vec j) (a : Mode j) (ha : a.val+1 < j+2) :
    xmul x (powV x a) = powV x ⟨a.val+1,ha⟩ := by
  funext s; simp [xmul,powV,pow_succ,mul_comm]
lemma xmul_span_lt {j : ℕ} (x : Vec j) (a b : Mode j) (hab : a.val+1 < b.val) {v : Vec j}
    (hv : v ∈ Submodule.span ℝ (powV x '' Set.Iic a)) : xmul x v ∈ Submodule.span ℝ (powV x '' Set.Iio b) := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨k,hk,rfl⟩ := h
    have hk' : k.val ≤ a.val := hk
    have hb' : b.val < j+2 := b.isLt
    have ht : k.val+1 < j+2 := by omega
    rw [xmul_pow x k ht]
    apply Submodule.subset_span
    refine ⟨⟨k.val+1,ht⟩,?_,rfl⟩
    exact show k.val+1 < b.val by omega
  | zero => rw [xmul_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [xmul_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [xmul_smul]; exact Submodule.smul_mem _ _ hv

lemma ip_xmul_swap {j : ℕ} (π x u v : Vec j) : ip π u (xmul x v) = ip π v (xmul x u) := by
  unfold ip xmul; apply Finset.sum_congr rfl; intro i _; ring
lemma gs_band {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (a b : Mode j)
    (h : a.val > b.val+1 ∨ b.val > a.val+1) : ip π (gs π x a) (xmul x (gs π x b)) = 0 := by
  rcases h with h | h
  · exact gs_ip_span_lt π x hp a (xmul_span_lt x b a h (gs_mem_span π x b))
  · rw [ip_xmul_swap]; exact gs_ip_span_lt π x hp b (xmul_span_lt x a b h (gs_mem_span π x a))

lemma gs_ip_pow_self {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (b : Mode j) :
    ip π (gs π x b) (powV x b) = ip π (gs π x b) (gs π x b) := by
  have hdecomp : powV x b = gs π x b + ∑ i ∈ Finset.Iio b, (ip π (gs π x i) (powV x b) / ip π (gs π x i) (gs π x i)) • gs π x i := by
    rw [gs_def π x b,sub_add_cancel]
  conv_lhs => rw [hdecomp,ip_add_right,ip_sum_right]
  have hs : (∑ i ∈ Finset.Iio b, ip π (gs π x b) ((ip π (gs π x i) (powV x b) / ip π (gs π x i) (gs π x i)) • gs π x i)) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [ip_smul_right,gs_orth π x hp (Finset.mem_Iio.mp hi).ne',mul_zero]
  rw [hs,add_zero]

lemma gs_neighbor {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (hx : Function.Injective x)
    (a : Mode j) (ha : a.val+1 < j+2) :
    0 < ip π (gs π x ⟨a.val+1,ha⟩) (xmul x (gs π x a)) := by
  let b : Mode j := ⟨a.val+1,ha⟩
  change 0 < ip π (gs π x b) (xmul x (gs π x a))
  conv_rhs => rw [gs_def π x a,xmul_sub,xmul_pow x a ha,xmul_sum,ip_sub_right,ip_sum_right]
  have hs : (∑ i ∈ Finset.Iio a, ip π (gs π x b) (xmul x ((ip π (gs π x i) (powV x a) / ip π (gs π x i) (gs π x i)) • gs π x i))) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [xmul_smul,ip_smul_right]
    have hik' : i < a := Finset.mem_Iio.mp hi
    have hik : i.val < a.val := hik'
    have hib : i.val+1 < b.val := by dsimp [b]; omega
    rw [gs_ip_span_lt π x hp b (xmul_span_lt x i b hib (gs_mem_span π x i)),mul_zero]
  rw [hs,sub_zero,gs_ip_pow_self π x hp b]
  exact ip_self_pos π _ hp (gs_ne_zero π x hx b)

def gsScale {j : ℕ} (π x : Vec j) (k : Mode j) : ℝ := (Real.sqrt (ip π (gs π x k) (gs π x k)))⁻¹

def normV {j : ℕ} (π x : Vec j) (k : Mode j) : Vec j := gsScale π x k • gs π x k
lemma gsScale_pos {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (hx : Function.Injective x) (k : Mode j) :
    0 < gsScale π x k := inv_pos.mpr (Real.sqrt_pos.2 (ip_self_pos π _ hp (gs_ne_zero π x hx k)))
lemma normV_orthonormal {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (hx : Function.Injective x)
    (a b : Mode j) : ip π (normV π x a) (normV π x b) = if a=b then 1 else 0 := by
  rw [normV,normV,ip_smul_left,ip_smul_right]
  by_cases h : a=b
  · subst b
    rw [if_pos rfl]
    let t := ip π (gs π x a) (gs π x a)
    have ht : 0<t := ip_self_pos π _ hp (gs_ne_zero π x hx a)
    have hrt : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
    change (Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * t) = 1
    have hs := Real.sq_sqrt (le_of_lt ht)
    calc
      _ = (Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * (Real.sqrt t)^2) := by rw [hs]
      _ = 1 := by field_simp
  · rw [if_neg h,gs_orth π x hp h,mul_zero,mul_zero]

lemma gs_zero {j : ℕ} (π x : Vec j) : gs π x 0 = 1 := by
  have h : Finset.Iio (0 : Mode j) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro k hk; have hk' : k < (0 : Mode j) := Finset.mem_Iio.mp hk
    have hh : k.val < 0 := hk'; omega
  rw [gs_def,h,Finset.sum_empty,sub_zero]
  funext s; simp [powV]
lemma normV_zero {j : ℕ} (π x : Vec j) (hs : ∑ i, π i = 1) : normV π x 0 = 1 := by
  have h : ip π (1 : Vec j) 1 = 1 := by simpa [ip] using hs
  simp [normV,gsScale,gs_zero,h]
lemma normV_band {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (a b : Mode j)
    (h : a.val > b.val+1 ∨ b.val > a.val+1) : ip π (normV π x a) (xmul x (normV π x b)) = 0 := by
  rw [normV,normV,xmul_smul,ip_smul_left,ip_smul_right,gs_band π x hp a b h,mul_zero,mul_zero]
lemma normV_neighbor {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (hx : Function.Injective x)
    (a : Mode j) (ha : a.val+1 < j+2) : 0 < ip π (normV π x ⟨a.val+1,ha⟩) (xmul x (normV π x a)) := by
  rw [normV,normV,xmul_smul,ip_smul_left,ip_smul_right]
  exact mul_pos (gsScale_pos π x hp hx _) (mul_pos (gsScale_pos π x hp hx _) (gs_neighbor π x hp hx a ha))

-- Establishes the basis interface for every fixed admissible binary calibration and pi.
def makeFrame {j : ℕ} (π x : Vec j) (hp : ∀ i,0<π i) (hs : ∑ i,π i=1)
    (hx0 : ∀ i,0<x i) (hx1 : ∀ i,x i<1) (hx : Function.Injective x) : Frame j := by
  let C : Mat j := Matrix.of (fun s k => normV π x k s)
  let B : Mat j := Cᵀ * diagonal π
  have hC : ∀ i, C i 0 = 1 := by intro i; exact congrFun (normV_zero π x hs) i
  have hBC : B*C = 1 := by
    apply Matrix.ext; intro a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    have he : (∑ s, B a s * C s b) = ip π (normV π x a) (normV π x b) := by
      unfold ip; apply Finset.sum_congr rfl; intro s _
      simp [B,C,Matrix.mul_diagonal]; ring
    rw [he,normV_orthonormal π x hp hx]
  have hCB : C*B = 1 := Matrix.mul_eq_one_comm.mp hBC
  have hd (a b : Mode j) : (B*diagonal x*C) a b = ip π (normV π x a) (xmul x (normV π x b)) := by
    rw [Matrix.mul_apply]; unfold ip; apply Finset.sum_congr rfl; intro s _
    simp [B,C,xmul,Matrix.mul_diagonal]; ring
  exact { pi:=π, x:=x, C:=C, B:=B, pi_pos:=hp,pi_sum:=hs,x_pos:=hx0,x_lt:=hx1,x_inj:=hx,CB:=hCB,BC:=hBC,
          B_eq:=rfl,C_zero:=hC,band:=fun a b hab => (hd a b).trans (normV_band π x hp a b hab),
          edge:=fun k hk => by rw [hd]; exact ne_of_gt (normV_neighbor π x hp hx ⟨k,by omega⟩ hk) }


section GenericHMM
variable {S A : Type*} [Fintype S] [DecidableEq S]

def wordVec (K : Matrix S S ℝ) (E : A → S → ℝ) : List A → S → ℝ
  | [] => 1
  | a::w => diagonal (E a) *ᵥ (K *ᵥ wordVec K E w)

def law (π : S → ℝ) (K : Matrix S S ℝ) (E : A → S → ℝ) (w : List A) : ℝ := π ⬝ᵥ wordVec K E w

def SensorOK [Fintype A] (E : A → S → ℝ) (r : ℕ) : Prop :=
  (∀ a s, 0 < E a s) ∧ (∀ s, ∑ a, E a s = 1) ∧
  Function.Injective (fun s a => E a s) ∧
  Module.finrank ℝ (Submodule.span ℝ (Set.range E)) = r

def ModelOK (π : S → ℝ) (P Q : Matrix S S ℝ) : Prop :=
  (∀ i k, 0 < P i k ∧ 0 < Q i k) ∧ P *ᵥ (1 : S → ℝ) = 1 ∧ Q *ᵥ (1 : S → ℝ) = 1 ∧
  π ᵥ* P = π ∧ π ᵥ* Q = π ∧ IsUnit P ∧ IsUnit Q ∧
  diagonal π * P ≠ Pᵀ * diagonal π ∧ diagonal π * Q = Qᵀ * diagonal π ∧
  (∀ v : S → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (diagonal π * Q) *ᵥ v)

def SharpAt (π : S → ℝ) (P Q : Matrix S S ℝ) (E : A → S → ℝ) (L : ℕ) : Prop :=
  (∀ w : List A, w.length < L → law π P E w = law π Q E w) ∧
  (∃ w : List A, w.length = L ∧ law π P E w ≠ law π Q E w)
end GenericHMM

def binaryE {j : ℕ} (x : Vec j) (a : Bool) : Vec j := if a then x else 1-x

lemma binaryE_independent {j : ℕ} (x : Vec j) (hx : Function.Injective x) : LinearIndependent ℝ (binaryE x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h (s : Mode j) : g false * (1-x s) + g true*x s = 0 := by
    have hs := congrFun hg s
    simpa [binaryE,Finset.sum_apply,Fintype.sum_bool,add_comm] using hs
  have hne : x 0 ≠ x 1 := by
    intro he
    have hh := hx he
    have hh' := congrArg Fin.val hh
    simp at hh'
  have h0 := h 0
  have h1 := h 1
  have ht : (g true-g false)*(x 0-x 1)=0 := by linarith
  have he : g true-g false = 0 := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hne)
  have heq : g true = g false := sub_eq_zero.mp he
  rw [heq] at h0
  have hfalse : g false=0 := by linarith
  have htrue : g true=0 := heq.trans hfalse
  cases a <;> assumption

lemma binary_sensorOK {j : ℕ} (x : Vec j) (hx0 : ∀ i,0<x i) (hx1 : ∀ i,x i<1) (hx : Function.Injective x) :
    SensorOK (binaryE x) 2 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a s; cases a <;> simp [binaryE,hx0 s,sub_pos.mpr (hx1 s)]
  · intro s; simp [binaryE,Fintype.sum_bool]
  · intro s t h; apply hx; simpa [binaryE] using congrFun h true
  · rw [finrank_span_eq_card (binaryE_independent x hx)]; simp

lemma stateWord_generic {j : ℕ} (F : Frame j) (δ b : ℝ) (w : List Bool) :
    stateWord F δ b (w.map (letter F)) = wordVec (stateP F δ b) (binaryE F.x) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons,stateWord,wordVec,ih]; rfl
lemma binaryObs_generic {j : ℕ} (F : Frame j) (δ b : ℝ) (w : List Bool) :
    binaryObs F δ b w = law F.pi (stateP F δ b) (binaryE F.x) w := by
  rw [binaryObs,stateObs,stateWord_generic,law]

-- Complete general binary discrete-time sharpness for EVERY fixed distinct binary sensor and pi.
theorem binary_sharpness {j : ℕ} (hj : 0 < j) (π x : Vec j)
    (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (hx0 : ∀ i,0<x i) (hx1 : ∀ i,x i<1) (hx : Function.Injective x) :
    SensorOK (binaryE x) 2 ∧ ∃ P Q : Mat j, ModelOK π P Q ∧ SharpAt π P Q (binaryE x) (2*j+1) := by
  refine ⟨binary_sensorOK x hx0 hx1 hx,?_⟩
  let F := makeFrame π x hp hs hx0 hx1 hx
  obtain ⟨δ,hδ,hδ1,hpos,hps,hqs,hpst,hqst,hpu,hqu,hpdb,hqdb,hspd,hshort,hfirst⟩ :=
    conditional_binary_sharpness F hj 1 one_ne_zero
  refine ⟨stateP F δ 1,stateP F δ 0,⟨hpos,hps,hqs,hpst,hqst,hpu,hqu,hpdb,hqdb,hspd⟩,?_⟩
  constructor
  · intro w hw
    have h := hshort w (by omega)
    rw [binaryObs_generic,binaryObs_generic] at h
    exact h
  · obtain ⟨w,hlen,hne⟩ := hfirst
    rw [binaryObs_generic,binaryObs_generic] at hne
    exact ⟨w,hlen,hne⟩


section Reset
variable {S A : Type*} [Fintype S] [DecidableEq S]

def reset (π : S → ℝ) (ε : ℝ) (K : Matrix S S ℝ) : Matrix S S ℝ :=
  ε • K + (1-ε) • vecMulVec (1 : S → ℝ) π

lemma reset_apply (π : S → ℝ) (ε : ℝ) (K : Matrix S S ℝ) (i k : S) :
    reset π ε K i k = ε * K i k + (1-ε)*π k := by
  simp [reset,Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
lemma reset_mulVec (π : S → ℝ) (ε : ℝ) (K : Matrix S S ℝ) (v : S → ℝ) :
    reset π ε K *ᵥ v = ε • (K *ᵥ v) + ((1-ε)*(π ⬝ᵥ v)) • (1 : S → ℝ) := by
  rw [reset,add_mulVec,smul_mulVec_assoc,smul_mulVec_assoc]
  funext i
  simp [mulVec,vecMulVec_apply,dotProduct]
lemma reset_stoch (π : S → ℝ) (hπ : ∑ i,π i=1) (ε : ℝ) (K : Matrix S S ℝ) (hK : K *ᵥ (1 : S → ℝ) = 1) :
    reset π ε K *ᵥ (1 : S → ℝ) = 1 := by
  rw [reset_mulVec,hK,dotProduct_one,hπ]
  funext i; simp
lemma reset_stationary (π : S → ℝ) (hπ : ∑ i,π i=1) (ε : ℝ) (K : Matrix S S ℝ) (hK : π ᵥ* K = π) :
    π ᵥ* reset π ε K = π := by
  funext k
  calc
    _ = ε * (π ᵥ* K) k + (1-ε)*π k*(∑ i,π i) := by
      simp only [vecMul,dotProduct,reset_apply,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    _ = π k := by rw [hK,hπ]; ring
lemma reset_positive (π : S → ℝ) (hp : ∀ i,0<π i) (ε : ℝ) (he : 0<ε) (he1 : ε<1)
    (K : Matrix S S ℝ) (hK : ∀ i k,0≤K i k) : ∀ i k,0<reset π ε K i k := by
  intro i k; rw [reset_apply]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt he) (hK i k)) (mul_pos (sub_pos.mpr he1) (hp k))
lemma reset_unit (π : S → ℝ) (hs : ∑ i,π i=1) (ε : ℝ) (he : ε≠0) (K : Matrix S S ℝ)
    (hK : π ᵥ* K = π) (hu : IsUnit K) : IsUnit (reset π ε K) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let w := u-v
  have hz : reset π ε K *ᵥ w = 0 := by rw [show w=u-v from rfl,mulVec_sub,huv,sub_self]
  have hd : π ⬝ᵥ w = 0 := by
    have h := congrArg (fun x : S → ℝ => π ⬝ᵥ x) hz
    change π ⬝ᵥ (reset π ε K *ᵥ w) = π ⬝ᵥ 0 at h
    rw [dotProduct_mulVec,reset_stationary π hs ε K hK,dotProduct_zero] at h
    exact h
  rw [reset_mulVec,hd,mul_zero,zero_smul,add_zero] at hz
  have hk0 : K *ᵥ w = 0 := by
    funext i
    have h := congrFun hz i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left he
  have hw : w = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hu (by rw [hk0,mulVec_zero])
  exact sub_eq_zero.mp hw
lemma weighted_DB_iff (π : S → ℝ) (K : Matrix S S ℝ) :
    diagonal π * K = Kᵀ * diagonal π ↔ ∀ i k,π i*K i k = π k*K k i := by
  constructor
  · intro h i k
    have hh := congrArg (fun M : Matrix S S ℝ => M i k) h
    simpa [mul_comm] using hh
  · intro h; apply Matrix.ext; intro i k
    simpa [mul_comm] using h i k
lemma reset_DB_iff (π : S → ℝ) (ε : ℝ) (he : ε ≠ 0) (K : Matrix S S ℝ) :
    diagonal π * reset π ε K = (reset π ε K)ᵀ * diagonal π ↔ diagonal π * K = Kᵀ * diagonal π := by
  rw [weighted_DB_iff,weighted_DB_iff]
  constructor
  · intro h i k
    have hh := h i k
    rw [reset_apply,reset_apply] at hh
    have hh' : ε*(π i*K i k-π k*K k i)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left he)
  · intro h i k; rw [reset_apply,reset_apply]; nlinarith [congrArg (fun z : ℝ => ε*z) (h i k)]
lemma reset_spd (π : S → ℝ) (ε : ℝ) (he : 0<ε) (he1 : ε<1) (Q : Matrix S S ℝ)
    (hQ : ∀ v : S → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (diagonal π * Q) *ᵥ v) :
    ∀ v : S → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (diagonal π * reset π ε Q) *ᵥ v := by
  intro v hv
  rw [← mulVec_mulVec,reset_mulVec,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,dotProduct_smul]
  have h1 : (diagonal π *ᵥ (1 : S → ℝ)) = π := by funext i; simp [mulVec_diagonal]
  rw [h1, dotProduct_comm v π, mulVec_mulVec]
  have hpos := hQ v hv
  have hsq : 0 ≤ ((1-ε)*(π ⬝ᵥ v))*(π ⬝ᵥ v) := by
    rw [mul_assoc]; exact mul_nonneg (le_of_lt (sub_pos.mpr he1)) (mul_self_nonneg _)
  exact add_pos_of_pos_of_nonneg (mul_pos he hpos) hsq

-- The prefix can be evaluated with the original K, and the suffix with the reset K.
def wordFrom (K : Matrix S S ℝ) (E : A → S → ℝ) : List A → (S → ℝ) → S → ℝ
  | [],v => v
  | a::w,v => diagonal (E a) *ᵥ (K *ᵥ wordFrom K E w v)
lemma wordFrom_one (K : Matrix S S ℝ) (E : A → S → ℝ) (w : List A) : wordFrom K E w 1 = wordVec K E w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wordFrom,wordVec,ih]
lemma wordFrom_append (K : Matrix S S ℝ) (E : A → S → ℝ) (u w : List A) (v : S → ℝ) :
    wordFrom K E (u++w) v = wordFrom K E u (wordFrom K E w v) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [wordFrom,ih]
lemma wordFrom_lin (K : Matrix S S ℝ) (E : A → S → ℝ) (u : List A) (α β : ℝ) (v w : S → ℝ) :
    wordFrom K E u (α • v + β • w) = α • wordFrom K E u v + β • wordFrom K E u w := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [wordFrom,ih,mulVec_add,mulVec_smul]

def mixedLaw (π : S → ℝ) (ε : ℝ) (K : Matrix S S ℝ) (E : A → S → ℝ) (u w : List A) : ℝ :=
  π ⬝ᵥ wordFrom K E u (wordVec (reset π ε K) E w)
lemma mixed_empty (π : S → ℝ) (ε : ℝ) (K : Matrix S S ℝ) (E : A → S → ℝ) (u : List A) :
    mixedLaw π ε K E u [] = law π K E u := by simp [mixedLaw,wordVec,wordFrom_one,law]
lemma mixed_nil_prefix (π : S → ℝ) (ε : ℝ) (K : Matrix S S ℝ) (E : A → S → ℝ) (w : List A) :
    mixedLaw π ε K E [] w = law π (reset π ε K) E w := rfl
lemma mixed_single (π : S → ℝ) (hπ : ∑ i,π i=1) (ε : ℝ) (K : Matrix S S ℝ) (hK : K *ᵥ (1 : S → ℝ)=1)
    (E : A → S → ℝ) (u : List A) (a : A) : mixedLaw π ε K E u [a] = law π K E (u++[a]) := by
  simp only [mixedLaw,law,← wordFrom_one,wordFrom_append,wordFrom,reset_stoch π hπ ε K hK,hK]
lemma mixed_cons (π : S → ℝ) (ε : ℝ) (K : Matrix S S ℝ) (hK : K *ᵥ (1 : S → ℝ)=1)
    (E : A → S → ℝ) (u : List A) (a : A) (w : List A) :
    mixedLaw π ε K E u (a::w) = ε * mixedLaw π ε K E (u++[a]) w +
      ((1-ε) * mixedLaw π ε K E [] w) * law π K E (u++[a]) := by
  simp only [mixedLaw,law,← wordFrom_one,wordFrom_append,wordFrom,reset_mulVec,mulVec_add,mulVec_smul,wordFrom_lin,dotProduct_add,dotProduct_smul,hK,smul_eq_mul]

-- This identity is stronger than first-witness preservation: it also covers mixed base/reset prefixes.
theorem reset_mixed_diff (π : S → ℝ) (hπ : ∑ i,π i=1) (ε : ℝ) (P Q : Matrix S S ℝ)
    (hP : P *ᵥ (1 : S → ℝ)=1) (hQ : Q *ᵥ (1 : S → ℝ)=1) (E : A → S → ℝ) (L : ℕ)
    (hshort : ∀ w : List A, w.length<L → law π P E w=law π Q E w) :
    ∀ u w : List A, u.length+w.length≤L →
      mixedLaw π ε P E u w - mixedLaw π ε Q E u w =
        ε^(w.length-1) * (law π P E (u++w)-law π Q E (u++w)) := by
  intro u w
  induction w generalizing u with
  | nil => simp [mixed_empty]
  | cons a w ih =>
    intro hlen
    by_cases hw : w=[]
    · subst w; simp [mixed_single π hπ ε P hP,mixed_single π hπ ε Q hQ]
    · have hwl : 0<w.length := List.length_pos_iff.mpr hw
      have hplen : (u++[a]).length+w.length≤L := by simp at *; omega
      have hpre : (u++[a]).length<L := by omega
      have htail : w.length<L := by simp at hlen; omega
      have hsuf := ih [] (by simpa using htail.le)
      simp only [List.nil_append] at hsuf
      rw [hshort w htail,sub_self,mul_zero] at hsuf
      have hse := sub_eq_zero.mp hsuf
      have hpref := hshort (u++[a]) hpre
      rw [mixed_cons π ε P hP E,mixed_cons π ε Q hQ E,hse,hpref]
      have hterm := ih (u++[a]) hplen
      have hword : (u++[a])++w = u++a::w := by simp
      rw [hword] at hterm
      have hpow : ε^((a::w).length-1) = ε*ε^(w.length-1) := by
        simp only [List.length_cons,Nat.add_sub_cancel]
        have hh : w.length=(w.length-1)+1 := by omega
        conv_lhs => rw [hh,pow_succ]
        ring
      rw [hpow]
      calc
        _ = ε*(mixedLaw π ε P E (u++[a]) w - mixedLaw π ε Q E (u++[a]) w) := by ring
        _ = _ := by rw [hterm]; ring

theorem reset_sharp (π : S → ℝ) (hπ : ∑ i,π i=1) (ε : ℝ) (he : ε≠0) (P Q : Matrix S S ℝ)
    (hP : P *ᵥ (1 : S → ℝ)=1) (hQ : Q *ᵥ (1 : S → ℝ)=1) (E : A → S → ℝ) (L : ℕ)
    (h : SharpAt π P Q E L) : SharpAt π (reset π ε P) (reset π ε Q) E L := by
  have hd (w : List A) (hw : w.length≤L) := reset_mixed_diff π hπ ε P Q hP hQ E L h.1 [] w (by simpa using hw)
  constructor
  · intro w hw; have hh := hd w hw.le
    simp only [mixed_nil_prefix,List.nil_append,h.1 w hw,sub_self,mul_zero] at hh
    exact sub_eq_zero.mp hh
  · obtain ⟨w,hw,hne⟩ := h.2
    refine ⟨w,hw,?_⟩
    have hh := hd w hw.le
    simp only [mixed_nil_prefix,List.nil_append] at hh
    intro hEq; rw [hEq,sub_self] at hh
    exact mul_ne_zero (pow_ne_zero _ he) (sub_ne_zero.mpr hne) hh.symm
end Reset


section Channel
variable {S A B : Type*} [Fintype S] [DecidableEq S]

def vecLaw (π : S → ℝ) (K : Matrix S S ℝ) (w : List (S → ℝ)) : ℝ := law π K id w
lemma law_map_vec (π : S → ℝ) (K : Matrix S S ℝ) (E : A → S → ℝ) (w : List A) :
    law π K E w = vecLaw π K (w.map E) := by
  have h : wordVec K E w = wordVec K id (w.map E) := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [wordVec,ih]
  rw [law,vecLaw,law,h]
lemma vecLaw_slot_add (π : S → ℝ) (K : Matrix S S ℝ) (u w : List (S → ℝ)) (x y : S → ℝ) :
    vecLaw π K (u++(x+y)::w) = vecLaw π K (u++x::w)+vecLaw π K (u++y::w) := by
  simp only [vecLaw,law,← wordFrom_one,wordFrom_append,wordFrom,id_eq]
  have hd : diagonal (x+y) = diagonal x+diagonal y := by rw [diagonal_add]; rfl
  rw [hd,add_mulVec]
  have h := wordFrom_lin K id u 1 1 (diagonal x *ᵥ K *ᵥ wordFrom K id w 1) (diagonal y *ᵥ K *ᵥ wordFrom K id w 1)
  simp only [one_smul] at h
  rw [h,dotProduct_add]
lemma vecLaw_slot_smul (π : S → ℝ) (K : Matrix S S ℝ) (u w : List (S → ℝ)) (a : ℝ) (x : S → ℝ) :
    vecLaw π K (u++(a • x)::w) = a * vecLaw π K (u++x::w) := by
  simp only [vecLaw,law,← wordFrom_one,wordFrom_append,wordFrom,id_eq]
  have hd : diagonal (a • x) = a • diagonal x := by rw [diagonal_smul]
  rw [hd,smul_mulVec_assoc]
  have h := wordFrom_lin K id u a 0 (diagonal x *ᵥ K *ᵥ wordFrom K id w 1) (0 : S → ℝ)
  simp only [zero_smul,add_zero] at h
  rw [h,dotProduct_smul,smul_eq_mul]
lemma vecLaw_slot_zero (π : S → ℝ) (K : Matrix S S ℝ) (u w : List (S → ℝ)) :
    vecLaw π K (u++(0 : S → ℝ)::w) = 0 := by
  simpa only [zero_smul,zero_mul] using vecLaw_slot_smul π K u w 0 (0 : S → ℝ)

-- Multilinear word equality depends only on the column span of the emissions.
theorem span_preserves_word_eq (π : S → ℝ) (P Q : Matrix S S ℝ) (E : A → S → ℝ) (F : B → S → ℝ)
    (hspan : ∀ b, F b ∈ Submodule.span ℝ (Set.range E)) (L : ℕ)
    (h : ∀ w : List A, w.length=L → law π P E w=law π Q E w) :
    ∀ w : List B, w.length=L → law π P F w=law π Q F w := by
  have hh : ∀ w : List (S → ℝ), ∀ u : List A, u.length+w.length=L →
      (∀ x ∈ w, x ∈ Submodule.span ℝ (Set.range E)) →
      vecLaw π P (u.map E++w)=vecLaw π Q (u.map E++w) := by
    intro w
    induction w with
    | nil =>
      intro u hu _
      simpa [← law_map_vec] using h u (by simpa using hu)
    | cons x w ih =>
      intro u hu hx
      have htail : ∀ y ∈ w, y ∈ Submodule.span ℝ (Set.range E) := fun y hy => hx y (by simp [hy])
      have hxmem := hx x (by simp)
      clear hx
      induction hxmem using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,rfl⟩ := hx
        have he := ih (u++[a]) (by simp at hu ⊢; omega) htail
        simpa [List.map_append,List.append_assoc] using he
      | zero => rw [vecLaw_slot_zero,vecLaw_slot_zero]
      | add x y _ _ hx hy => rw [vecLaw_slot_add,vecLaw_slot_add,hx (by simpa using hu),hy (by simpa using hu)]
      | smul a x _ hx => rw [vecLaw_slot_smul,vecLaw_slot_smul,hx (by simpa using hu)]
  intro w hw
  rw [law_map_vec,law_map_vec]
  simpa using hh (w.map F) [] (by simpa using hw) (by intro x hx; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx; exact hspan b)

variable [Fintype A] [Nonempty A]

def channel (E : A → S → ℝ) (t : ℝ) (a : A) : S → ℝ :=
  (1-t) • E a + (t/(Fintype.card A : ℝ)) • (1 : S → ℝ)
lemma channel_sum (E : A → S → ℝ) (hE : ∀ s, ∑ a,E a s=1) (t : ℝ) : ∀ s, ∑ a,channel E t a s=1 := by
  intro s
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  simp only [channel,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,Finset.sum_add_distrib,← Finset.mul_sum,hE,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
lemma one_mem_sensor_span (E : A → S → ℝ) (hE : ∀ s, ∑ a,E a s=1) : (1 : S → ℝ) ∈ Submodule.span ℝ (Set.range E) := by
  have he : (∑ a,E a) = (1 : S → ℝ) := by funext s; simpa [Finset.sum_apply] using hE s
  rw [← he]
  apply Submodule.sum_mem
  intro a _; exact Submodule.subset_span ⟨a,rfl⟩
lemma channel_span (E : A → S → ℝ) (hE : ∀ s, ∑ a,E a s=1) (t : ℝ) (ht : t≠1) :
    Submodule.span ℝ (Set.range (channel E t)) = Submodule.span ℝ (Set.range E) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)) (Submodule.smul_mem _ _ (one_mem_sensor_span E hE))
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have he : E a = (1-t)⁻¹ • (channel E t a - (t/(Fintype.card A : ℝ)) • (1 : S → ℝ)) := by
      funext s
      simp only [channel,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Pi.one_apply,mul_one,add_sub_cancel_right]
      rw [← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr ht.symm),one_mul]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨a,rfl⟩) (Submodule.smul_mem _ _ (one_mem_sensor_span (channel E t) (channel_sum E hE t))))
lemma channel_sensorOK (E : A → S → ℝ) (hn : ∀ a s,0≤E a s) (hs : ∀ s,∑ a,E a s=1)
    (hi : Function.Injective (fun s a => E a s)) (r : ℕ) (hr : Module.finrank ℝ (Submodule.span ℝ (Set.range E))=r)
    (t : ℝ) (ht0 : 0<t) (ht1 : t<1) : SensorOK (channel E t) r := by
  refine ⟨?_,channel_sum E hs t,?_,?_⟩
  · intro a s
    have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
    change 0 < (1-t)*E a s+t/(Fintype.card A : ℝ)*1
    exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt (sub_pos.mpr ht1)) (hn a s)) (mul_pos (div_pos ht0 hc) zero_lt_one)
  · intro s u h; apply hi; funext a
    have he := congrFun h a
    change (1-t)*E a s+t/(Fintype.card A : ℝ)*1=(1-t)*E a u+t/(Fintype.card A : ℝ)*1 at he
    exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht1)) (add_right_cancel he)
  · rw [channel_span E hs t (ne_of_lt ht1)]; exact hr

theorem channel_sharp (π : S → ℝ) (P Q : Matrix S S ℝ) (E : A → S → ℝ) (hs : ∀ s, ∑ a,E a s=1)
    (t : ℝ) (ht : t≠1) (L : ℕ) (h : SharpAt π P Q E L) : SharpAt π P Q (channel E t) L := by
  have hs' := channel_span E hs t ht
  have hnew (a : A) : channel E t a ∈ Submodule.span ℝ (Set.range E) := by rw [← hs']; exact Submodule.subset_span ⟨a,rfl⟩
  have hold (a : A) : E a ∈ Submodule.span ℝ (Set.range (channel E t)) := by rw [hs']; exact Submodule.subset_span ⟨a,rfl⟩
  constructor
  · intro w hw
    exact span_preserves_word_eq π P Q E (channel E t) hnew w.length (fun u hu => h.1 u (by omega)) w rfl
  · by_contra! hnone
    obtain ⟨w,hw,hne⟩ := h.2
    exact hne (span_preserves_word_eq π P Q (channel E t) E hold L hnone w hw)
end Channel


section Padding
variable {S A : Type*} [Fintype S] [DecidableEq S]

def padK (s : ℕ) (K : Matrix S S ℝ) : Matrix (S ⊕ Fin s) (S ⊕ Fin s) ℝ := fromBlocks K 0 0 1

def padPi (s : ℕ) (α : ℝ) (π : S → ℝ) : S ⊕ Fin s → ℝ := Sum.elim (α • π) (fun _ => α)

def padE (s : ℕ) (E : A → S → ℝ) : A ⊕ Fin s → S ⊕ Fin s → ℝ
  | Sum.inl a => Sum.elim (E a) 0
  | Sum.inr k => Sum.elim 0 (Pi.single k 1)

lemma padK_stoch (s : ℕ) (K : Matrix S S ℝ) (hK : K *ᵥ (1 : S → ℝ)=1) : padK s K *ᵥ (1 : S ⊕ Fin s → ℝ)=1 := by
  rw [padK,fromBlocks_mulVec]; funext i; cases i <;> simp [Function.comp_def,hK]
  exact congrFun hK _
lemma padK_stationary (s : ℕ) (α : ℝ) (π : S → ℝ) (K : Matrix S S ℝ) (hK : π ᵥ* K=π) : padPi s α π ᵥ* padK s K=padPi s α π := by
  rw [padK,vecMul_fromBlocks]; funext i; cases i <;> simp [padPi,Function.comp_def,vecMul_smul,hK]
  change ((α • π) ᵥ* K) _ = (α • π) _
  rw [vecMul_smul,hK]
lemma padK_unit (s : ℕ) (K : Matrix S S ℝ) (hK : IsUnit K) : IsUnit (padK s K) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  rw [padK,fromBlocks_mulVec,fromBlocks_mulVec] at h
  simp only [zero_mulVec,add_zero,zero_add,one_mulVec] at h
  have ha : K *ᵥ (u ∘ Sum.inl) = K *ᵥ (v ∘ Sum.inl) := by funext i; exact congrFun h (Sum.inl i)
  have ha' := Matrix.mulVec_injective_iff_isUnit.mpr hK ha
  funext i; cases i with
  | inl i => exact congrFun ha' i
  | inr i => exact congrFun h (Sum.inr i)
lemma padK_nonneg (s : ℕ) (K : Matrix S S ℝ) (hK : ∀ i k,0≤K i k) : ∀ i k,0≤padK s K i k := by
  intro i k; cases i <;> cases k <;> simp [padK,hK,Matrix.one_apply]; split_ifs <;> norm_num
lemma padPi_pos (s : ℕ) (α : ℝ) (ha : 0<α) (π : S → ℝ) (hp : ∀ i,0<π i) : ∀ i,0<padPi s α π i := by
  intro i; cases i <;> simp [padPi,ha,hp,mul_pos]
lemma padPi_sum (s : ℕ) (π : S → ℝ) (hp : ∑ i,π i=1) : ∑ i,padPi s (1/((s:ℝ)+1)) π i=1 := by
  have hn : (s:ℝ)+1 ≠ 0 := by positivity
  simp [padPi,Fintype.sum_sum_type,← Finset.mul_sum,hp]
  field_simp
  ring
lemma padK_DB_iff (s : ℕ) (α : ℝ) (ha : α≠0) (π : S → ℝ) (K : Matrix S S ℝ) :
    diagonal (padPi s α π) * padK s K = (padK s K)ᵀ * diagonal (padPi s α π) ↔ diagonal π * K = Kᵀ * diagonal π := by
  rw [weighted_DB_iff,weighted_DB_iff]
  constructor
  · intro h i k
    have hh := h (Sum.inl i) (Sum.inl k)
    change (α*π i)*K i k=(α*π k)*K k i at hh
    apply mul_left_cancel₀ ha
    nlinarith [hh]
  · intro h i k
    cases i <;> cases k <;> simp [padK,padPi,Matrix.one_apply]
    · rename_i i k; nlinarith [congrArg (fun z : ℝ => α*z) (h i k)]
    · rename_i i k; by_cases he : i=k
      · subst k; simp
      · simp [he,Ne.symm he]
lemma padK_spd (s : ℕ) (α : ℝ) (ha : 0<α) (π : S → ℝ) (K : Matrix S S ℝ)
    (hK : ∀ v : S → ℝ,v≠0 → 0<v ⬝ᵥ (diagonal π*K) *ᵥ v) :
    ∀ v : S ⊕ Fin s → ℝ,v≠0 → 0<v ⬝ᵥ (diagonal (padPi s α π)*padK s K) *ᵥ v := by
  intro v hv
  let u : S → ℝ := v ∘ Sum.inl
  let w : Fin s → ℝ := v ∘ Sum.inr
  have hform : v ⬝ᵥ (diagonal (padPi s α π)*padK s K) *ᵥ v =
      α*(u ⬝ᵥ (diagonal π*K) *ᵥ u)+α*(w ⬝ᵥ w) := by
    rw [← mulVec_mulVec,padK,fromBlocks_mulVec]
    simp only [zero_mulVec,add_zero,zero_add,one_mulVec]
    simp only [dotProduct,mulVec_diagonal,padPi,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    simp only [← mulVec_mulVec,dotProduct,mulVec_diagonal,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; simp [u]; ring
    · apply Finset.sum_congr rfl; intro i _; simp [w]; ring
  rw [hform]
  have hwn : 0≤w ⬝ᵥ w := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  by_cases hu : u=0
  · have hw : w≠0 := by
      intro he; apply hv; funext i; cases i with
      | inl i => exact congrFun hu i
      | inr i => exact congrFun he i
    have hpos : 0<w ⬝ᵥ w := by
      obtain ⟨i,hi⟩ : ∃ i,w i≠0 := by by_contra! h; apply hw; funext i; exact h i
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
    rw [hu,zero_dotProduct,mul_zero,zero_add]; exact mul_pos ha hpos
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hK u hu)) (mul_nonneg ha.le hwn)

lemma padE_nonneg (s : ℕ) (E : A → S → ℝ) (hE : ∀ a i,0≤E a i) : ∀ a i,0≤padE s E a i := by
  intro a i; cases a <;> cases i <;> simp [padE,hE,Pi.single_apply]; split_ifs <;> norm_num
lemma padE_sum [Fintype A] (s : ℕ) (E : A → S → ℝ) (hE : ∀ i,∑ a,E a i=1) : ∀ i,∑ a,padE s E a i=1 := by
  intro i; cases i <;> simp [Fintype.sum_sum_type,padE,hE,Pi.single_apply]
lemma padE_injective (s : ℕ) (E : A → S → ℝ) (hE : Function.Injective (fun i a => E a i)) :
    Function.Injective (fun i a => padE s E a i) := by
  intro i k h; cases i with
  | inl i => cases k with
    | inl k => congr 1; apply hE; funext a; exact congrFun h (Sum.inl a)
    | inr k => have hh := congrFun h (Sum.inr k); simp [padE] at hh
  | inr i => cases k with
    | inl k => have hh := congrFun h (Sum.inr i); simp [padE] at hh
    | inr k =>
      by_cases he : i=k
      · subst k; rfl
      · have hh := congrFun h (Sum.inr i); simp [padE,Pi.single_eq_of_ne (Ne.symm he)] at hh
lemma padE_independent [Fintype A] (s : ℕ) (E : A → S → ℝ) (hE : LinearIndependent ℝ E) : LinearIndependent ℝ (padE s E) := by
  rw [Fintype.linearIndependent_iff] at hE ⊢
  intro g hg a
  have ha : (∑ b : A,g (Sum.inl b) • E b)=0 := by
    funext i
    have hh := congrFun hg (Sum.inl i)
    simpa [Finset.sum_apply,Fintype.sum_sum_type,padE] using hh
  cases a with
  | inl a => exact hE (fun b => g (Sum.inl b)) ha a
  | inr k =>
    have hh := congrFun hg (Sum.inr k)
    simp [Finset.sum_apply,Fintype.sum_sum_type,padE,Pi.single_apply,mul_ite] at hh
    exact hh

-- Project all-active words; any singleton letter makes the active-block contribution zero.
def activeLetters {s : ℕ} : List (A ⊕ Fin s) → Option (List A)
  | [] => some []
  | Sum.inl a::w => (activeLetters w).map (a::·)
  | Sum.inr _::_ => none
lemma activeLetters_length {s : ℕ} (w : List (A ⊕ Fin s)) (u : List A) (h : activeLetters w=some u) : w.length=u.length := by
  induction w generalizing u with
  | nil => simp [activeLetters] at h; subst u; rfl
  | cons a w ih =>
    cases a with
    | inr a => simp [activeLetters] at h
    | inl a =>
      cases he : activeLetters w with
      | none => simp [activeLetters,he] at h
      | some v => simp [activeLetters,he] at h; subst u; simp [ih v he]
lemma activeLetters_map {s : ℕ} (w : List A) : activeLetters (w.map (Sum.inl : A → A ⊕ Fin s))=some w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [activeLetters,ih]
lemma pad_word_active (s : ℕ) (K : Matrix S S ℝ) (E : A → S → ℝ) (w : List (A ⊕ Fin s)) :
    wordVec (padK s K) (padE s E) w ∘ Sum.inl = match activeLetters w with | some u => wordVec K E u | none => 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext i
    cases a with
    | inr a => simp only [wordVec,Function.comp_apply,mulVec_diagonal,padE,Sum.elim_inl,Pi.zero_apply,zero_mul,activeLetters]
    | inl a =>
      simp only [wordVec,Function.comp_apply,mulVec_diagonal,padE,Sum.elim_inl,padK,fromBlocks_mulVec,zero_mulVec,add_zero,zero_add,one_mulVec]
      change E a i * (K *ᵥ (wordVec (padK s K) (padE s E) w ∘ Sum.inl)) i = _
      rw [ih]
      cases h : activeLetters w with
      | none => simp only [activeLetters,h,mulVec_zero,Pi.zero_apply,mul_zero]; rfl
      | some u =>
        simp only [activeLetters,h]
        change E a i * (K *ᵥ wordVec K E u) i = wordVec K E (a::u) i
        rw [wordVec,mulVec_diagonal]
lemma pad_word_single_eq (s : ℕ) (P Q : Matrix S S ℝ) (E : A → S → ℝ) (w : List (A ⊕ Fin s)) :
    wordVec (padK s P) (padE s E) w ∘ Sum.inr = wordVec (padK s Q) (padE s E) w ∘ Sum.inr := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext i
    simp only [wordVec,Function.comp_apply,mulVec_diagonal,padK,fromBlocks_mulVec,zero_mulVec,add_zero,zero_add,one_mulVec,Sum.elim_inr]
    change padE s E a (Sum.inr i) * (wordVec (padK s P) (padE s E) w ∘ Sum.inr) i = _
    rw [ih]; rfl
lemma pad_law_diff (s : ℕ) (α : ℝ) (π : S → ℝ) (P Q : Matrix S S ℝ) (E : A → S → ℝ) (w : List (A ⊕ Fin s)) :
    law (padPi s α π) (padK s P) (padE s E) w - law (padPi s α π) (padK s Q) (padE s E) w =
    match activeLetters w with | some u => α*(law π P E u-law π Q E u) | none => 0 := by
  have hh (K : Matrix S S ℝ) : law (padPi s α π) (padK s K) (padE s E) w =
      α*(π ⬝ᵥ (wordVec (padK s K) (padE s E) w ∘ Sum.inl)) +
      α*((1 : Fin s → ℝ) ⬝ᵥ (wordVec (padK s K) (padE s E) w ∘ Sum.inr)) := by
    simp only [law,dotProduct,Fintype.sum_sum_type,padPi,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,Pi.one_apply,one_mul,Function.comp_apply,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  rw [hh P,hh Q,pad_word_single_eq s P Q E w,pad_word_active,pad_word_active]
  cases h : activeLetters w <;> simp [law,h] <;> ring

theorem padding_sharp (s : ℕ) (α : ℝ) (ha : α≠0) (π : S → ℝ) (P Q : Matrix S S ℝ) (E : A → S → ℝ) (L : ℕ)
    (h : SharpAt π P Q E L) : SharpAt (padPi s α π) (padK s P) (padK s Q) (padE s E) L := by
  constructor
  · intro w hw
    apply sub_eq_zero.mp
    rw [pad_law_diff]
    cases hh : activeLetters w with
    | none => rfl
    | some u =>
      have hlen := activeLetters_length w u hh
      change α*(law π P E u-law π Q E u)=0
      rw [h.1 u (by omega),sub_self,mul_zero]
  · obtain ⟨w,hw,hne⟩ := h.2
    refine ⟨w.map Sum.inl,by simpa using hw,?_⟩
    intro he
    have hh := pad_law_diff s α π P Q E (w.map Sum.inl)
    rw [he,sub_self,activeLetters_map] at hh
    exact mul_ne_zero ha (sub_ne_zero.mpr hne) hh.symm
end Padding


-- Real finite-state rank padding, reset, and invertible positive output channel.
theorem padded_binary_sharpness {j : ℕ} (hj : 0<j) (s : ℕ) (π x : Vec j)
    (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (hx0 : ∀ i,0<x i) (hx1 : ∀ i,x i<1) (hx : Function.Injective x) :
    ∃ (π' : Mode j ⊕ Fin s → ℝ) (P Q : Matrix (Mode j ⊕ Fin s) (Mode j ⊕ Fin s) ℝ)
      (E : Bool ⊕ Fin s → Mode j ⊕ Fin s → ℝ),
      (∀ i,0<π' i) ∧ (∑ i,π' i=1) ∧ SensorOK E (s+2) ∧ ModelOK π' P Q ∧ SharpAt π' P Q E (2*j+1) := by
  obtain ⟨hE,P,Q,hModel,hSharp⟩ := binary_sharpness hj π x hp hs hx0 hx1 hx
  rcases hModel with ⟨hpos,hP,hQ,hPst,hQst,hPu,hQu,hPdb,hQdb,hQspd⟩
  let α : ℝ := 1/((s:ℝ)+1)
  let π' := padPi s α π
  let P' := padK s P
  let Q' := padK s Q
  let E' := padE s (binaryE x)
  let ε : ℝ := 1/2
  let t : ℝ := 1/2
  have ha : 0<α := by dsimp [α]; positivity
  have hπ' : ∑ i,π' i=1 := padPi_sum s π hs
  have hp' : ∀ i,0<π' i := padPi_pos s α ha π hp
  have hpK : P' *ᵥ 1=1 := padK_stoch s P hP
  have hqK : Q' *ᵥ 1=1 := padK_stoch s Q hQ
  have hpSt : π' ᵥ* P'=π' := padK_stationary s α π P hPst
  have hqSt : π' ᵥ* Q'=π' := padK_stationary s α π Q hQst
  have hpU : IsUnit P' := padK_unit s P hPu
  have hqU : IsUnit Q' := padK_unit s Q hQu
  have hE'ind : LinearIndependent ℝ E' := padE_independent s (binaryE x) (binaryE_independent x hx)
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range E'))=s+2 := by
    rw [finrank_span_eq_card hE'ind]; simp [Fintype.card_sum]; omega
  have hs' : ∀ i,∑ a,E' a i=1 := padE_sum s (binaryE x) hE.2.1
  have hinj' : Function.Injective (fun i a => E' a i) := padE_injective s (binaryE x) hE.2.2.1
  have hsharpPad : SharpAt π' P' Q' E' (2*j+1) := padding_sharp s α ha.ne' π P Q (binaryE x) _ hSharp
  have hε : 0<ε := by norm_num [ε]
  have hε1 : ε<1 := by norm_num [ε]
  have ht : 0<t := by norm_num [t]
  have ht1 : t<1 := by norm_num [t]
  have hsharpReset := reset_sharp π' hπ' ε hε.ne' P' Q' hpK hqK E' _ hsharpPad
  refine ⟨π',reset π' ε P',reset π' ε Q',channel E' t,hp',hπ',
    channel_sensorOK E' (padE_nonneg s _ (fun a i => (hE.1 a i).le)) hs' hinj' _ hrank t ht ht1,
    ⟨?_,reset_stoch π' hπ' ε P' hpK,reset_stoch π' hπ' ε Q' hqK,
    reset_stationary π' hπ' ε P' hpSt,reset_stationary π' hπ' ε Q' hqSt,
    reset_unit π' hπ' ε hε.ne' P' hpSt hpU,reset_unit π' hπ' ε hε.ne' Q' hqSt hqU,?_,?_,?_⟩,
    channel_sharp π' _ _ E' hs' t (ne_of_lt ht1) _ hsharpReset⟩
  · intro i k
    exact ⟨reset_positive π' hp' ε hε hε1 P' (padK_nonneg s P (fun i k => (hpos i k).1.le)) i k,
      reset_positive π' hp' ε hε hε1 Q' (padK_nonneg s Q (fun i k => (hpos i k).2.le)) i k⟩
  · intro he
    exact hPdb ((padK_DB_iff s α ha.ne' π P).mp ((reset_DB_iff π' ε hε.ne' P').mp he))
  · exact (reset_DB_iff π' ε hε.ne' Q').mpr ((padK_DB_iff s α ha.ne' π Q).mpr hQdb)
  · exact reset_spd π' ε hε hε1 Q' (padK_spd s α ha π Q hQspd)

-- The type has exactly n states and exactly r letters; the emission column span has dimension r.
theorem all_rank_discrete_sharpness (n r : ℕ) (hn : 3≤n) (hr : 2≤r) (hrn : r<n) :
    Fintype.card (Mode (n-r) ⊕ Fin (r-2))=n ∧ Fintype.card (Bool ⊕ Fin (r-2))=r ∧
    ∃ (π : Mode (n-r) ⊕ Fin (r-2) → ℝ)
      (P Q : Matrix (Mode (n-r) ⊕ Fin (r-2)) (Mode (n-r) ⊕ Fin (r-2)) ℝ)
      (E : Bool ⊕ Fin (r-2) → Mode (n-r) ⊕ Fin (r-2) → ℝ),
      (∀ i,0<π i) ∧ (∑ i,π i=1) ∧ SensorOK E r ∧ ModelOK π P Q ∧ SharpAt π P Q E (2*(n-r)+1) := by
  let j := n-r
  let s := r-2
  have hj : 0<j := by dsimp [j]; omega
  have hs2 : s+2=r := by dsimp [s]; omega
  let π : Vec j := fun _ => 1/((j:ℝ)+2)
  let x : Vec j := fun i => ((i.val:ℝ)+1)/((j:ℝ)+3)
  have hp : ∀ i,0<π i := by intro i; dsimp [π]; positivity
  have hs : ∑ i,π i=1 := by
    simp [π,Fintype.card_fin,Mode,nsmul_eq_mul]
    field_simp
  have hx0 : ∀ i,0<x i := by intro i; dsimp [x]; positivity
  have hx1 : ∀ i,x i<1 := by
    intro i; dsimp [x]
    apply (div_lt_one (by positivity : 0<(j:ℝ)+3)).2
    have hi : (i.val:ℝ)<(j:ℝ)+2 := by exact_mod_cast i.isLt
    linarith
  have hx : Function.Injective x := by
    intro i k he
    change ((i.val:ℝ)+1)/((j:ℝ)+3)=((k.val:ℝ)+1)/((j:ℝ)+3) at he
    have hd : (j:ℝ)+3≠0 := by positivity
    have he' : (i.val:ℝ)+1=(k.val:ℝ)+1 := (div_left_inj' hd).mp he
    apply Fin.ext
    exact_mod_cast (add_right_cancel he')
  obtain ⟨π',P,Q,E,hp',hs',hE,hM,hS⟩ := padded_binary_sharpness hj s π x hp hs hx0 hx1 hx
  refine ⟨?_,?_,π',P,Q,E,hp',hs',?_,hM,hS⟩
  · simp [Fintype.card_sum,Mode]; omega
  · simp [Fintype.card_sum]; omega
  · simpa [hs2] using hE


-- Part II continuous-time candidate: algebra only, not an exponential assertion.
def modeCenter (j : ℕ) : Mat j := jumpM 1 0 - jumpM 0 0
def modeRot (j : ℕ) : Mat j := jumpM 1 1 - jumpM 1 0
def modePlane (j : ℕ) : Mat j := diagonal (fun i => if i=low j ∨ i=high j then 1 else 0)
def modeG (j : ℕ) (a c θ : ℝ) : Mat j := a • modeCenter j + c • modePlane j + θ • modeRot j
def stateG {j : ℕ} (F : Frame j) (a c θ : ℝ) : Mat j := F.C * modeG j a c θ * F.B

lemma jumpM_one_zero (j : ℕ) : (jumpM 1 0 : Mat j)=1 := by
  apply Matrix.ext; intro i k
  simp only [jumpM,diagWeight,Matrix.add_apply,diagonal_apply,vecMulVec_apply,Pi.single_apply,Matrix.one_apply]
  split_ifs <;> simp_all
lemma modeCenter_eq (j : ℕ) : modeCenter j = 1-vecMulVec (e j) (e j) := by rw [modeCenter,jumpM_one_zero,jumpM_zero]
lemma modeRot_explicit (j : ℕ) : modeRot j =
    vecMulVec (Pi.single (low j) (1:ℝ)) (Pi.single (high j) 1) -
    vecMulVec (Pi.single (high j) (1:ℝ)) (Pi.single (low j) 1) := by
  apply Matrix.ext; intro i k
  simp only [modeRot,jumpM,diagWeight,Matrix.add_apply,Matrix.sub_apply,diagonal_apply,vecMulVec_apply,Pi.single_apply]
  split_ifs <;> ring
lemma plane_e (j : ℕ) (hj : 0<j) : modePlane j *ᵥ e j=0 := by
  funext i
  by_cases h : i=0
  · subst i; simp [modePlane,mulVec_diagonal,e,Ne.symm (low_ne_zero hj),Ne.symm (high_ne_zero j)]
  · simp [modePlane,mulVec_diagonal,e,Pi.single_eq_of_ne h]
lemma e_plane (j : ℕ) (hj : 0<j) : e j ᵥ* modePlane j=0 := by
  rw [← mulVec_transpose,modePlane,diagonal_transpose]; exact plane_e j hj
lemma modeG_e (j : ℕ) (hj : 0<j) (a c θ : ℝ) : modeG j a c θ *ᵥ e j=0 := by
  simp only [modeG,modeCenter,modeRot,add_mulVec,smul_mulVec_assoc,sub_mulVec,jumpM_apply,jump_e hj,sub_self,plane_e j hj,smul_zero,add_zero]
lemma e_modeG (j : ℕ) (hj : 0<j) (a c θ : ℝ) : e j ᵥ* modeG j a c θ=0 := by
  have h (d : ℝ) (M : Mat j) : e j ᵥ* (d • M)=d • (e j ᵥ* M) := by
    funext i
    simp only [vecMul,dotProduct,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  simp only [modeG,modeCenter,modeRot,vecMul_add,h,vecMul_sub,e_jumpM hj,sub_self,e_plane j hj,smul_zero,add_zero]
lemma stateG_center {j : ℕ} (F : Frame j) : F.C * modeCenter j * F.B=1-J F := by
  rw [modeCenter,jumpM_one_zero,jumpM_zero,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,F.CB,mul_outer,outer_mul,C_e F,e_B F,J]
lemma stateG_decomp {j : ℕ} (F : Frame j) (a c θ : ℝ) :
    stateG F a c θ = a • (1-J F) + F.C * (c • modePlane j + θ • modeRot j) * F.B := by
  rw [stateG,modeG,add_assoc,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,stateG_center]
lemma stateG_rows_zero {j : ℕ} (F : Frame j) (hj : 0<j) (a c θ : ℝ) : stateG F a c θ *ᵥ (1 : Vec j)=0 := by
  rw [stateG,← mulVec_mulVec,B_one F,← mulVec_mulVec,modeG_e j hj,mulVec_zero]
lemma stateG_stationary {j : ℕ} (F : Frame j) (hj : 0<j) (a c θ : ℝ) : F.pi ᵥ* stateG F a c θ=0 := by
  rw [stateG,← vecMul_vecMul,← vecMul_vecMul,pi_C F,e_modeG j hj,zero_vecMul]

def GeneratorOK {S : Type*} [Fintype S] (π : S → ℝ) (G : Matrix S S ℝ) : Prop :=
    (∀ i k,i≠k → 0≤G i k) ∧ G *ᵥ (1 : S → ℝ)=0 ∧ π ᵥ* G=0

-- With a sufficiently negative leading coefficient a, BOTH candidate generators are valid.
theorem generator_eventually_positive {j : ℕ} (F : Frame j) (hj : 0<j) (c θ : ℝ) :
    ∃ bound : ℝ, bound<0 ∧ ∀ a : ℝ, a<bound →
      (∀ i k,i≠k → 0<stateG F a c θ i k) ∧ GeneratorOK F.pi (stateG F a c θ) ∧ GeneratorOK F.pi (stateG F a 0 0) := by
  let C := F.C * (c • modePlane j + θ • modeRot j) * F.B
  obtain ⟨ε,hε,h⟩ := finite_affine_pos (fun p : Mode j × Mode j => F.pi p.2) (fun p => C p.1 p.2) (fun p => F.pi_pos p.2)
  refine ⟨-(1/ε),neg_neg_of_pos (div_pos zero_lt_one hε),?_⟩
  intro a ha
  have ha0 : a<0 := lt_trans ha (neg_neg_of_pos (div_pos zero_lt_one hε))
  have hd : 0<1/(-a) := div_pos zero_lt_one (neg_pos.mpr ha0)
  have hh : 1/(-a)<ε := by
    apply (div_lt_iff₀ (neg_pos.mpr ha0)).2
    have h1 : 1/ε < -a := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hpos (i k : Mode j) (hik : i≠k) : 0<stateG F a c θ i k := by
    have h0 := h (1/(-a)) hd hh (i,k)
    change 0<F.pi k+1/(-a)*C i k at h0
    have h1 := mul_pos (neg_pos.mpr ha0) h0
    have hh' : (-a)*(1/(-a))=1 := by field_simp [ne_of_lt ha0]
    rw [mul_add,← mul_assoc,hh',one_mul] at h1
    rw [stateG_decomp]
    change 0<a*((1 : Mat j) i k-J F i k)+C i k
    simp only [Matrix.one_apply,if_neg hik,J,vecMulVec_apply,Pi.one_apply,one_mul,zero_sub]
    linarith
  refine ⟨hpos,⟨fun i k hne => (hpos i k hne).le,stateG_rows_zero F hj a c θ,stateG_stationary F hj a c θ⟩,?_,stateG_rows_zero F hj a 0 0,stateG_stationary F hj a 0 0⟩
  intro i k hik
  rw [stateG_decomp]
  simp only [zero_smul,add_zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,if_neg hik,J,vecMulVec_apply,Pi.one_apply,one_mul,zero_sub]
  exact mul_nonneg_of_nonpos_of_nonpos ha0.le (neg_nonpos.mpr (F.pi_pos k).le)


section GeneratorPadding
variable {S : Type*} [Fintype S] [DecidableEq S]

def padG (s : ℕ) (G : Matrix S S ℝ) : Matrix (S ⊕ Fin s) (S ⊕ Fin s) ℝ := fromBlocks G 0 0 0

theorem pad_generator (s : ℕ) (α : ℝ) (π : S → ℝ) (G : Matrix S S ℝ) (hG : GeneratorOK π G) :
    GeneratorOK (padPi s α π) (padG s G) := by
  rcases hG with ⟨hpos,hrow,hstat⟩
  refine ⟨?_,?_,?_⟩
  · intro i k hik; cases i <;> cases k <;> simp [padG]
    exact hpos _ _ (fun he => hik (congrArg Sum.inl he))
  · rw [padG,fromBlocks_mulVec]; funext i; cases i <;> simp [Function.comp_def]
    exact congrFun hrow _
  · rw [padG,vecMul_fromBlocks]; funext i; cases i <;> simp [padPi,Function.comp_def]
    change ((α • π) ᵥ* G) _ = 0
    rw [vecMul_smul,hstat,smul_zero]; rfl

def resetG (π : S → ℝ) (a : ℝ) (G : Matrix S S ℝ) : Matrix S S ℝ :=
    G+a • (1-vecMulVec (1 : S → ℝ) π)

lemma reset_center_rows (π : S → ℝ) (hs : ∑ i,π i=1) :
    (1-vecMulVec (1 : S → ℝ) π) *ᵥ (1 : S → ℝ)=0 := by
  rw [sub_mulVec,one_mulVec]
  funext i
  simp [mulVec,dotProduct,vecMulVec_apply,hs]
lemma reset_center_stationary (π : S → ℝ) (hs : ∑ i,π i=1) :
    π ᵥ* (1-vecMulVec (1 : S → ℝ) π)=0 := by
  rw [vecMul_sub,vecMul_one]
  funext i
  simp [vecMul,dotProduct,vecMulVec_apply,← Finset.sum_mul,hs]

theorem reset_generator (π : S → ℝ) (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (a : ℝ) (ha : a<0)
    (G : Matrix S S ℝ) (hG : GeneratorOK π G) :
    GeneratorOK π (resetG π a G) ∧ (∀ i k,i≠k → 0<resetG π a G i k) := by
  rcases hG with ⟨hn,hr,ht⟩
  have hpos (i k : S) (hik : i≠k) : 0<resetG π a G i k := by
    simp only [resetG,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,if_neg hik,vecMulVec_apply,Pi.one_apply,one_mul,zero_sub]
    exact add_pos_of_nonneg_of_pos (hn i k hik) (mul_pos_of_neg_of_neg ha (neg_neg_of_pos (hp k)))
  refine ⟨⟨fun i k hik => (hpos i k hik).le,?_,?_⟩,hpos⟩
  · rw [resetG,add_mulVec,hr,smul_mulVec_assoc,reset_center_rows π hs,smul_zero,add_zero]
  · have h (d : ℝ) (M : Matrix S S ℝ) : π ᵥ* (d • M)=d • (π ᵥ* M) := by
      funext i
      simp only [vecMul,dotProduct,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [resetG,vecMul_add,ht,h,reset_center_stationary π hs,smul_zero,add_zero]

-- The centered reset term commutes with a stationary generator (both products with J vanish).
theorem stationary_generator_reset_commute (π : S → ℝ) (G : Matrix S S ℝ) (hG : GeneratorOK π G) :
    G * (vecMulVec (1 : S → ℝ) π) = 0 ∧ (vecMulVec (1 : S → ℝ) π) * G = 0 ∧
    Commute G (1-vecMulVec (1 : S → ℝ) π) := by
  have h1 : G * (vecMulVec (1 : S → ℝ) π)=0 := by
    apply Matrix.ext; intro i k
    have h := congrFun hG.2.1 i
    simp [mulVec,dotProduct] at h
    simp [Matrix.mul_apply,vecMulVec_apply,← Finset.sum_mul,h]
  have h2 : (vecMulVec (1 : S → ℝ) π) * G=0 := by
    apply Matrix.ext; intro i k
    have h := congrFun hG.2.2 k
    simp [vecMul,dotProduct] at h
    simp [Matrix.mul_apply,vecMulVec_apply,h]
  refine ⟨h1,h2,?_⟩
  show G * (1-vecMulVec (1 : S → ℝ) π) = (1-vecMulVec (1 : S → ℝ) π) * G
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,h1,h2]
end GeneratorPadding


-- Any fixed rank-two sensor (not necessarily a binary alphabet) has the same column span
-- as a strictly positive binary sensor with pairwise different state rows.
lemma binary_independent_nonconstant {j : ℕ} (x : Vec j) (i k : Mode j) (hne : x i ≠ x k) :
    LinearIndependent ℝ (binaryE x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h (s : Mode j) : g false * (1-x s) + g true*x s = 0 := by
    have hs := congrFun hg s
    simpa [binaryE,Finset.sum_apply,Fintype.sum_bool,add_comm] using hs
  have hi := h i
  have hk := h k
  have ht : (g true-g false)*(x i-x k)=0 := by linarith
  have he : g true-g false = 0 := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hne)
  have heq : g true = g false := sub_eq_zero.mp he
  rw [heq] at hi
  have hfalse : g false=0 := by linarith
  have htrue : g true=0 := heq.trans hfalse
  cases a <;> assumption

theorem fixed_rank_two_discrete_sharpness {j : ℕ} (hj : 0<j) {A : Type*} [Fintype A]
    (π : Vec j) (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (E : A → Vec j) (hE : SensorOK E 2) :
    ∃ P Q : Mat j, ModelOK π P Q ∧ SharpAt π P Q E (2*j+1) := by
  classical
  obtain ⟨a,i,k,hne⟩ : ∃ a : A, ∃ i k : Mode j, E a i ≠ E a k := by
    by_contra! h
    have he : (fun a => E a (0 : Mode j))=(fun a => E a (1 : Mode j)) := funext (fun a => h a 0 1)
    have hh := congrArg Fin.val (hE.2.2.1 he)
    simp at hh
  letI : Nonempty A := ⟨a⟩
  let x : Vec j := (1/2:ℝ) • E a
  have hx0 : ∀ i,0<x i := by
    intro i; change 0<(1/2:ℝ)*E a i; exact mul_pos (by norm_num) (hE.1 a i)
  have hx1 : ∀ i,x i<1 := by
    intro i
    have hle : E a i≤∑ b,E b i := Finset.single_le_sum (fun b _ => (hE.1 b i).le) (Finset.mem_univ a)
    rw [hE.2.1 i] at hle
    change (1/2:ℝ)*E a i<1
    linarith
  have hxn : x i ≠ x k := by
    intro he; apply hne
    change (1/2:ℝ)*E a i=(1/2:ℝ)*E a k at he
    linarith
  let U := Submodule.span ℝ (Set.range E)
  let V := Submodule.span ℝ (Set.range (binaryE x))
  have hxmem : x ∈ U := Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  have h1 : (1 : Vec j) ∈ U := one_mem_sensor_span E hE.2.1
  have hle : V≤U := by
    apply Submodule.span_le.mpr; rintro _ ⟨b,rfl⟩
    cases b
    · simpa [binaryE] using Submodule.sub_mem U h1 hxmem
    · simpa [binaryE] using hxmem
  have hv : Module.finrank ℝ V=2 := by
    dsimp [V]; rw [finrank_span_eq_card (binary_independent_nonconstant x i k hxn)]; simp
  have heq : V=U := Submodule.eq_of_le_of_finrank_le hle (by rw [hv]; exact hE.2.2.2.le)
  have hx : Function.Injective x := by
    intro s t he
    have eqv : ∀ y ∈ V, y s = y t := by
      intro y hm
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨c,rfl⟩ := hy
        cases c <;> simp [binaryE,he]
      | zero => rfl
      | add y z _ _ hy hz => simp [hy,hz]
      | smul c y _ hy => simp [hy]
    apply hE.2.2.1; funext b
    apply eqv
    rw [heq]; exact Submodule.subset_span ⟨b,rfl⟩
  obtain ⟨_,P,Q,hM,hS⟩ := binary_sharpness hj π x hp hs hx0 hx1 hx
  refine ⟨P,Q,hM,?_,?_⟩
  · intro w hw
    apply span_preserves_word_eq π P Q (binaryE x) E (fun b => ?_) w.length (fun v hv => hS.1 v (by omega)) w rfl
    change E b ∈ V
    rw [heq]; exact Submodule.subset_span ⟨b,rfl⟩
  · apply Classical.byContradiction
    intro hnone
    have hnone' : ∀ w : List A, w.length=2*j+1 → law π P E w=law π Q E w := by
      intro w hw
      apply Classical.byContradiction
      intro hne
      exact hnone ⟨w,hw,hne⟩
    obtain ⟨w,hw,hne⟩ := hS.2
    apply hne
    apply span_preserves_word_eq π P Q E (binaryE x) (fun b => ?_) (2*j+1) hnone' w hw
    change binaryE x b ∈ U
    rw [← heq]; exact Submodule.subset_span ⟨b,rfl⟩


lemma modeRot_vec (j : ℕ) (v : Vec j) : modeRot j *ᵥ v =
    Pi.single (low j) (v (high j)) + Pi.single (high j) (-v (low j)) := by
  rw [modeRot,sub_mulVec,jumpM_apply,jumpM_apply]
  funext i
  simp only [jump,Pi.add_apply,Pi.sub_apply,Pi.single_apply]
  split_ifs <;> ring
lemma modePlane_vec (j : ℕ) (v : Vec j) : modePlane j *ᵥ v =
    Pi.single (low j) (v (low j)) + Pi.single (high j) (v (high j)) := by
  funext i
  simp only [modePlane,mulVec_diagonal,Pi.add_apply,Pi.single_apply]
  by_cases hl : i=low j
  · subst i; simp [low_ne_high j]
  · by_cases hh : i=high j
    · subst i; simp [Ne.symm (low_ne_high j)]
    · simp [hl,hh]
lemma modeRot_sq (j : ℕ) : modeRot j * modeRot j = -modePlane j := by
  apply Matrix.ext_of_mulVec_single; intro i
  rw [← mulVec_mulVec,modeRot_vec,modeRot_vec,neg_mulVec,modePlane_vec]
  funext k
  simp only [Pi.add_apply,Pi.neg_apply,Pi.single_apply,low_ne_high j,Ne.symm (low_ne_high j),if_false,if_true,add_zero,zero_add,neg_neg]
  split_ifs <;> ring
lemma modePlane_sq (j : ℕ) : modePlane j * modePlane j=modePlane j := by
  apply Matrix.ext_of_mulVec_single; intro i
  rw [← mulVec_mulVec,modePlane_vec,modePlane_vec]
  simp [low_ne_high j,Ne.symm (low_ne_high j)]
lemma modePlane_rot (j : ℕ) : modePlane j * modeRot j = modeRot j := by
  apply Matrix.ext_of_mulVec_single; intro i
  rw [← mulVec_mulVec,modeRot_vec,modePlane_vec]
  simp [low_ne_high j,Ne.symm (low_ne_high j)]
lemma modeRot_plane (j : ℕ) : modeRot j * modePlane j = modeRot j := by
  apply Matrix.ext_of_mulVec_single; intro i
  rw [← mulVec_mulVec,modePlane_vec,modeRot_vec,modeRot_vec]
  simp [low_ne_high j,Ne.symm (low_ne_high j)]

end LF02

-- Reproducible axiom audit, emitted by the same full-file kernel check.
#check @LF02.all_rank_discrete_sharpness
#check @LF02.fixed_rank_two_discrete_sharpness
#check @LF02.binary_sharpness
#check @LF02.generator_eventually_positive
#print axioms LF02.all_rank_discrete_sharpness
#print axioms LF02.fixed_rank_two_discrete_sharpness
#print axioms LF02.binary_sharpness
#print axioms LF02.makeFrame
#print axioms LF02.powV_independent
#print axioms LF02.normV_orthonormal
#print axioms LF02.normV_band
#print axioms LF02.normV_neighbor
#print axioms LF02.short_words
#print axioms LF02.middle_gap_difference
#print axioms LF02.first_binary_difference
#print axioms LF02.conditional_binary_sharpness
#print axioms LF02.padding_sharp
#print axioms LF02.reset_mixed_diff
#print axioms LF02.reset_sharp
#print axioms LF02.channel_sharp
#print axioms LF02.padded_binary_sharpness
#print axioms LF02.generator_eventually_positive
#print axioms LF02.pad_generator
#print axioms LF02.reset_generator
#print axioms LF02.stationary_generator_reset_commute
#print axioms LF02.modeRot_sq
#print axioms LF02.modePlane_sq
#print axioms LF02.modePlane_rot
#print axioms LF02.modeRot_plane
