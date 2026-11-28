import CodimAlgebra

open Matrix BigOperators
noncomputable section
namespace LF02

lemma dot_diagonal_ip {j : ℕ} (π u v : Vec j) : π ⬝ᵥ (diagonal u *ᵥ v) = ip π u v := by
  simp [ip,dotProduct,mulVec_diagonal]
lemma diagonal_one_action {j : ℕ} (u : Vec j) : diagonal u *ᵥ (1:Vec j)=u := by
  funext i; simp [mulVec_diagonal]
lemma law_single {j : ℕ} {A : Type*} (π : Vec j) (K : Mat j) (E : A → Vec j) (a : A) (hK : K *ᵥ (1:Vec j)=1) :
    law π K E [a]=π ⬝ᵥ E a := by
  rw [law,wordVec,wordVec,hK,diagonal_one_action]
lemma law_pair {j : ℕ} {A : Type*} (π : Vec j) (K : Mat j) (E : A → Vec j) (a b : A) (hK : K *ᵥ (1:Vec j)=1) :
    law π K E [a,b]=ip π (E a) (K *ᵥ E b) := by
  rw [law,wordVec,wordVec,wordVec,hK,diagonal_one_action,dot_diagonal_ip]
lemma law_lag {j : ℕ} (π v : Vec j) (K : Mat j) (hK : K *ᵥ (1:Vec j)=1) :
    law π K (fun b : Bool => if b then v else 1) [true,false,true] = ip π v (K *ᵥ (K *ᵥ v)) := by
  rw [law,wordVec,wordVec,wordVec,wordVec,hK]
  simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false,diagonal_one_action,diagonal_one,one_mulVec,dot_diagonal_ip]
  have hd : diagonal (1:Vec j) = (1:Mat j) := by ext i k; simp [diagonal_apply,Matrix.one_apply]
  rw [hd,one_mulVec]

namespace WeightedPlane
variable {j : ℕ} (F : WeightedPlane j)
lemma sample_positive (b : ℝ) : ∃ ε : ℝ, 0<ε ∧ ∀ δ, 0<δ → δ<ε → ∀ i k,0<F.sample δ b i k := by
  obtain ⟨ε,hε,h⟩ := finite_affine_pos (fun p : Mode j × Mode j => F.π p.2) (fun p => (F.center+b • F.rot) p.1 p.2) (fun p => F.ppos p.2)
  refine ⟨ε,hε,?_⟩
  intro δ hd hlt i k
  rw [sample,F.root_eq]
  simpa [Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,mul_add] using h δ hd hlt (i,k)
lemma generators_positive (c θ : ℝ) : ∃ bound : ℝ, bound<0 ∧ ∀ a<bound, GeneratorOK F.π (F.gen a c θ) ∧ GeneratorOK F.π (F.gen a 0 0) := by
  let C := c • F.proj+θ • F.rot
  obtain ⟨ε,hε,h⟩ := finite_affine_pos (fun p : Mode j × Mode j => F.π p.2) (fun p => C p.1 p.2) (fun p => F.ppos p.2)
  refine ⟨-(1/ε),neg_neg_of_pos (div_pos zero_lt_one hε),?_⟩
  intro a ha
  have ha0 : a<0 := lt_trans ha (neg_neg_of_pos (div_pos zero_lt_one hε))
  have hd : 0<1/(-a) := div_pos zero_lt_one (neg_pos.mpr ha0)
  have hh : 1/(-a)<ε := by
    apply (div_lt_iff₀ (neg_pos.mpr ha0)).2
    have h1 : 1/ε < -a := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  refine ⟨⟨?_,F.gen_row a c θ,F.gen_stationary a c θ⟩,⟨?_,F.gen_row a 0 0,F.gen_stationary a 0 0⟩⟩
  · intro i k hik
    have h0 := h (1/(-a)) hd hh (i,k)
    change 0<F.π k+1/(-a)*C i k at h0
    have h1 := mul_pos (neg_pos.mpr ha0) h0
    have hh' : (-a)*(1/(-a))=1 := by field_simp [ne_of_lt ha0]
    rw [mul_add,← mul_assoc,hh',one_mul] at h1
    rw [gen,add_assoc,center,F.root_eq]
    change 0≤a*((1 : Mat j) i k-vecMulVec (1:Vec j) F.π i k)+C i k
    simp only [Matrix.one_apply,if_neg hik,vecMulVec_apply,Pi.one_apply,one_mul,zero_sub]
    linarith
  · intro i k hik
    simp only [gen,zero_smul,add_zero,center,F.root_eq,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,if_neg hik,vecMulVec_apply,Pi.one_apply,one_mul,zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos ha0.le (neg_nonpos.mpr (F.ppos k).le)

theorem fixed_plane_sharp {A : Type*} [Fintype A] (E : A → Vec j)
    (hE : ∀ i, ∑ a,E a i=1) (hv : F.v ∈ Submodule.span ℝ (Set.range E))
    (hz : ∀ u ∈ Submodule.span ℝ (Set.range E), ip F.π u F.z=0) (δ : ℝ) (hd : δ≠0) :
    SharpAt F.π (F.sample δ 1) (F.sample δ 0) E 3 := by
  constructor
  · intro w hw
    cases w with
    | nil => rfl
    | cons a w =>
      cases w with
      | nil => rw [law_single _ _ _ _ (F.sample_one δ 1),law_single _ _ _ _ (F.sample_one δ 0)]
      | cons b w =>
        cases w with
        | nil =>
          rw [law_pair _ _ _ _ _ (F.sample_one δ 1),law_pair _ _ _ _ _ (F.sample_one δ 0)]
          exact F.sample_pair_eq δ _ _ (hz _ (Submodule.subset_span ⟨a,rfl⟩)) (hz _ (Submodule.subset_span ⟨b,rfl⟩))
        | cons c w => simp at hw; omega
  · apply Classical.byContradiction
    intro hn
    have hAll : ∀ w : List A,w.length=3 → law F.π (F.sample δ 1) E w=law F.π (F.sample δ 0) E w := by
      intro w hw
      apply Classical.byContradiction
      intro hne
      exact hn ⟨w,hw,hne⟩
    have hA : Nonempty A := by
      by_contra h
      letI : IsEmpty A := not_nonempty_iff.mp h
      have hh := hE (0 : Mode j)
      simp at hh
    letI : Nonempty A := hA
    let E' : Bool → Vec j := fun b => if b then F.v else 1
    have hE' : ∀ b,E' b ∈ Submodule.span ℝ (Set.range E) := by
      intro b; cases b <;> simp [E',hv,one_mem_sensor_span E hE]
    have he := span_preserves_word_eq F.π (F.sample δ 1) (F.sample δ 0) E E' hE' 3 hAll [true,false,true] rfl
    change law F.π (F.sample δ 1) (fun b : Bool => if b then F.v else 1) [true,false,true] = law F.π (F.sample δ 0) (fun b : Bool => if b then F.v else 1) [true,false,true] at he
    rw [law_lag _ _ _ (F.sample_one δ 1),law_lag _ _ _ (F.sample_one δ 0)] at he
    exact F.lag_two δ hd he
end WeightedPlane
end LF02
#print axioms LF02.WeightedPlane.fixed_plane_sharp
