import Sharpness
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.CauSeqFilter

open Matrix BigOperators NormedSpace Filter
noncomputable section
namespace LF02

-- The scalar identification needs only the defining exponential series, not differentiation.
lemma scalar_complex_exp : Complex.exp = NormedSpace.exp ℂ := by
  refine funext fun x => ?_
  rw [Complex.exp, exp_eq_tsum_div]
  have : CauSeq.IsComplete ℂ norm := Complex.instIsComplete
  exact tendsto_nhds_unique x.exp'.tendsto_limit (expSeries_div_summable ℝ x).hasSum.tendsto_sum_nat

lemma scalar_real_exp : Real.exp = NormedSpace.exp ℝ := by
  ext x; exact mod_cast congr_fun scalar_complex_exp x

section General
variable {S : Type*} [Fintype S] [DecidableEq S]

-- A projection and its complement represent the algebra R × R.
def projectorHom (J : Matrix S S ℝ) (hJ : J * J = J) : ℝ × ℝ →+* Matrix S S ℝ where
  toFun x := x.1 • J + x.2 • (1-J)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_mul' x y := by
    have hL : J*(1-J)=0 := by rw [Matrix.mul_sub, Matrix.mul_one,hJ,sub_self]
    have hR : (1-J)*J=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hJ,sub_self]
    have hC : (1-J)*(1-J)=1-J := by rw [Matrix.mul_sub,Matrix.mul_one,hR,sub_zero]
    simp only [Prod.fst_mul,Prod.snd_mul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hJ,hL,hR,hC,smul_zero,zero_add,add_zero]
    rw [mul_comm y.1 x.1,mul_comm y.2 x.2]

lemma projectorHom_continuous (J : Matrix S S ℝ) (hJ : J*J=J) : Continuous (projectorHom J hJ) := by
  apply continuous_matrix; intro i k
  change Continuous (fun x : ℝ × ℝ => x.1 * J i k + x.2 * (1-J) i k)
  exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)

lemma exp_center (J : Matrix S S ℝ) (hJ : J*J=J) (a : ℝ) :
    exp ℝ (a • (1-J)) = J + Real.exp a • (1-J) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  have h := NormedSpace.map_exp ℝ (projectorHom J hJ) (projectorHom_continuous J hJ) (0,a)
  change (exp ℝ ((0:ℝ),a)).1 • J + (exp ℝ ((0:ℝ),a)).2 • (1-J) = exp ℝ ((0:ℝ) • J + a • (1-J)) at h
  rw [Prod.fst_exp,Prod.snd_exp,NormedSpace.exp_zero,one_smul,zero_smul,zero_add,← scalar_real_exp] at h
  exact h.symm

-- Algebra representation of R × C: the complex factor acts on the oriented terminal plane.
def planeHom (proj R : Matrix S S ℝ) (hproj : proj*proj=proj) (hR : R*R= -proj)
    (hprojR : proj*R=R) (hRproj : R*proj=R) : ℝ × ℂ →+* Matrix S S ℝ where
  toFun x := x.1 • (1-proj) + x.2.re • proj + x.2.im • R
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,Complex.add_re,Complex.add_im,add_smul]; abel
  map_mul' x y := by
    have hL : proj*(1-proj)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,hproj,sub_self]
    have hK : (1-proj)*proj=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hproj,sub_self]
    have hC : (1-proj)*(1-proj)=1-proj := by rw [Matrix.mul_sub,Matrix.mul_one,hK,sub_zero]
    have hLR : R*(1-proj)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,hRproj,sub_self]
    have hKR : (1-proj)*R=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hprojR,sub_self]
    simp only [Prod.fst_mul,Prod.snd_mul,Complex.mul_re,Complex.mul_im,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,hproj,hR,hprojR,hRproj,hL,hK,hC,hLR,hKR,smul_zero,zero_add,add_zero,
      sub_smul,add_smul,smul_neg]
    ext i k
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
    ring

lemma planeHom_continuous (proj R : Matrix S S ℝ) (hproj : proj*proj=proj) (hR : R*R= -proj)
    (hprojR : proj*R=R) (hRproj : R*proj=R) : Continuous (planeHom proj R hproj hR hprojR hRproj) := by
  apply continuous_matrix; intro i k
  change Continuous (fun x : ℝ × ℂ => x.1 * (1-proj) i k + x.2.re * proj i k + x.2.im * R i k)
  exact ((continuous_fst.mul continuous_const).add ((Complex.continuous_re.comp continuous_snd).mul continuous_const)).add
    ((Complex.continuous_im.comp continuous_snd).mul continuous_const)

lemma exp_plane (proj R : Matrix S S ℝ) (hproj : proj*proj=proj) (hR : R*R= -proj)
    (hprojR : proj*R=R) (hRproj : R*proj=R) (c θ : ℝ) :
    exp ℝ (c • proj + θ • R) = (1-proj) + (Real.exp c * Real.cos θ) • proj + (Real.exp c * Real.sin θ) • R := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let z : ℂ := ⟨c,θ⟩
  have h := NormedSpace.map_exp ℝ (planeHom proj R hproj hR hprojR hRproj) (planeHom_continuous proj R hproj hR hprojR hRproj) (0,z)
  change (exp ℝ ((0:ℝ),z)).1 • (1-proj) + (exp ℝ ((0:ℝ),z)).2.re • proj + (exp ℝ ((0:ℝ),z)).2.im • R =
    exp ℝ ((0:ℝ) • (1-proj) + z.re • proj + z.im • R) at h
  rw [Prod.fst_exp,Prod.snd_exp,NormedSpace.exp_zero,one_smul,zero_smul,zero_add,
    NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,← scalar_complex_exp,Complex.exp_re,Complex.exp_im] at h
  exact h.symm

lemma exp_plane_quarter (proj R : Matrix S S ℝ) (hproj : proj*proj=proj) (hR : R*R= -proj)
    (hprojR : proj*R=R) (hRproj : R*proj=R) :
    exp ℝ (Real.log (Real.sqrt 2) • proj + (Real.pi/4) • R) = 1+R := by
  rw [exp_plane proj R hproj hR hprojR hRproj,Real.exp_log (Real.sqrt_pos.2 (by norm_num)),Real.cos_pi_div_four,Real.sin_pi_div_four]
  have h : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [h,one_smul,one_smul,sub_add_cancel]

-- Every stationary generator annihilates J on both sides. Use a unital exp identity,
-- rather than just invertibility or a spectral criterion.
lemma outer_stationary_idem (π : S → ℝ) (hs : ∑ i,π i=1) :
    (vecMulVec (1:S → ℝ) π) * (vecMulVec (1:S → ℝ) π) = vecMulVec (1:S → ℝ) π := by
  ext i k
  simp [Matrix.mul_apply,vecMulVec_apply,← Finset.sum_mul,hs]

lemma exp_mul_reset_projector (π : S → ℝ) (G : Matrix S S ℝ) (hG : GeneratorOK π G) :
    exp ℝ G * vecMulVec (1:S → ℝ) π = vecMulVec (1:S → ℝ) π := by
  -- powers of G above degree zero annihilate J; use continuity of matrix multiplication.
  let J := vecMulVec (1:S → ℝ) π
  have h0 : G*J=0 := (stationary_generator_reset_commute π G hG).1
  have hpow (n : ℕ) : G^(n+1)*J=0 := by rw [pow_succ,Matrix.mul_assoc,h0,Matrix.mul_zero]
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  have hsum := (NormedSpace.expSeries_summable' (𝕂 := ℝ) G).mul_right J
  change exp ℝ G * J = J
  rw [NormedSpace.exp_eq_tsum, ← (NormedSpace.expSeries_summable' (𝕂 := ℝ) G).tsum_mul_right J,
      hsum.tsum_eq_zero_add]
  have htail : (fun n : ℕ => ((↑(n+1).factorial:ℝ)⁻¹ • G^(n+1))*J) = fun _ => 0 := by
    funext n; rw [Matrix.smul_mul,hpow,smul_zero]
  rw [htail]; simp

lemma reset_exp (π : S → ℝ) (hs : ∑ i,π i=1) (a : ℝ) (G : Matrix S S ℝ) (hG : GeneratorOK π G) :
    exp ℝ (resetG π a G) = reset π (Real.exp a) (exp ℝ G) := by
  rw [resetG,Matrix.exp_add_of_commute ℝ _ _ ((stationary_generator_reset_commute π G hG).2.2.smul_right a),
    exp_center _ (outer_stationary_idem π hs),reset,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,
    exp_mul_reset_projector π G hG,smul_sub,sub_smul,one_smul]
  abel

lemma center_DB (π : S → ℝ) (a : ℝ) :
    diagonal π * (a • (1-vecMulVec (1:S → ℝ) π)) = (a • (1-vecMulVec (1:S → ℝ) π))ᵀ * diagonal π := by
  rw [weighted_DB_iff]
  intro i k; by_cases h : i=k
  · subst k; rfl
  · simp [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,h,Ne.symm h,vecMulVec_apply]; ring

lemma padG_DB (s : ℕ) (α : ℝ) (π : S → ℝ) (G : Matrix S S ℝ)
    (h : diagonal π * G = Gᵀ * diagonal π) :
    diagonal (padPi s α π) * padG s G = (padG s G)ᵀ * diagonal (padPi s α π) := by
  rw [weighted_DB_iff] at h ⊢
  intro i k; cases i <;> cases k <;> simp [padG,padPi]
  rename_i i k
  nlinarith [congrArg (fun z : ℝ => α*z) (h i k)]

lemma resetG_DB (π : S → ℝ) (a : ℝ) (G : Matrix S S ℝ)
    (h : diagonal π * G = Gᵀ * diagonal π) :
    diagonal π * resetG π a G = (resetG π a G)ᵀ * diagonal π := by
  have h' := (weighted_DB_iff _ _).mp (center_DB π a)
  rw [weighted_DB_iff] at h ⊢
  intro i k
  simp only [resetG,Matrix.add_apply,mul_add,h i k,h' i k]

-- Embed the active block with a scalar singleton block, preserving the unital algebra.
def padHom (s : ℕ) : Matrix S S ℝ × ℝ →+* Matrix (S ⊕ Fin s) (S ⊕ Fin s) ℝ where
  toFun x := fromBlocks x.1 0 0 (x.2 • 1)
  map_zero' := by simp [fromBlocks_zero]
  map_one' := by simp [fromBlocks_one]
  map_add' x y := by rw [fromBlocks_add]; simp [add_smul]
  map_mul' x y := by rw [fromBlocks_multiply]; simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm x.2 y.2]

lemma padHom_continuous (s : ℕ) : Continuous (padHom (S:=S) s) := by
  apply continuous_matrix; intro i k
  cases i <;> cases k
  · rename_i i k
    change Continuous (fun x : Matrix S S ℝ × ℝ => x.1 i k)
    exact (continuous_apply_apply i k).comp continuous_fst
  · exact continuous_const
  · exact continuous_const
  · change Continuous (fun x : Matrix S S ℝ × ℝ => x.2 * (1 : Matrix (Fin s) (Fin s) ℝ) _ _)
    exact continuous_snd.mul continuous_const

lemma pad_exp (s : ℕ) (G : Matrix S S ℝ) : exp ℝ (padG s G) = padK s (exp ℝ G) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  letI : SeminormedRing (Matrix (S ⊕ Fin s) (S ⊕ Fin s) ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (S ⊕ Fin s) (S ⊕ Fin s) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (S ⊕ Fin s) (S ⊕ Fin s) ℝ) := Matrix.linftyOpNormedAlgebra
  have h := NormedSpace.map_exp ℝ (padHom (S:=S) s) (padHom_continuous (S:=S) s) (G,0)
  change fromBlocks (exp ℝ (G,(0:ℝ))).1 0 0 ((exp ℝ (G,(0:ℝ))).2 • 1) =
    exp ℝ (fromBlocks G 0 0 ((0:ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ))) at h
  rw [Prod.fst_exp,Prod.snd_exp,NormedSpace.exp_zero,one_smul,zero_smul] at h
  exact h.symm
end General

-- Active Jacobi coordinates.
lemma root_proj_idem (j : ℕ) : (vecMulVec (e j) (e j)) * vecMulVec (e j) (e j) = vecMulVec (e j) (e j) := by
  rw [mul_outer,outer_mulVec]
  have h : e j ⬝ᵥ e j=1 := by simp [e,single_dotProduct]
  rw [h]
  simp

lemma modeCenter_plane (j : ℕ) (hj : 0<j) :
    modeCenter j * modePlane j = modePlane j ∧ modePlane j * modeCenter j = modePlane j := by
  rw [modeCenter_eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,outer_mul,mul_outer,e_plane j hj,plane_e j hj]
  constructor <;> ext i k <;> simp [vecMulVec_apply]

lemma modeCenter_rot (j : ℕ) (hj : 0<j) :
    modeCenter j * modeRot j = modeRot j ∧ modeRot j * modeCenter j = modeRot j := by
  have hL : e j ᵥ* modeRot j=0 := by rw [modeRot,vecMul_sub,e_jumpM hj,e_jumpM hj,sub_self]
  have hR : modeRot j *ᵥ e j=0 := by rw [modeRot,sub_mulVec,jumpM_apply,jumpM_apply,jump_e hj,jump_e hj,sub_self]
  rw [modeCenter_eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,outer_mul,mul_outer,hL,hR]
  constructor <;> ext i k <;> simp [vecMulVec_apply]

lemma modeCenter_exp (j : ℕ) (a : ℝ) : exp ℝ (a • modeCenter j) = jumpM (Real.exp a) 0 := by
  rw [modeCenter_eq,exp_center _ (root_proj_idem j),jumpM_affine,jumpM_zero,jumpM_one_zero]

lemma modeG_exp_null (j : ℕ) (a : ℝ) : exp ℝ (modeG j a 0 0) = jumpM (Real.exp a) 0 := by
  simp only [modeG,zero_smul,add_zero]; exact modeCenter_exp j a

lemma modeG_exp_quarter (j : ℕ) (hj : 0<j) (a : ℝ) :
    exp ℝ (modeG j a (Real.log (Real.sqrt 2)) (Real.pi/4)) = jumpM (Real.exp a) 1 := by
  have hp := modeCenter_plane j hj
  have hr := modeCenter_rot j hj
  have hc : Commute (modeCenter j) (Real.log (Real.sqrt 2) • modePlane j + (Real.pi/4) • modeRot j) := by
    show _ * _ = _ * _
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,hp.1,hp.2,hr.1,hr.2]
  rw [modeG,add_assoc,Matrix.exp_add_of_commute ℝ _ _ (hc.smul_left a),modeCenter_exp,
    exp_plane_quarter _ _ (modePlane_sq j) (modeRot_sq j) (modePlane_rot j) (modeRot_plane j)]
  have h0 : vecMulVec (e j) (e j) * modeRot j=0 := by
    rw [outer_mul,modeRot,vecMul_sub,e_jumpM hj,e_jumpM hj,sub_self]; ext i k; simp [vecMulVec_apply]
  rw [Matrix.mul_add,Matrix.mul_one]
  rw [show (jumpM (Real.exp a) 0 : Mat j) * modeRot j = Real.exp a • modeRot j by
    rw [jumpM_affine,jumpM_zero,jumpM_one_zero,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,h0,sub_zero,zero_add]]
  have hleft := jumpM_affine (j:=j) (Real.exp a) 0
  have hright := jumpM_affine (j:=j) (Real.exp a) 1
  rw [hleft,hright,jumpM_zero,jumpM_zero,jumpM_one_zero,modeRot,jumpM_one_zero]
  simp only [smul_sub]
  abel

lemma stateG_exp_null {j : ℕ} (F : Frame j) (a : ℝ) : exp ℝ (stateG F a 0 0) = stateP F (Real.exp a) 0 := by
  let U : (Mat j)ˣ := ⟨F.C,F.B,F.CB,F.BC⟩
  rw [stateG,stateP,← modeG_exp_null j a]
  exact Matrix.exp_units_conj ℝ U _

lemma stateG_exp_quarter {j : ℕ} (F : Frame j) (hj : 0<j) (a : ℝ) :
    exp ℝ (stateG F a (Real.log (Real.sqrt 2)) (Real.pi/4)) = stateP F (Real.exp a) 1 := by
  let U : (Mat j)ˣ := ⟨F.C,F.B,F.CB,F.BC⟩
  rw [stateG,stateP,← modeG_exp_quarter j hj a]
  exact Matrix.exp_units_conj ℝ U _

lemma stateG_null_DB {j : ℕ} (F : Frame j) (a : ℝ) :
    diagonal F.pi * stateG F a 0 0 = (stateG F a 0 0)ᵀ * diagonal F.pi := by
  rw [stateG_decomp]
  simp only [zero_smul,add_zero,Matrix.mul_zero,Matrix.zero_mul]
  exact center_DB F.pi a

-- Complete CTMC witness specification: actual Mathlib real matrix exponentials at time one.
def CTMCOK {S : Type*} [Fintype S] [DecidableEq S] (π : S → ℝ) (P Q GP GQ : Matrix S S ℝ) : Prop :=
  GeneratorOK π GP ∧ GeneratorOK π GQ ∧ diagonal π * GQ = GQᵀ * diagonal π ∧
    exp ℝ GP = P ∧ exp ℝ GQ = Q

theorem binary_ctmc_sharpness {j : ℕ} (hj : 0<j) (π x : Vec j)
    (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (hx0 : ∀ i,0<x i) (hx1 : ∀ i,x i<1) (hx : Function.Injective x) :
    SensorOK (binaryE x) 2 ∧ ∃ P Q GP GQ : Mat j, ModelOK π P Q ∧ SharpAt π P Q (binaryE x) (2*j+1) ∧ CTMCOK π P Q GP GQ := by
  refine ⟨binary_sensorOK x hx0 hx1 hx,?_⟩
  let F := makeFrame π x hp hs hx0 hx1 hx
  let c := Real.log (Real.sqrt 2)
  let θ := Real.pi/4
  obtain ⟨bound,hbound,hgen⟩ := generator_eventually_positive F hj c θ
  obtain ⟨ε,hε,he⟩ := stateP_eventually_positive F 1
  obtain ⟨ε',hε',he'⟩ := stateP_eventually_positive F 0
  let a := min bound (min (Real.log ε) (Real.log ε'))-1
  let δ := Real.exp a
  have ha : a<bound := by dsimp [a]; linarith [min_le_left bound (min (Real.log ε) (Real.log ε'))]
  have hεa : a<Real.log ε := by dsimp [a]; linarith [(min_le_right bound (min (Real.log ε) (Real.log ε'))).trans (min_le_left (Real.log ε) (Real.log ε'))]
  have hε'a : a<Real.log ε' := by dsimp [a]; linarith [(min_le_right bound (min (Real.log ε) (Real.log ε'))).trans (min_le_right (Real.log ε) (Real.log ε'))]
  have hd : 0<δ := Real.exp_pos a
  have hdε : δ<ε := (Real.lt_log_iff_exp_lt hε).mp hεa
  have hdε' : δ<ε' := (Real.lt_log_iff_exp_lt hε').mp hε'a
  have hδ := ne_of_gt hd
  obtain ⟨_,hGP,hGQ⟩ := hgen a ha
  refine ⟨stateP F δ 1,stateP F δ 0,stateG F a c θ,stateG F a 0 0,
    ⟨fun i k => ⟨he δ hd hdε i k,he' δ hd hdε' i k⟩,
      stateP_stoch F hj δ 1,stateP_stoch F hj δ 0,stateP_stationary F hj δ 1,stateP_stationary F hj δ 0,
      stateP_unit F hj δ 1 hδ,stateP_unit F hj δ 0 hδ,?_,(stateP_spd F δ hd).1,(stateP_spd F δ hd).2⟩,
    ?_,⟨hGP,hGQ,stateG_null_DB F a,stateG_exp_quarter F hj a,stateG_exp_null F a⟩⟩
  · intro h
    have heq := (stateP_DB_iff F δ 1).mp h
    apply jumpM_nonsymmetric hj δ 1 hδ one_ne_zero
    intro i k; exact congrArg (fun A : Mat j => A i k) heq
  · constructor
    · intro w hw
      have h := frame_short_words F hj δ 1 w (by omega)
      rw [binaryObs_generic,binaryObs_generic] at h
      exact h
    · obtain ⟨w,hlen,hne⟩ := frame_first_word F hj δ 1 hδ one_ne_zero
      rw [binaryObs_generic,binaryObs_generic] at hne
      exact ⟨w,hlen,hne⟩


theorem padded_binary_ctmc_sharpness {j : ℕ} (hj : 0<j) (s : ℕ) (π x : Vec j)
    (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (hx0 : ∀ i,0<x i) (hx1 : ∀ i,x i<1) (hx : Function.Injective x) :
    ∃ (π' : Mode j ⊕ Fin s → ℝ) (P Q GP GQ : Matrix (Mode j ⊕ Fin s) (Mode j ⊕ Fin s) ℝ)
      (E : Bool ⊕ Fin s → Mode j ⊕ Fin s → ℝ),
      (∀ i,0<π' i) ∧ (∑ i,π' i=1) ∧ SensorOK E (s+2) ∧ ModelOK π' P Q ∧ SharpAt π' P Q E (2*j+1) ∧ CTMCOK π' P Q GP GQ := by
  obtain ⟨hE,P,Q,GP,GQ,hModel,hSharp,hCTMC⟩ := binary_ctmc_sharpness hj π x hp hs hx0 hx1 hx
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
  let a := Real.log ε
  have ha0 : a<0 := Real.log_neg hε hε1
  have hGP' := pad_generator s α π GP hCTMC.1
  have hGQ' := pad_generator s α π GQ hCTMC.2.1
  have hExpP : exp ℝ (resetG π' a (padG s GP)) = reset π' ε P' := by
    rw [reset_exp π' hπ' a _ hGP',Real.exp_log hε,pad_exp,hCTMC.2.2.2.1]
  have hExpQ : exp ℝ (resetG π' a (padG s GQ)) = reset π' ε Q' := by
    rw [reset_exp π' hπ' a _ hGQ',Real.exp_log hε,pad_exp,hCTMC.2.2.2.2]
  have hCTMC' : CTMCOK π' (reset π' ε P') (reset π' ε Q') (resetG π' a (padG s GP)) (resetG π' a (padG s GQ)) :=
    ⟨(reset_generator π' hp' hπ' a ha0 _ hGP').1,(reset_generator π' hp' hπ' a ha0 _ hGQ').1,
      resetG_DB π' a _ (padG_DB s α π GQ hCTMC.2.2.1),hExpP,hExpQ⟩
  refine ⟨π',reset π' ε P',reset π' ε Q',resetG π' a (padG s GP),resetG π' a (padG s GQ),channel E' t,hp',hπ',
    channel_sensorOK E' (padE_nonneg s _ (fun a i => (hE.1 a i).le)) hs' hinj' _ hrank t ht ht1,
    ⟨?_,reset_stoch π' hπ' ε P' hpK,reset_stoch π' hπ' ε Q' hqK,
    reset_stationary π' hπ' ε P' hpSt,reset_stationary π' hπ' ε Q' hqSt,
    reset_unit π' hπ' ε hε.ne' P' hpSt hpU,reset_unit π' hπ' ε hε.ne' Q' hqSt hqU,?_,?_,?_⟩,
    channel_sharp π' _ _ E' hs' t (ne_of_lt ht1) _ hsharpReset,hCTMC'⟩
  · intro i k
    exact ⟨reset_positive π' hp' ε hε hε1 P' (padK_nonneg s P (fun i k => (hpos i k).1.le)) i k,
      reset_positive π' hp' ε hε hε1 Q' (padK_nonneg s Q (fun i k => (hpos i k).2.le)) i k⟩
  · intro he
    exact hPdb ((padK_DB_iff s α ha.ne' π P).mp ((reset_DB_iff π' ε hε.ne' P').mp he))
  · exact (reset_DB_iff π' ε hε.ne' Q').mpr ((padK_DB_iff s α ha.ne' π Q).mpr hQdb)
  · exact reset_spd π' ε hε hε1 Q' (padK_spd s α ha π Q hQspd)

theorem all_rank_ctmc_sharpness (n r : ℕ) (hn : 3≤n) (hr : 2≤r) (hrn : r<n) :
    Fintype.card (Mode (n-r) ⊕ Fin (r-2))=n ∧ Fintype.card (Bool ⊕ Fin (r-2))=r ∧
    ∃ (π : Mode (n-r) ⊕ Fin (r-2) → ℝ)
      (P Q GP GQ : Matrix (Mode (n-r) ⊕ Fin (r-2)) (Mode (n-r) ⊕ Fin (r-2)) ℝ)
      (E : Bool ⊕ Fin (r-2) → Mode (n-r) ⊕ Fin (r-2) → ℝ),
      (∀ i,0<π i) ∧ (∑ i,π i=1) ∧ SensorOK E r ∧ ModelOK π P Q ∧ SharpAt π P Q E (2*(n-r)+1) ∧ CTMCOK π P Q GP GQ := by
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
  obtain ⟨π',P,Q,GP,GQ,E,hp',hs',hE,hM,hS,hCTMC⟩ := padded_binary_ctmc_sharpness hj s π x hp hs hx0 hx1 hx
  refine ⟨?_,?_,π',P,Q,GP,GQ,E,hp',hs',?_,hM,hS,hCTMC⟩
  · simp [Fintype.card_sum,Mode]; omega
  · simp [Fintype.card_sum]; omega
  · simpa [hs2] using hE

theorem fixed_rank_two_ctmc_sharpness {j : ℕ} (hj : 0<j) {A : Type*} [Fintype A]
    (π : Vec j) (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (E : A → Vec j) (hE : SensorOK E 2) :
    ∃ P Q GP GQ : Mat j, ModelOK π P Q ∧ SharpAt π P Q E (2*j+1) ∧ CTMCOK π P Q GP GQ := by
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
  obtain ⟨_,P,Q,GP,GQ,hM,hS,hCTMC⟩ := binary_ctmc_sharpness hj π x hp hs hx0 hx1 hx
  refine ⟨P,Q,GP,GQ,hM,⟨?_,?_⟩,hCTMC⟩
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

end LF02

#check @LF02.CTMCOK
#check @LF02.binary_ctmc_sharpness
#check @LF02.padded_binary_ctmc_sharpness
#check @LF02.all_rank_ctmc_sharpness
#check @LF02.fixed_rank_two_ctmc_sharpness
#print axioms LF02.scalar_complex_exp
#print axioms LF02.scalar_real_exp
#print axioms LF02.exp_center
#print axioms LF02.exp_plane
#print axioms LF02.exp_plane_quarter
#print axioms LF02.exp_mul_reset_projector
#print axioms LF02.reset_exp
#print axioms LF02.pad_exp
#print axioms LF02.stateG_exp_null
#print axioms LF02.stateG_exp_quarter
#print axioms LF02.stateG_null_DB
#print axioms LF02.binary_ctmc_sharpness
#print axioms LF02.padded_binary_ctmc_sharpness
#print axioms LF02.all_rank_ctmc_sharpness
#print axioms LF02.fixed_rank_two_ctmc_sharpness
