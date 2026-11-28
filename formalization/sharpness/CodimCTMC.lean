import CTMC
import CodimWords

open Matrix BigOperators NormedSpace
noncomputable section
namespace LF02
namespace WeightedPlane
variable {j : ℕ} (F : WeightedPlane j)
lemma gen_exp_null (a : ℝ) : exp ℝ (F.gen a 0 0) = F.sample (Real.exp a) 0 := by
  simp only [gen,zero_smul,add_zero,center,sample]
  exact exp_center _ F.root_sq a
lemma gen_exp_quarter (a : ℝ) : exp ℝ (F.gen a (Real.log (Real.sqrt 2)) (Real.pi/4)) = F.sample (Real.exp a) 1 := by
  have hc : Commute F.center (Real.log (Real.sqrt 2) • F.proj + (Real.pi/4) • F.rot) := by
    show _ * _ = _ * _
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,F.center_proj.1,F.center_proj.2,F.center_rot.1,F.center_rot.2]
  rw [gen,add_assoc,Matrix.exp_add_of_commute ℝ _ _ (hc.smul_left a),center,exp_center _ F.root_sq,
    exp_plane_quarter _ _ F.proj_sq F.rot_sq F.proj_rot F.rot_proj,sample,one_smul]
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,F.root_rot,sub_zero,zero_add,smul_add,center]
  abel
lemma gen_null_DB (a : ℝ) : diagonal F.π*F.gen a 0 0=(F.gen a 0 0)ᵀ*diagonal F.π := by
  simp only [gen,zero_smul,add_zero,center,F.root_eq]
  exact center_DB F.π a
end WeightedPlane

theorem fixed_codim_one_ctmc_sharpness {j : ℕ} (hj : 0<j) {A : Type*} [Fintype A]
    (π : Vec j) (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (E : A → Vec j) (hE : SensorOK E (j+1)) :
    ∃ P Q GP GQ : Mat j, ModelOK π P Q ∧ SharpAt π P Q E 3 ∧ CTMCOK π P Q GP GQ := by
  obtain ⟨v,z,hv,hvm,hzm,hvv,hzz,hvz,hz⟩ := codim_plane hj π hp hs E hE
  let F : WeightedPlane j := ⟨π,v,z,hp,hs,hvm,hzm,hvv,hzz,hvz⟩
  let c := Real.log (Real.sqrt 2)
  let θ := Real.pi/4
  obtain ⟨bound,hbound,hgen⟩ := F.generators_positive c θ
  obtain ⟨ε,hε,he⟩ := F.sample_positive 1
  obtain ⟨ε',hε',he'⟩ := F.sample_positive 0
  let a := min bound (min (Real.log ε) (Real.log ε'))-1
  let δ := Real.exp a
  have ha : a<bound := by dsimp [a]; linarith [min_le_left bound (min (Real.log ε) (Real.log ε'))]
  have hεa : a<Real.log ε := by dsimp [a]; linarith [(min_le_right bound (min (Real.log ε) (Real.log ε'))).trans (min_le_left (Real.log ε) (Real.log ε'))]
  have hε'a : a<Real.log ε' := by dsimp [a]; linarith [(min_le_right bound (min (Real.log ε) (Real.log ε'))).trans (min_le_right (Real.log ε) (Real.log ε'))]
  have hd : 0<δ := Real.exp_pos a
  have hd1 : δ<1 := by
    change Real.exp a<1
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (ha.trans hbound)
  have hdε : δ<ε := (Real.lt_log_iff_exp_lt hε).mp hεa
  have hdε' : δ<ε' := (Real.lt_log_iff_exp_lt hε').mp hε'a
  have hGP := (hgen a ha).1
  have hGQ := (hgen a ha).2
  have hEP : exp ℝ (F.gen a c θ)=F.sample δ 1 := F.gen_exp_quarter a
  have hEQ : exp ℝ (F.gen a 0 0)=F.sample δ 0 := F.gen_exp_null a
  refine ⟨F.sample δ 1,F.sample δ 0,F.gen a c θ,F.gen a 0 0,
    ⟨fun i k => ⟨he δ hd hdε i k,he' δ hd hdε' i k⟩,F.sample_one δ 1,F.sample_one δ 0,
    F.sample_stationary δ 1,F.sample_stationary δ 0,?_,?_,F.sample_nonDB δ hd.ne',F.sample_null_DB δ,F.sample_spd δ hd hd1⟩,
    F.fixed_plane_sharp E hE.2.1 hv hz δ hd.ne',⟨hGP,hGQ,F.gen_null_DB a,hEP,hEQ⟩⟩
  · rw [← hEP]; exact Matrix.isUnit_exp ℝ _
  · rw [← hEQ]; exact Matrix.isUnit_exp ℝ _
end LF02
#check @LF02.fixed_codim_one_ctmc_sharpness
#print axioms LF02.WeightedPlane.gen_exp_null
#print axioms LF02.WeightedPlane.gen_exp_quarter
#print axioms LF02.fixed_codim_one_ctmc_sharpness
