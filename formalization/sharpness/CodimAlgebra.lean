import CodimPlane

open Matrix BigOperators
noncomputable section
namespace LF02

-- Weighted rank-one operators, u ⊗ v* for the pi-weighted pairing.
def wOuter {j : ℕ} (π u v : Vec j) : Mat j := vecMulVec u (fun i => π i * v i)

lemma wOuter_action {j : ℕ} (π u v w : Vec j) : wOuter π u v *ᵥ w = ip π v w • u := by
  rw [wOuter,outer_mulVec]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,dotProduct,ip]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl; intro k _; ring

lemma wOuter_mul {j : ℕ} (π u v s t : Vec j) : wOuter π u v * wOuter π s t = ip π v s • wOuter π u t := by
  unfold wOuter
  rw [mul_outer,outer_mulVec]
  ext i k
  simp only [vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,dotProduct,ip]
  have h : (∑ i,π i*v i*s i)=(∑ i,π i*(v i*s i)) := by apply Finset.sum_congr rfl; intro l _; ring
  rw [h]; ring

lemma wOuter_DB {j : ℕ} (π u v : Vec j) : diagonal π * wOuter π u v = (wOuter π v u)ᵀ * diagonal π := by
  ext i k; simp [wOuter,vecMulVec_apply]; ring

lemma wOuter_one {j : ℕ} (π : Vec j) : wOuter π 1 1=vecMulVec (1:Vec j) π := by
  ext i k; simp [wOuter,vecMulVec_apply]

lemma ip_one_right {j : ℕ} (π u : Vec j) : ip π u (1:Vec j)=π ⬝ᵥ u := by simp [ip,dotProduct]

lemma ip_diag {j : ℕ} (π u v : Vec j) : ip π u v = u ⬝ᵥ (diagonal π *ᵥ v) := by
  simp only [ip,mulVec_diagonal,dotProduct]
  apply Finset.sum_congr rfl; intro i _; ring

lemma ip_DB {j : ℕ} (π : Vec j) (K : Mat j) (h : diagonal π*K=Kᵀ*diagonal π) (u v : Vec j) :
    ip π u (K *ᵥ v)=ip π v (K *ᵥ u) := by
  have ht : (diagonal π*K)ᵀ=diagonal π*K := by rw [transpose_mul,diagonal_transpose,← h]
  have hsym : Symm (diagonal π*K) := by intro i k; exact (congrArg (fun A : Mat j => A i k) ht).symm
  rw [ip_diag,ip_diag,mulVec_mulVec,mulVec_mulVec,band_symm_adjoint hsym,dotProduct_comm]

lemma wOuter_left_stationary {j : ℕ} (π u v : Vec j) : π ᵥ* wOuter π u v = ip π (1:Vec j) u • (fun i => π i*v i) := by
  funext k
  simp only [wOuter,vecMul,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,ip,Pi.one_apply,one_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _; ring

structure WeightedPlane (j : ℕ) where
  π : Vec j
  v : Vec j
  z : Vec j
  ppos : ∀ i,0<π i
  psum : ∑ i,π i=1
  vmean : ip π (1:Vec j) v=0
  zmean : ip π (1:Vec j) z=0
  vv : ip π v v=1
  zz : ip π z z=1
  vz : ip π v z=0

namespace WeightedPlane
variable {j : ℕ} (F : WeightedPlane j)

def root : Mat j := wOuter F.π 1 1
def proj : Mat j := wOuter F.π F.v F.v+wOuter F.π F.z F.z
def rot : Mat j := wOuter F.π F.v F.z-wOuter F.π F.z F.v

def center : Mat j := 1-F.root

def sample (δ b : ℝ) : Mat j := F.root+δ • (F.center+b • F.rot)
def gen (a c θ : ℝ) : Mat j := a • F.center+c • F.proj+θ • F.rot

lemma zv : ip F.π F.z F.v=0 := by rw [ip_symm,F.vz]
lemma vmean' : ip F.π F.v (1:Vec j)=0 := by rw [ip_symm,F.vmean]
lemma zmean' : ip F.π F.z (1:Vec j)=0 := by rw [ip_symm,F.zmean]
lemma root_sq : F.root*F.root=F.root := by rw [root,wOuter_mul,ip_one_one _ F.psum,one_smul]
lemma proj_sq : F.proj*F.proj=F.proj := by
  simp [proj,Matrix.add_mul,Matrix.mul_add,wOuter_mul,F.vv,F.zz,F.vz,F.zv]
lemma rot_sq : F.rot*F.rot= -F.proj := by
  simp [rot,proj,Matrix.sub_mul,Matrix.mul_sub,wOuter_mul,F.vv,F.zz,F.vz,F.zv,neg_add_rev] <;> abel
lemma proj_rot : F.proj*F.rot=F.rot := by
  simp [proj,rot,Matrix.add_mul,Matrix.mul_sub,wOuter_mul,F.vv,F.zz,F.vz,F.zv]
lemma rot_proj : F.rot*F.proj=F.rot := by
  simp [proj,rot,Matrix.sub_mul,Matrix.mul_add,wOuter_mul,F.vv,F.zz,F.vz,F.zv] <;> abel
lemma root_proj : F.root*F.proj=0 := by simp [root,proj,Matrix.mul_add,wOuter_mul,F.vmean,F.zmean]
lemma proj_root : F.proj*F.root=0 := by simp [root,proj,Matrix.add_mul,wOuter_mul,F.vmean',F.zmean']
lemma root_rot : F.root*F.rot=0 := by simp [root,rot,Matrix.mul_sub,wOuter_mul,F.vmean,F.zmean]
lemma rot_root : F.rot*F.root=0 := by simp [root,rot,Matrix.sub_mul,wOuter_mul,F.vmean',F.zmean']
lemma center_proj : F.center*F.proj=F.proj ∧ F.proj*F.center=F.proj := by
  simp [center,Matrix.mul_sub,Matrix.sub_mul,F.root_proj,F.proj_root]
lemma center_rot : F.center*F.rot=F.rot ∧ F.rot*F.center=F.rot := by
  simp [center,Matrix.mul_sub,Matrix.sub_mul,F.root_rot,F.rot_root]
lemma root_eq : F.root=vecMulVec (1:Vec j) F.π := wOuter_one _

lemma root_action (u : Vec j) : F.root *ᵥ u=ip F.π (1:Vec j) u • (1:Vec j) := wOuter_action _ _ _ _
lemma rot_action (u : Vec j) : F.rot *ᵥ u=ip F.π F.z u • F.v-ip F.π F.v u • F.z := by rw [rot,sub_mulVec,wOuter_action,wOuter_action]
lemma proj_action (u : Vec j) : F.proj *ᵥ u=ip F.π F.v u • F.v+ip F.π F.z u • F.z := by rw [proj,add_mulVec,wOuter_action,wOuter_action]
lemma sample_action (δ b : ℝ) (u : Vec j) :
    F.sample δ b *ᵥ u=ip F.π (1:Vec j) u • (1:Vec j)+δ • (u-ip F.π (1:Vec j) u • (1:Vec j)+b • (ip F.π F.z u • F.v-ip F.π F.v u • F.z)) := by
  rw [sample,center,add_mulVec,smul_mulVec_assoc,add_mulVec,sub_mulVec,smul_mulVec_assoc,one_mulVec,F.root_action,F.rot_action]
lemma sample_one (δ b : ℝ) : F.sample δ b *ᵥ (1:Vec j)=1 := by
  simp [sample_action,ip_one_one _ F.psum,F.vmean',F.zmean']
lemma sample_v (δ b : ℝ) : F.sample δ b *ᵥ F.v=δ • (F.v-b • F.z) := by
  simp [sample_action,F.vmean,F.zv,F.vv,smul_neg,smul_sub,sub_eq_add_neg]
lemma sample_z (δ b : ℝ) : F.sample δ b *ᵥ F.z=δ • (F.z+b • F.v) := by
  simp [sample_action,F.zmean,F.zz,F.vz]

lemma root_stationary : F.π ᵥ* F.root=F.π := by
  rw [root,wOuter_left_stationary,ip_one_one _ F.psum,one_smul]; simp
lemma proj_stationary : F.π ᵥ* F.proj=0 := by simp [proj,vecMul_add,wOuter_left_stationary,F.vmean,F.zmean]
lemma rot_stationary : F.π ᵥ* F.rot=0 := by simp [rot,vecMul_sub,wOuter_left_stationary,F.vmean,F.zmean]
lemma vecMul_smul_right (a : ℝ) (A : Mat j) : F.π ᵥ* (a • A)=a • (F.π ᵥ* A) := by
  funext i; simp only [vecMul,dotProduct,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring
lemma sample_stationary (δ b : ℝ) : F.π ᵥ* F.sample δ b=F.π := by
  simp [sample,center,vecMul_add,F.vecMul_smul_right,vecMul_sub,F.root_stationary,F.rot_stationary]
lemma gen_row (a c θ : ℝ) : F.gen a c θ *ᵥ (1:Vec j)=0 := by
  simp [gen,center,add_mulVec,smul_mulVec_assoc,sub_mulVec,F.root_action,F.proj_action,F.rot_action,
    ip_one_one _ F.psum,F.vmean',F.zmean']
lemma gen_stationary (a c θ : ℝ) : F.π ᵥ* F.gen a c θ=0 := by
  simp [gen,center,vecMul_add,F.vecMul_smul_right,vecMul_sub,F.root_stationary,F.proj_stationary,F.rot_stationary]

lemma sample_null_DB (δ : ℝ) : diagonal F.π * F.sample δ 0=(F.sample δ 0)ᵀ*diagonal F.π := by
  rw [weighted_DB_iff]; intro i k
  by_cases h : i=k
  · subst k; rfl
  · simp [sample,center,F.root_eq,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,h,Ne.symm h,vecMulVec_apply]
    ring
lemma sample_nonDB (δ : ℝ) (hδ : δ≠0) : diagonal F.π*F.sample δ 1 ≠ (F.sample δ 1)ᵀ*diagonal F.π := by
  intro h
  have he := ip_DB F.π (F.sample δ 1) h F.v F.z
  rw [F.sample_v,F.sample_z,ip_smul_right,ip_smul_right,ip_add_right,ip_sub_right,one_smul,one_smul,F.vv,F.zz,F.vz,F.zv] at he
  apply hδ; linarith
lemma sample_spd (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (u : Vec j) (hu : u≠0) :
    0<u ⬝ᵥ (diagonal F.π * F.sample δ 0) *ᵥ u := by
  rw [← mulVec_mulVec,← ip_diag,F.sample_action,zero_smul,add_zero,ip_add_right,ip_smul_right,ip_smul_right,ip_sub_right,ip_smul_right,ip_symm F.π u 1]
  have hpos := ip_self_pos F.π u F.ppos hu
  have h1 := mul_pos hδ hpos
  have h2 := mul_nonneg (sub_nonneg.mpr hδ1.le) (mul_self_nonneg (ip F.π (1:Vec j) u))
  nlinarith

-- The compression on the sensor span, and the nonzero lag-two difference.
lemma sample_pair_eq (δ : ℝ) (u w : Vec j) (hu : ip F.π u F.z=0) (hw : ip F.π w F.z=0) :
    ip F.π u (F.sample δ 1 *ᵥ w)=ip F.π u (F.sample δ 0 *ᵥ w) := by
  have hw' : ip F.π F.z w=0 := by rw [ip_symm,hw]
  simp [sample_action,hw',ip_add_right,ip_sub_right,ip_smul_right,hu,← neg_smul]
lemma lag_two (δ : ℝ) (hδ : δ≠0) :
    ip F.π F.v (F.sample δ 1 *ᵥ (F.sample δ 1 *ᵥ F.v)) ≠
    ip F.π F.v (F.sample δ 0 *ᵥ (F.sample δ 0 *ᵥ F.v)) := by
  rw [F.sample_v,F.sample_v,one_smul,zero_smul,sub_zero,mulVec_smul,mulVec_smul,mulVec_sub,F.sample_v,F.sample_z,F.sample_v]
  simp [ip_smul_right,ip_sub_right,ip_add_right,F.vv,F.vz]
  intro h
  apply hδ; nlinarith
end WeightedPlane

end LF02
