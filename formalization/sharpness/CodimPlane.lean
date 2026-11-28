import Sharpness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Matrix BigOperators
noncomputable section
namespace LF02

lemma ip_one_one {j : ℕ} (π : Vec j) (hs : ∑ i,π i=1) : ip π (1:Vec j) 1=1 := by
  simpa [ip] using hs

lemma ip_normalize {j : ℕ} (π u : Vec j) (hp : ∀ i,0<π i) (hu : u≠0) :
    ip π ((Real.sqrt (ip π u u))⁻¹ • u) ((Real.sqrt (ip π u u))⁻¹ • u)=1 := by
  have ht := ip_self_pos π u hp hu
  have hrt : Real.sqrt (ip π u u)≠0 := (Real.sqrt_pos.2 ht).ne'
  rw [ip_smul_left,ip_smul_right]
  have hs := Real.sq_sqrt ht.le
  rw [← hs]
  field_simp

-- Orthogonal complement obtained by rank-nullity of the finite pairing map.
lemma exists_weighted_orthogonal {j : ℕ} (π : Vec j) (U : Submodule ℝ (Vec j))
    (hU : Module.finrank ℝ U<j+2) : ∃ z : Vec j, z≠0 ∧ ∀ u ∈ U, ip π u z=0 := by
  classical
  let k := Module.finrank ℝ U
  let b := Module.finBasis ℝ U
  let M : Vec j →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun z i => ip π (b i : Vec j) z
      map_add' := by intro z w; funext i; exact ip_add_right π _ z w
      map_smul' := by intro c z; funext i; exact ip_smul_right π _ z c }
  have hr : Module.finrank ℝ (LinearMap.range M) ≤ k := by
    have h := Submodule.finrank_le (LinearMap.range M)
    rw [Module.finrank_pi,Fintype.card_fin] at h
    exact h
  have hd := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at hd
  have hr' : Module.finrank ℝ (LinearMap.range M) ≤ Module.finrank ℝ U := hr
  have hd' : Module.finrank ℝ (LinearMap.range M) + Module.finrank ℝ (LinearMap.ker M) = j+2 := hd
  have hk : 0<Module.finrank ℝ (LinearMap.ker M) := by omega
  obtain ⟨z,hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hk
  have hz0 : (z : Vec j)≠0 := by intro h; apply hz; exact Subtype.ext h
  have hb (i : Fin k) : ip π (b i : Vec j) z=0 := by
    have h := LinearMap.mem_ker.mp z.property
    exact congrFun h i
  refine ⟨z,hz0,?_⟩
  intro u hu
  let u' : U := ⟨u,hu⟩
  have he := congrArg (fun y : U => (y : Vec j)) (b.sum_repr u')
  have hrep : (∑ i : Fin k, (b.repr u' i) • (b i : Vec j))=u := by simpa using he
  rw [← hrep,ip_symm,ip_sum_right]
  apply Finset.sum_eq_zero
  intro i _
  rw [ip_smul_right,ip_symm π (z : Vec j),hb,mul_zero]

-- Existence of a normalized centered vector in the sensor span and an invisible orthogonal vector.
theorem codim_plane {j : ℕ} (hj : 0<j) {A : Type*} [Fintype A]
    (π : Vec j) (hp : ∀ i,0<π i) (hs : ∑ i,π i=1) (E : A → Vec j) (hE : SensorOK E (j+1)) :
    ∃ v z : Vec j, v ∈ Submodule.span ℝ (Set.range E) ∧
      ip π (1:Vec j) v=0 ∧ ip π (1:Vec j) z=0 ∧ ip π v v=1 ∧ ip π z z=1 ∧ ip π v z=0 ∧
      (∀ u ∈ Submodule.span ℝ (Set.range E), ip π u z=0) := by
  classical
  obtain ⟨a,i,k,hne⟩ : ∃ a : A, ∃ i k : Mode j, E a i ≠ E a k := by
    by_contra! h
    have he : (fun a => E a (0 : Mode j))=(fun a => E a (1 : Mode j)) := funext (fun a => h a 0 1)
    have hh := congrArg Fin.val (hE.2.2.1 he)
    simp at hh
  letI : Nonempty A := ⟨a⟩
  let U := Submodule.span ℝ (Set.range E)
  have h1 : (1:Vec j) ∈ U := one_mem_sensor_span E hE.2.1
  have hU : Module.finrank ℝ U<j+2 := by change Module.finrank ℝ (Submodule.span ℝ (Set.range E))<j+2; rw [hE.2.2.2]; omega
  obtain ⟨z0,hz0,hzU⟩ := exists_weighted_orthogonal π U hU
  let u := E a - ip π (1:Vec j) (E a) • (1:Vec j)
  have hu0 : u≠0 := by
    intro h
    have hi := congrFun h i
    have hk := congrFun h k
    simp [u] at hi hk
    apply hne; linarith
  have huU : u ∈ U := Submodule.sub_mem U (Submodule.subset_span ⟨a,rfl⟩) (Submodule.smul_mem U _ h1)
  have hum : ip π (1:Vec j) u=0 := by rw [show u=E a-ip π (1:Vec j) (E a) • (1:Vec j) from rfl,ip_sub_right,ip_smul_right,ip_one_one π hs,mul_one,sub_self]
  let v := (Real.sqrt (ip π u u))⁻¹ • u
  let z := (Real.sqrt (ip π z0 z0))⁻¹ • z0
  have hv : v ∈ U := Submodule.smul_mem U _ huU
  have hz (w : Vec j) (hw : w ∈ U) : ip π w z=0 := by
    change ip π w ((Real.sqrt (ip π z0 z0))⁻¹ • z0)=0
    rw [ip_smul_right,hzU w hw,mul_zero]
  refine ⟨v,z,hv,?_,hz 1 h1,ip_normalize π u hp hu0,ip_normalize π z0 hp hz0,hz v hv,hz⟩
  change ip π (1:Vec j) ((Real.sqrt (ip π u u))⁻¹ • u)=0
  rw [ip_smul_right,hum,mul_zero]

end LF02
#print axioms LF02.codim_plane
