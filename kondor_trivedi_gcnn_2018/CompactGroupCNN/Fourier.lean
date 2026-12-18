module

public import Mathlib

@[expose] public section

namespace CompactGroupCNN

variable {G : Type*} [Fintype G] [Group G] {n : ℕ}

def groupConv (f g : G → ℂ) (u : G) : ℂ :=
  ∑ v : G, f (u * v⁻¹) * g v

def fourierTransform (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (f : G → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ u : G, f u • ρ u

theorem fourierTransform_groupConv (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (f g : G → ℂ) :
    fourierTransform ρ (groupConv f g) = fourierTransform ρ f * fourierTransform ρ g := by
  classical
  simp only [fourierTransform, groupConv, Finset.sum_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight v)
    (fun x => (f (x * v⁻¹) * g v) • ρ x)]
  apply Finset.sum_congr rfl
  intro w _
  simp [map_mul, smul_smul, mul_comm, mul_assoc]

end CompactGroupCNN
