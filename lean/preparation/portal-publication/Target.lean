import Mathlib

/-- The nonempty fibers of the block map, in index order, are the blocks of
an ordered set partition. Every fiber has size congruent to the residue. -/
structure SaganSundaramQ67OrderedPartition (n d r : ℕ) where
  blockCount : ℕ
  blockCount_pos : 0 < blockCount
  blockOf : Fin n → Fin blockCount
  onto : Function.Surjective blockOf
  blockSize_mod : ∀ j : Fin blockCount,
    (Finset.univ.filter (fun i : Fin n => blockOf i = j)).card % d = r

/-- Coarsening groups consecutive blocks via a monotone surjection of their
index sets. The order is inherited from all ordered set partitions. -/
def saganSundaramQ67Refines {n d r : ℕ}
    (P Q : SaganSundaramQ67OrderedPartition n d r) : Prop :=
  ∃ f : Fin P.blockCount → Fin Q.blockCount,
    Monotone f ∧ Function.Surjective f ∧ ∀ i : Fin n, f (P.blockOf i) = Q.blockOf i

/-- The vertices of the order complex after removing the adjoined bottom
and the one-block top whenever it exists. -/
abbrev SaganSundaramQ67ProperPart (n d r : ℕ) :=
  {P : SaganSundaramQ67OrderedPartition n d r // 2 ≤ P.blockCount}

def saganSundaramQ67Chain {n d r : ℕ}
    (C : Finset (SaganSundaramQ67ProperPart n d r)) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C,
    saganSundaramQ67Refines P.val Q.val ∨ saganSundaramQ67Refines Q.val P.val

def saganSundaramQ67Facet {n d r : ℕ}
    (F : Finset (SaganSundaramQ67ProperPart n d r)) : Prop :=
  saganSundaramQ67Chain F ∧
    ∀ C : Finset (SaganSundaramQ67ProperPart n d r),
      saganSundaramQ67Chain C → F ⊆ C → C = F

/-- The Björner–Wachs facet ordering criterion for nonpure shellability. -/
noncomputable def saganSundaramQ67Shellable (n d r : ℕ) : Prop := by
  classical
  exact ∃ (m : ℕ) (F : Fin m → Finset (SaganSundaramQ67ProperPart n d r)),
    Function.Injective F ∧
    (∀ A, saganSundaramQ67Facet A ↔ ∃ i : Fin m, F i = A) ∧
    ∀ i j : Fin m, i < j →
      ∃ (k : Fin m) (v : SaganSundaramQ67ProperPart n d r),
        k < j ∧ v ∈ F j ∧
        (F i ∩ F j) ⊆ (F k ∩ F j) ∧
        F k ∩ F j = (F j).erase v

/-- Sagan and Sundaram, Question 6.7, second part. -/
def wishpool_target_prop : Prop :=
  ∀ n d r : ℕ, 1 < r → r < d → saganSundaramQ67Shellable n d r
