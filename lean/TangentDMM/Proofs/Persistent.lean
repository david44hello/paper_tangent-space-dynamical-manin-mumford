-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Irreducible
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-! # A persistent coordinate basis for all forward images -/

@[expose] public section

namespace TangentDMM

/-- A finite descending family of choices which is never empty has a common member. -/
theorem persistent_choice {ι : Type*} [Finite ι] (p : ℕ → ι → Prop)
    (hex : ∀ n, ∃ b, p n b) (hstep : ∀ n b, p (n + 1) b → p n b) :
    ∃ b, ∀ n, p n b := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra! h
  choose t ht using h
  obtain ⟨b, hb⟩ := hex (Finset.univ.sup t)
  have mono {m n : ℕ} (hmn : m ≤ n) : p n b → p m b := by
    induction hmn with
    | refl => exact id
    | step _ ih => exact fun hh => ih (hstep _ _ hh)
  exact ht b (mono (Finset.le_sup (f := t) (Finset.mem_univ b)) hb)

/-- A dense family of witnesses, each admitting a choice from a finite list,
admits one common choice on a dense subfamily. -/
theorem dense_choice {X ι : Type*} [TopologicalSpace X] [Finite ι] {Y W : Set X}
    (hY : IsIrreducible Y) (hW : Y ⊆ closure W) (p : ι → X → Prop)
    (hex : ∀ x ∈ W, ∃ i, p i x) : ∃ i, Y ⊆ closure {x ∈ W | p i x} := by
  classical
  let f (i : ι) := {x ∈ W | p i x}
  have cover : W ⊆ ⋃ i, f i := by
    intro x hx
    obtain ⟨i, hi⟩ := hex x hx
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  have sub := hW.trans (closure_mono cover)
  rw [closure_iUnion_of_finite, ← Set.sUnion_range] at sub
  let t := (Set.finite_range (fun i => closure (f i))).toFinset
  have closed : ∀ Z ∈ t, IsClosed Z := by
    intro Z hZ
    obtain ⟨i, rfl⟩ := (Set.finite_range _).mem_toFinset.mp hZ
    exact isClosed_closure
  obtain ⟨Z, hZ, hle⟩ := isIrreducible_iff_sUnion_isClosed.mp hY t closed
    (by simpa only [t, Set.Finite.coe_toFinset] using sub)
  obtain ⟨i, rfl⟩ := (Set.finite_range _).mem_toFinset.mp hZ
  exact ⟨i, hle⟩

section Matrices

variable {K ι : Type*} [Field K] [Finite ι] {s : ℕ}

/-- Extract a nonzero maximal minor from the rank condition. -/
theorem full_rank_minor (A : Matrix ι (Fin s) K) (h : A.rank = s) :
    ∃ b : Fin s ↪ ι, (A.submatrix b id).det ≠ 0 := by
  classical
  obtain ⟨κ, f, hf, hs, hlin⟩ := exists_linearIndependent' K A.row
  let _ : Finite κ := Finite.of_injective f hf
  let _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hlin, hs, ← Matrix.rank_eq_finrank_span_row, h]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let b : Fin s ↪ ι := ⟨f ∘ e, hf.comp e.injective⟩
  have hrow : LinearIndependent K (A.submatrix b id).row := hlin.comp e e.injective
  exact ⟨b, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero⟩

/-- Under row scaling the surviving minors form a descending family. The
chosen rows retain both a nonzero determinant and nonzero step multipliers. -/
theorem persistent_minor (A : ℕ → Matrix ι (Fin s) K) (d : ℕ → ι → K)
    (hstep : ∀ n i j, A (n + 1) i j = d n i * A n i j)
    (hrank : ∀ n, ∃ b : Fin s ↪ ι, ((A n).submatrix b id).det ≠ 0) :
    ∃ b : Fin s ↪ ι, ∀ n, ((A n).submatrix b id).det ≠ 0 ∧ ∀ i, d n (b i) ≠ 0 := by
  have next (n : ℕ) (b : Fin s ↪ ι) :
      ((A (n + 1)).submatrix b id).det = (∏ i, d n (b i)) * ((A n).submatrix b id).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    exact hstep n (b i) j
  obtain ⟨b, hb⟩ := persistent_choice
    (fun n (b : Fin s ↪ ι) => ((A n).submatrix b id).det ≠ 0)
    hrank (fun n b hn => by
      rw [next] at hn
      exact right_ne_zero_of_mul hn)
  refine ⟨b, fun n => ⟨hb n, fun i => ?_⟩⟩
  have h := hb (n + 1)
  rw [next] at h
  exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h) i (Finset.mem_univ i)

end Matrices

theorem sec4_persistent_minor_proof {K : Type*} [Field K] {n s : ℕ} (M : Matrix (Fin n) (Fin s) K)
    (d : ℕ → Fin n → K)
    (hrank : ∀ k : ℕ, ∃ B : Fin s ↪ Fin n,
      ((Matrix.diagonal (fun i => ∏ j ∈ Finset.range k, d j i) * M).submatrix B id).det ≠ 0) :
    ∃ B : Fin s ↪ Fin n, ∀ k : ℕ,
      ((Matrix.diagonal (fun i => ∏ j ∈ Finset.range k, d j i) * M).submatrix B id).det ≠ 0 ∧
        ∀ i : Fin s, ∏ j ∈ Finset.range k, d j (B i) ≠ 0 := by
  let A (k : ℕ) := Matrix.diagonal (fun i => ∏ j ∈ Finset.range k, d j i) * M
  have hstep (k : ℕ) (i : Fin n) (j : Fin s) : A (k + 1) i j = d k i * A k i j := by
    simp only [A, Matrix.diagonal_mul, Finset.prod_range_succ, mul_comm _ (d k i), mul_assoc]
  obtain ⟨B, hB⟩ := persistent_minor A d hstep hrank
  refine ⟨B, fun k => ⟨(hB k).1, fun i => ?_⟩⟩
  exact Finset.prod_ne_zero_iff.mpr fun j _ => (hB j).2 i

/-- In the split differential setting a single coordinate projection works on
a dense subset of the given witnesses for every forward time. -/
theorem sec4_dense_persistent_minor_proof {K ι : Type*} [Field K] [Finite ι] {s : ℕ} {X : Type*}
    [TopologicalSpace X] {Y W : Set X} (hY : IsIrreducible Y) (hW : Y ⊆ closure W)
    (A : X → ℕ → Matrix ι (Fin s) K) (d : X → ℕ → ι → K)
    (hstep : ∀ x ∈ W, ∀ n i j, A x (n + 1) i j = d x n i * A x n i j)
    (hrank : ∀ x ∈ W, ∀ n, (A x n).rank = s) :
    ∃ b : Fin s ↪ ι, Y ⊆ closure {x ∈ W | ∀ n,
      ((A x n).submatrix b id).det ≠ 0 ∧ ∀ i, d x n (b i) ≠ 0} := by
  refine dense_choice hY hW _ fun x hx => persistent_minor (A x) (d x) (hstep x hx) ?_
  exact fun n => full_rank_minor _ (hrank x hx n)

end TangentDMM
