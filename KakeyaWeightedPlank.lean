import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Weighted planks for three-dimensional Kakeya

Statement of the unenlarged half-open mesh case of Lemma 3.3 in
*The Kakeya maximal conjecture in three dimensions* (September 23, 2026).
The endpoint reduction below is proved separately from the weighted estimate.
-/

open scoped BigOperators RealInnerProductSpace ENNReal

namespace KakeyaWeightedPlank

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Trace where
  intercept : Plane
  velocity : Plane

noncomputable def Trace.atTime (trace : Trace) (t : ℝ) : Plane :=
  trace.intercept + t • trace.velocity

structure Plank where
  center : Trace
  frame : Fin 2 → Plane
  orthonormal_frame : Orthonormal ℝ frame
  narrow : ℝ
  wide : ℝ

def Plank.width (plank : Plank) (j : Fin 2) : ℝ :=
  if j = 0 then plank.narrow else plank.wide

def Plank.ContainsTrace (plank : Plank) (δ : ℝ) (trace : Trace) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin 2,
    |⟪trace.atTime t - plank.center.atTime t, plank.frame j⟫| ≤
      plank.width j * δ

theorem abs_affine_le_of_endpoints (x y r t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : |x| ≤ r) (h₁ : |x + y| ≤ r) : |x + t * y| ≤ r := by
  have hleft : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc
    |x + t * y| = |(1 - t) * x + t * (x + y)| := by ring_nf
    _ ≤ |(1 - t) * x| + |t * (x + y)| := abs_add_le _ _
    _ = (1 - t) * |x| + t * |x + y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hleft, abs_of_nonneg ht.1]
    _ ≤ (1 - t) * r + t * r :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ hleft)
        (mul_le_mul_of_nonneg_left h₁ ht.1)
    _ = r := by ring

private theorem projected_displacement (plank : Plank) (trace : Trace)
    (t : ℝ) (j : Fin 2) :
    ⟪trace.atTime t - plank.center.atTime t, plank.frame j⟫ =
      ⟪trace.intercept - plank.center.intercept, plank.frame j⟫ +
      t * ⟪trace.velocity - plank.center.velocity, plank.frame j⟫ := by
  unfold Trace.atTime
  rw [show trace.intercept + t • trace.velocity -
      (plank.center.intercept + t • plank.center.velocity) =
      (trace.intercept - plank.center.intercept) +
        t • (trace.velocity - plank.center.velocity) by
    rw [smul_sub]
    abel]
  rw [inner_add_left, real_inner_smul_left]

theorem containsTrace_iff_endpoints (plank : Plank) (δ : ℝ) (trace : Trace) :
    plank.ContainsTrace δ trace ↔
      ∀ j : Fin 2,
        |⟪trace.atTime 0 - plank.center.atTime 0, plank.frame j⟫| ≤ plank.width j * δ ∧
        |⟪trace.atTime 1 - plank.center.atTime 1, plank.frame j⟫| ≤ plank.width j * δ := by
  constructor
  · intro h j
    exact ⟨h 0 (by constructor <;> norm_num) j, h 1 (by constructor <;> norm_num) j⟩
  · intro h t ht j
    obtain ⟨h₀, h₁⟩ := h j
    rw [projected_displacement] at h₀ h₁ ⊢
    simp only [zero_mul, add_zero] at h₀
    simp only [one_mul] at h₁
    exact abs_affine_le_of_endpoints _ _ _ t ht h₀ h₁

/-- A sheared ellipsoid written in time and spatial principal-axis coordinates.
Here the plank widths represent physical spatial semiaxes. -/
def InShearedEllipsoid (p : Plank) (mid timeRadius t : ℝ) (x : Plane) : Prop :=
  ((t - mid) / timeRadius) ^ 2 +
    (⟪x - p.center.atTime t, p.frame 0⟫ / p.narrow) ^ 2 +
    (⟪x - p.center.atTime t, p.frame 1⟫ / p.wide) ^ 2 ≤ 1

theorem abs_projection_le_of_mem_ellipsoid (p : Plank) (mid timeRadius t : ℝ) (x : Plane)
    (hpos : ∀ j, 0 < p.width j) (h : InShearedEllipsoid p mid timeRadius t x)
    (j : Fin 2) : |⟪x - p.center.atTime t, p.frame j⟫| ≤ p.width j := by
  have hsquare : (⟪x - p.center.atTime t, p.frame j⟫ / p.width j) ^ 2 ≤ 1 := by
    unfold InShearedEllipsoid at h
    fin_cases j
    · change (⟪x - p.center.atTime t, p.frame 0⟫ / p.narrow) ^ 2 ≤ 1
      nlinarith only [h, sq_nonneg ((t - mid) / timeRadius),
        sq_nonneg (⟪x - p.center.atTime t, p.frame 1⟫ / p.wide)]
    · change (⟪x - p.center.atTime t, p.frame 1⟫ / p.wide) ^ 2 ≤ 1
      nlinarith only [h, sq_nonneg ((t - mid) / timeRadius),
        sq_nonneg (⟪x - p.center.atTime t, p.frame 0⟫ / p.narrow)]
  have hquot : |⟪x - p.center.atTime t, p.frame j⟫ / p.width j| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mp hsquare
  rwa [abs_div, abs_of_pos (hpos j), div_le_iff₀ (hpos j), one_mul] at hquot

/-- A disk in a horizontal slice forces every spatial semiaxis of the
ellipsoid to be at least the disk radius. -/
theorem radius_le_width_of_disk (p : Plank) (mid timeRadius t radius : ℝ) (x : Plane)
    (hr : 0 ≤ radius) (hpos : ∀ j, 0 < p.width j)
    (hdisk : ∀ v : Plane, ‖v‖ ≤ radius → InShearedEllipsoid p mid timeRadius t (x + v))
    (j : Fin 2) : radius ≤ p.width j := by
  have h₁ : ‖radius • p.frame j‖ ≤ radius := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, p.orthonormal_frame.norm_eq_one]
  have h₂ : ‖(-radius) • p.frame j‖ ≤ radius := by
    simpa [neg_smul] using h₁
  have hup := abs_projection_le_of_mem_ellipsoid p mid timeRadius t _ hpos (hdisk _ h₁) j
  have hlo := abs_projection_le_of_mem_ellipsoid p mid timeRadius t _ hpos (hdisk _ h₂) j
  have hself : ⟪p.frame j, p.frame j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, p.orthonormal_frame.norm_eq_one]
    norm_num
  rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, hself, mul_one] at hup hlo
  linarith [(abs_le.mp hup).2, (abs_le.mp hlo).1]

/-- An enclosing ellipsoid meeting both endpoint times has time semiaxis
at least one half. -/
theorem half_le_timeRadius_of_endpoints (p : Plank) (mid timeRadius : ℝ)
    (x₀ x₁ : Plane) (hr : 0 < timeRadius)
    (h₀ : InShearedEllipsoid p mid timeRadius 0 x₀)
    (h₁ : InShearedEllipsoid p mid timeRadius 1 x₁) : 1 / 2 ≤ timeRadius := by
  have htime (t : ℝ) (x : Plane) (h : InShearedEllipsoid p mid timeRadius t x) :
      |t - mid| ≤ timeRadius := by
    unfold InShearedEllipsoid at h
    have hsquare : ((t - mid) / timeRadius) ^ 2 ≤ 1 := by
      nlinarith only [h, sq_nonneg (⟪x - p.center.atTime t, p.frame 0⟫ / p.narrow),
        sq_nonneg (⟪x - p.center.atTime t, p.frame 1⟫ / p.wide)]
    have habs : |(t - mid) / timeRadius| ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).mp hsquare
    rwa [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] at habs
  linarith [(abs_le.mp (htime 0 x₀ h₀)).1, (abs_le.mp (htime 1 x₁ h₁)).2]

/-- Convert physical semiaxes into mesh widths to enclose any trace whose
two endpoints lie in the ellipsoid. -/
theorem ellipsoid_endpoints_in_plank (p : Plank) (mid timeRadius D : ℝ) (trace : Trace)
    (hD : 0 < D) (hpos : ∀ j, 0 < p.width j)
    (h₀ : InShearedEllipsoid p mid timeRadius 0 (trace.atTime 0))
    (h₁ : InShearedEllipsoid p mid timeRadius 1 (trace.atTime 1)) :
    ({ p with narrow := p.narrow * D, wide := p.wide * D } : Plank).ContainsTrace D⁻¹ trace := by
  apply (containsTrace_iff_endpoints _ _ _).2
  intro j
  have hw : ({ p with narrow := p.narrow * D, wide := p.wide * D } : Plank).width j * D⁻¹ =
      p.width j := by
    unfold Plank.width
    split <;> rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hD), mul_one]
  rw [hw]
  exact ⟨abs_projection_le_of_mem_ellipsoid p mid timeRadius 0 _ hpos h₀ j,
    abs_projection_le_of_mem_ellipsoid p mid timeRadius 1 _ hpos h₁ j⟩

noncomputable def binTime {D : ℕ} (bin : Fin D) : ℝ :=
  ((bin.val : ℝ) + 1 / 2) / (D : ℝ)

/-- Spatial cell coordinates at the center of the marked time bin. The first
coordinate of the mesh cell is the time-bin index. -/
noncomputable def cellAt {D : ℕ} (trace : Trace) (bin : Fin D) : Fin D × ℤ × ℤ :=
  let t := binTime bin
  (bin, ⌊(D : ℝ) * trace.atTime t 0⌋, ⌊(D : ℝ) * trace.atTime t 1⌋)

noncomputable def occupiedCells {ι : Type*} {D : ℕ} (indices : Finset ι)
    (trace : ι → Trace) (marked : ι → Finset (Fin D)) : Finset (Fin D × ℤ × ℤ) :=
  indices.biUnion fun i => (marked i).image (cellAt (trace i))

/-- Open axis-aligned boxes in time and two spatial coordinates. -/
def shadingBox (lower : Fin 3 → ℝ) (side : ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun j => Set.Ioo (lower j) (lower j + side)

private theorem mem_shadingBox {lower x : Fin 3 → ℝ} {side : ℝ} :
    x ∈ shadingBox lower side ↔ ∀ j, lower j < x j ∧ x j < lower j + side := by
  simp [shadingBox, Set.mem_pi, Set.mem_Ioo]

private theorem volume_shadingBox (lower : Fin 3 → ℝ) (side : ℝ) :
    MeasureTheory.volume (shadingBox lower side) = ENNReal.ofReal side ^ 3 := by
  rw [shadingBox, Real.volume_pi_Ioo]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

noncomputable def chartPoint {D : ℕ} (trace : Trace) (bin : Fin D) : Fin 3 → ℝ :=
  ![binTime bin, trace.atTime (binTime bin) 0, trace.atTime (binTime bin) 1]

noncomputable def markedBox {D : ℕ} (trace : Trace) (bin : Fin D) : Set (Fin 3 → ℝ) :=
  shadingBox (fun j => chartPoint trace bin j - 1 / (4 * (D : ℝ))) (1 / (2 * (D : ℝ)))

/-- The coordinate Euclidean distance from a shading point to its marked
trace point is at most half the mesh spacing. -/
theorem markedBox_sqDist_le {D : ℕ} (trace : Trace) (bin : Fin D)
    {x : Fin 3 → ℝ} (hx : x ∈ markedBox trace bin) :
    (∑ j : Fin 3, (x j - chartPoint trace bin j) ^ 2) ≤ (1 / (2 * (D : ℝ))) ^ 2 := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt bin.isLt
  let r : ℝ := 1 / (4 * (D : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hside : 1 / (2 * (D : ℝ)) = 2 * r := by dsimp [r]; field_simp [ne_of_gt hD]; ring
  have hj (j : Fin 3) : (x j - chartPoint trace bin j) ^ 2 ≤ r ^ 2 := by
    obtain ⟨hl, hu⟩ := mem_shadingBox.mp hx j
    change chartPoint trace bin j - r < x j at hl
    change x j < chartPoint trace bin j - r + 1 / (2 * (D : ℝ)) at hu
    rw [hside] at hu
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hr, abs_le]
    constructor <;> linarith
  rw [hside, Fin.sum_univ_three]
  nlinarith only [hj 0, hj 1, hj 2, sq_nonneg r]

/-- Each marked cube is contained in the coordinate Euclidean tube about
the full trace segment, with radius half the mesh spacing. -/
theorem markedBox_in_traceTube {D : ℕ} (trace : Trace) (bin : Fin D)
    {x : Fin 3 → ℝ} (hx : x ∈ markedBox trace bin) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ j : Fin 3, (x j - (![t, trace.atTime t 0, trace.atTime t 1] : Fin 3 → ℝ) j) ^ 2) ≤
        (1 / (2 * (D : ℝ))) ^ 2 := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt bin.isLt
  have hbin : (bin.val : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt bin.isLt
  refine ⟨binTime bin, ⟨?_, ?_⟩, markedBox_sqDist_le trace bin hx⟩
  · unfold binTime
    positivity
  · unfold binTime
    rw [div_le_iff₀ hD, one_mul]
    linarith

noncomputable def cellLower {D : ℕ} (cell : Fin D × ℤ × ℤ) : Fin 3 → ℝ :=
  ![(cell.1.val : ℝ) / D, (cell.2.1 : ℝ) / D, (cell.2.2 : ℝ) / D]

noncomputable def enlargedCell {D : ℕ} (cell : Fin D × ℤ × ℤ) : Set (Fin 3 → ℝ) :=
  shadingBox (fun j => cellLower cell j - 1 / (4 * (D : ℝ))) (3 / (2 * (D : ℝ)))

private theorem center_in_cell {D : ℕ} (trace : Trace) (bin : Fin D) (j : Fin 3) :
    cellLower (cellAt trace bin) j ≤ chartPoint trace bin j ∧
      chartPoint trace bin j < cellLower (cellAt trace bin) j + 1 / (D : ℝ) := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt bin.isLt
  have hs (x : ℝ) : (⌊(D : ℝ) * x⌋ : ℝ) / D ≤ x ∧
      x < (⌊(D : ℝ) * x⌋ : ℝ) / D + 1 / (D : ℝ) := by
    constructor
    · rw [div_le_iff₀ hD]
      rw [mul_comm x]
      exact Int.floor_le ((D : ℝ) * x)
    · rw [← add_div, lt_div_iff₀ hD]
      rw [mul_comm x]
      exact Int.lt_floor_add_one ((D : ℝ) * x)
  fin_cases j
  · change (bin.val : ℝ) / D ≤ binTime bin ∧ binTime bin < (bin.val : ℝ) / D + 1 / (D : ℝ)
    unfold binTime
    constructor
    · exact div_le_div_of_nonneg_right (by linarith) hD.le
    · rw [← add_div]
      exact div_lt_div_of_pos_right (by linarith) hD
  · exact hs (trace.atTime (binTime bin) 0)
  · exact hs (trace.atTime (binTime bin) 1)

theorem markedBox_subset_enlargedCell {D : ℕ} (trace : Trace) (bin : Fin D) :
    markedBox trace bin ⊆ enlargedCell (cellAt trace bin) := by
  intro x hx
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt bin.isLt
  have hside : 1 / (2 * (D : ℝ)) = 2 * (1 / (4 * (D : ℝ))) := by field_simp [ne_of_gt hD]; ring
  have hcell : 3 / (2 * (D : ℝ)) = 1 / D + 2 * (1 / (4 * (D : ℝ))) := by field_simp [ne_of_gt hD]; ring
  apply mem_shadingBox.mpr
  intro j
  obtain ⟨hl, hu⟩ := mem_shadingBox.mp hx j
  obtain ⟨hc, hc'⟩ := center_in_cell trace bin j
  change cellLower (cellAt trace bin) j - 1 / (4 * (D : ℝ)) < x j ∧
    x j < cellLower (cellAt trace bin) j - 1 / (4 * (D : ℝ)) + 3 / (2 * (D : ℝ))
  change chartPoint trace bin j - 1 / (4 * (D : ℝ)) < x j at hl
  change x j < chartPoint trace bin j - 1 / (4 * (D : ℝ)) + 1 / (2 * (D : ℝ)) at hu
  constructor <;> linarith

theorem disjoint_markedBox_of_lt {D : ℕ} (trace : Trace) {s t : Fin D}
    (hst : s.val < t.val) : Disjoint (markedBox trace s) (markedBox trace t) := by
  rw [Set.disjoint_left]
  intro x hs ht
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
  have hstep : (s.val : ℝ) + 1 ≤ (t.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hst
  have htime : binTime s + 1 / (D : ℝ) ≤ binTime t := by
    unfold binTime
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  have hupper := (mem_shadingBox.mp hs 0).2
  have hlower := (mem_shadingBox.mp ht 0).1
  change x 0 < binTime s - 1 / (4 * (D : ℝ)) + 1 / (2 * (D : ℝ)) at hupper
  change binTime t - 1 / (4 * (D : ℝ)) < x 0 at hlower
  have hside : 1 / (2 * (D : ℝ)) ≤ 1 / (D : ℝ) :=
    one_div_le_one_div_of_le hD (by linarith)
  linarith

theorem measurableSet_markedBoxes {D : ℕ} (trace : Trace) (bins : Finset (Fin D)) :
    MeasurableSet (⋃ bin ∈ bins, markedBox trace bin) :=
  MeasurableSet.biUnion bins.countable_toSet fun _ _ =>
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioo

theorem volume_markedBoxes {D : ℕ} (trace : Trace) (bins : Finset (Fin D)) :
    volume (⋃ bin ∈ bins, markedBox trace bin) =
      bins.card * ENNReal.ofReal (1 / (2 * (D : ℝ))) ^ 3 := by
  rw [measure_biUnion_finset]
  · simp [markedBox, volume_shadingBox, nsmul_eq_mul]
  · intro i _ j _ hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_markedBox_of_lt trace h
    · exact (disjoint_markedBox_of_lt trace h).symm
  · intro i _
    exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioo

theorem volume_allMarkedBoxes_le {ι : Type*} {D : ℕ} (indices : Finset ι)
    (trace : ι → Trace) (marked : ι → Finset (Fin D)) :
    volume (⋃ i ∈ indices, ⋃ bin ∈ marked i, markedBox (trace i) bin) ≤
      (occupiedCells indices trace marked).card * ENNReal.ofReal (3 / (2 * (D : ℝ))) ^ 3 := by
  classical
  calc
    _ ≤ volume (⋃ cell ∈ occupiedCells indices trace marked, enlargedCell cell) := by
      apply measure_mono
      intro x hx
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨bin, hb, hx⟩ := Set.mem_iUnion₂.mp hx
      refine Set.mem_iUnion₂.mpr ⟨cellAt (trace i) bin, ?_, markedBox_subset_enlargedCell _ _ hx⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨bin, hb, rfl⟩⟩
    _ ≤ ∑ cell ∈ occupiedCells indices trace marked, volume (enlargedCell cell) :=
      measure_biUnion_finset_le _ _
    _ = _ := by simp [enlargedCell, volume_shadingBox, nsmul_eq_mul]

theorem cellAt_injective {D : ℕ} (trace : Trace) :
    Function.Injective (cellAt (D := D) trace) := by
  intro s t h
  exact congrArg Prod.fst h

theorem card_marked_le_card_occupied {ι : Type*} {D : ℕ}
    (indices : Finset ι) (trace : ι → Trace) (marked : ι → Finset (Fin D))
    {i : ι} (hi : i ∈ indices) :
    (marked i).card ≤ (occupiedCells indices trace marked).card := by
  classical
  rw [← Finset.card_image_of_injective (marked i) (cellAt_injective (trace i))]
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩

/-- A crude incidence estimate that also applies to bounded resolutions
once the total index weight is bounded by the widest planks. -/
theorem weighted_incidence_le_total_mass_mul_cells {ι : Type*} {D : ℕ}
    (indices : Finset ι) (trace : ι → Trace) (marked : ι → Finset (Fin D))
    (weight : ι → ℝ) (hweight : ∀ i ∈ indices, 0 ≤ weight i) :
    (∑ i ∈ indices, weight i * ((marked i).card : ℝ)) ≤
      (∑ i ∈ indices, weight i) * ((occupiedCells indices trace marked).card : ℝ) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hcard : ((marked i).card : ℝ) ≤ ((occupiedCells indices trace marked).card : ℝ) := by
    exact_mod_cast card_marked_le_card_occupied indices trace marked hi
  exact mul_le_mul_of_nonneg_left hcard (hweight i hi)

noncomputable def plankMass {ι : Type*} (indices : Finset ι) (trace : ι → Trace)
    (weight : ι → ℝ) (δ : ℝ) (plank : Plank) : ℝ := by
  classical
  exact ∑ i ∈ indices.filter (fun i => plank.ContainsTrace δ (trace i)), weight i

/-- The plank mass can be computed with endpoint tests on the original
indices, retaining every weight even when traces coincide. -/
theorem plankMass_eq_endpoint_sum {ι : Type*} (indices : Finset ι) (trace : ι → Trace)
    (weight : ι → ℝ) (δ : ℝ) (plank : Plank) :
    plankMass indices trace weight δ plank =
      (by
        classical
        exact ∑ i ∈ indices.filter (fun i => ∀ j : Fin 2,
          |⟪(trace i).atTime 0 - plank.center.atTime 0, plank.frame j⟫| ≤ plank.width j * δ ∧
          |⟪(trace i).atTime 1 - plank.center.atTime 1, plank.frame j⟫| ≤ plank.width j * δ), weight i) := by
  classical
  unfold plankMass
  congr 1
  ext i
  simp only [Finset.mem_filter, containsTrace_iff_endpoints]

private theorem sum_biUnion_le {ι κ : Type*} [DecidableEq ι] (cover : Finset κ)
    (hit : κ → Finset ι) (weight : ι → ℝ)
    (hweight : ∀ i ∈ cover.biUnion hit, 0 ≤ weight i) :
    (∑ i ∈ cover.biUnion hit, weight i) ≤ ∑ p ∈ cover, ∑ i ∈ hit p, weight i := by
  classical
  induction cover using Finset.induction_on with
  | empty => simp
  | @insert p remaining hp ih =>
    rw [Finset.biUnion_insert] at hweight ⊢
    rw [Finset.sum_insert hp]
    have hinter : 0 ≤ ∑ i ∈ hit p ∩ remaining.biUnion hit, weight i :=
      Finset.sum_nonneg fun i hi =>
        hweight i (Finset.mem_union_left _ (Finset.mem_inter.mp hi).1)
    have hunion := Finset.sum_union_inter (s₁ := hit p) (s₂ := remaining.biUnion hit) (f := weight)
    have hrest := ih fun i hi => hweight i (Finset.mem_union_right _ hi)
    linarith

/-- A finite plank cover controls weighted mass. The planks may overlap, and
indices with equal traces are counted individually. -/
theorem mass_le_sum_plankMass_of_cover {ι κ : Type*}
    (indices selected : Finset ι) (hselected : selected ⊆ indices)
    (trace : ι → Trace) (weight : ι → ℝ) (δ : ℝ)
    (cover : Finset κ) (plank : κ → Plank)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i)
    (hcover : ∀ i ∈ selected, ∃ p ∈ cover, (plank p).ContainsTrace δ (trace i)) :
    (∑ i ∈ selected, weight i) ≤ ∑ p ∈ cover, plankMass indices trace weight δ (plank p) := by
  classical
  let hit := fun p => indices.filter (fun i => (plank p).ContainsTrace δ (trace i))
  have hsub : selected ⊆ cover.biUnion hit := by
    intro i hi
    obtain ⟨p, hp, hpi⟩ := hcover i hi
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hselected hi, hpi⟩⟩
  have hnonneg : ∀ i ∈ cover.biUnion hit, 0 ≤ weight i := by
    intro i hi
    obtain ⟨p, _, hpi⟩ := Finset.mem_biUnion.mp hi
    exact hweight i (Finset.mem_filter.mp hpi).1
  calc
    (∑ i ∈ selected, weight i) ≤ ∑ i ∈ cover.biUnion hit, weight i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnonneg i hi)
    _ ≤ ∑ p ∈ cover, ∑ i ∈ hit p, weight i :=
      sum_biUnion_le cover hit weight hnonneg
    _ = ∑ p ∈ cover, plankMass indices trace weight δ (plank p) := rfl

/-- The labels record integer bins at both endpoint times in both frame axes. -/
abbrev EndpointLabels (M : ℕ) :=
  Fin 2 → Fin 2 → ↥(Finset.Icc (-(M : ℤ)) (M : ℤ))

private noncomputable def clippedEndpointPlank (p : Plank) (D : ℝ) {M : ℕ}
    (labels : EndpointLabels M) : Plank :=
  let shift := fun (endpoint : Fin 2) (j : Fin 2) =>
    if D < p.width j then ((labels endpoint j).val : ℝ) else 0
  let offset := fun endpoint => ∑ j : Fin 2, shift endpoint j • p.frame j
  let start := p.center.atTime 0 + offset 0
  let finish := p.center.atTime 1 + offset 1
  { p with
    center := ⟨start, finish - start⟩
    narrow := min p.narrow D
    wide := min p.wide D }

private theorem clippedEndpointPlank_width (p : Plank) (D : ℝ) {M : ℕ}
    (labels : EndpointLabels M) (j : Fin 2) :
    (clippedEndpointPlank p D labels).width j = min (p.width j) D := by
  unfold Plank.width clippedEndpointPlank
  split <;> rfl

private theorem clippedEndpointPlank_projection (p : Plank) (D : ℝ) {M : ℕ}
    (labels : EndpointLabels M) (trace : Trace) (endpoint j : Fin 2) :
    ⟪trace.atTime (endpoint.val : ℝ) -
      (clippedEndpointPlank p D labels).center.atTime (endpoint.val : ℝ), p.frame j⟫ =
    ⟪trace.atTime (endpoint.val : ℝ) - p.center.atTime (endpoint.val : ℝ), p.frame j⟫ -
      (if D < p.width j then ((labels endpoint j).val : ℝ) else 0) := by
  have endpointCenter :
      (clippedEndpointPlank p D labels).center.atTime (endpoint.val : ℝ) =
        p.center.atTime (endpoint.val : ℝ) +
          ∑ k : Fin 2, (if D < p.width k then ((labels endpoint k).val : ℝ) else 0) • p.frame k := by
    fin_cases endpoint <;> simp [clippedEndpointPlank, Trace.atTime]
  rw [endpointCenter, sub_add_eq_sub_sub, inner_sub_left]
  rw [p.orthonormal_frame.inner_left_fintype]
  simp

/-- Partition both endpoint projections in each oversized direction into
unit bins. Recentering the two endpoints independently gives another affine
center, so the endpoint tests imply containment at every chart time. -/
theorem exists_clippedEndpointPlank (p : Plank) (D : ℝ) (M : ℕ) (trace : Trace)
    (hD : 0 < D) (htrace : p.ContainsTrace D⁻¹ trace)
    (hbound : ∀ endpoint j : Fin 2,
      |⟪trace.atTime (endpoint.val : ℝ) - p.center.atTime (endpoint.val : ℝ), p.frame j⟫| ≤ (M : ℝ)) :
    ∃ labels : EndpointLabels M, (clippedEndpointPlank p D labels).ContainsTrace D⁻¹ trace := by
  let x := fun (endpoint j : Fin 2) =>
    ⟪trace.atTime (endpoint.val : ℝ) - p.center.atTime (endpoint.val : ℝ), p.frame j⟫
  let labels : EndpointLabels M := fun e j =>
    ⟨⌊x e j⌋, by
      apply Finset.mem_Icc.mpr
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hbound e j)
      constructor
      · apply Int.le_floor.mpr
        simpa only [Int.cast_neg, Int.cast_natCast] using hlo
      · have h := (Int.floor_le (x e j)).trans hhi
        exact_mod_cast h⟩
  refine ⟨labels, (containsTrace_iff_endpoints _ _ _).2 (fun j => ?_)⟩
  have hend (endpoint : Fin 2) :
      |⟪trace.atTime (endpoint.val : ℝ) -
        (clippedEndpointPlank p D labels).center.atTime (endpoint.val : ℝ), p.frame j⟫| ≤
        (clippedEndpointPlank p D labels).width j * D⁻¹ := by
    rw [clippedEndpointPlank_projection, clippedEndpointPlank_width]
    by_cases h : D < p.width j
    · rw [if_pos h, min_eq_right h.le, mul_inv_cancel₀ (ne_of_gt hD)]
      change |x endpoint j - (⌊x endpoint j⌋ : ℝ)| ≤ 1
      exact abs_le.mpr ⟨by linarith [Int.floor_le (x endpoint j)],
        by linarith [Int.lt_floor_add_one (x endpoint j)]⟩
    · rw [if_neg h, sub_zero, min_eq_left (le_of_not_gt h)]
      apply htrace _ _ j
      fin_cases endpoint <;> norm_num
  exact ⟨by simpa using hend 0, by simpa using hend 1⟩

/-- The plank hypothesis up to width `D` extends to oversized planks, with
a constant depending only on the uniform bound on relative endpoint positions. -/
theorem plankMass_le_of_clippedEndpointPlanks {ι : Type*}
    (indices : Finset ι) (trace : ι → Trace) (weight : ι → ℝ)
    (D A : ℝ) (M : ℕ) (p : Plank)
    (hD : 1 ≤ D) (hA : 0 ≤ A)
    (hnarrow : 1 ≤ p.narrow) (hwide : p.narrow ≤ p.wide)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i)
    (hbound : ∀ i ∈ indices, ∀ endpoint j : Fin 2,
      |⟪(trace i).atTime (endpoint.val : ℝ) -
        p.center.atTime (endpoint.val : ℝ), p.frame j⟫| ≤ (M : ℝ))
    (hmass : ∀ q : Plank, 1 ≤ q.narrow → q.narrow ≤ q.wide → q.wide ≤ D →
      plankMass indices trace weight D⁻¹ q ≤ A * q.narrow * q.wide) :
    plankMass indices trace weight D⁻¹ p ≤
      (Fintype.card (EndpointLabels M) : ℝ) * (A * p.narrow * p.wide) := by
  classical
  let selected := indices.filter (fun i => p.ContainsTrace D⁻¹ (trace i))
  let cover := (Finset.univ : Finset (EndpointLabels M))
  let plank := clippedEndpointPlank p D (M := M)
  have hcover : ∀ i ∈ selected, ∃ k ∈ cover, (plank k).ContainsTrace D⁻¹ (trace i) := by
    intro i hi
    obtain ⟨hi', hpi⟩ := Finset.mem_filter.mp hi
    obtain ⟨k, hk⟩ := exists_clippedEndpointPlank p D M (trace i)
      (by linarith) hpi (hbound i hi')
    exact ⟨k, Finset.mem_univ _, hk⟩
  calc
    plankMass indices trace weight D⁻¹ p = ∑ i ∈ selected, weight i := rfl
    _ ≤ ∑ k ∈ cover, plankMass indices trace weight D⁻¹ (plank k) :=
      mass_le_sum_plankMass_of_cover indices selected (Finset.filter_subset _ _)
        trace weight D⁻¹ cover plank hweight hcover
    _ ≤ ∑ _k ∈ cover, A * p.narrow * p.wide := by
      apply Finset.sum_le_sum
      intro k _
      have hmin : 1 ≤ min p.narrow D := le_min hnarrow hD
      refine (hmass (plank k) hmin (min_le_min_right D hwide) (min_le_right _ _)).trans ?_
      change A * min p.narrow D * min p.wide D ≤ A * p.narrow * p.wide
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hA) (min_le_left _ _)
        (le_trans (by norm_num) (le_min (hnarrow.trans hwide) hD))
        (mul_nonneg hA (le_trans (by norm_num) hnarrow))
    _ = _ := by simp [cover, nsmul_eq_mul]

/-- The plank hypothesis controls the total index weight on any bounded
chart by a constant times `A * D²`. -/
theorem totalMass_le_of_boundedChart (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type} (indices : Finset ι) (trace : ι → Trace) (weight : ι → ℝ) (D A : ℝ),
        1 ≤ D → 0 ≤ A →
        (∀ i ∈ indices, ‖(trace i).intercept‖ ≤ R ∧ ‖(trace i).velocity‖ ≤ R) →
        (∀ i ∈ indices, 0 ≤ weight i) →
        (∀ p : Plank, 1 ≤ p.narrow → p.narrow ≤ p.wide → p.wide ≤ D →
          plankMass indices trace weight D⁻¹ p ≤ A * p.narrow * p.wide) →
        (∑ i ∈ indices, weight i) ≤ C * A * D ^ 2 := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (2 * R))
  have hMone : 1 ≤ (M : ℝ) := (le_max_left _ _).trans hM
  have hMchart : 2 * R ≤ (M : ℝ) := (le_max_right _ _).trans hM
  have hMpos : 0 < (M : ℝ) := by linarith
  let zeroLabel : ↥(Finset.Icc (-(M : ℤ)) (M : ℤ)) := ⟨0, by simp⟩
  letI : Nonempty (EndpointLabels M) := ⟨fun _ _ => zeroLabel⟩
  refine ⟨(Fintype.card (EndpointLabels M) : ℝ) * (M : ℝ) ^ 2, by positivity, ?_⟩
  intro ι indices trace weight D A hD hA hchart hweight hmass
  have hDpos : 0 < D := by linarith
  let frame := EuclideanSpace.basisFun (Fin 2) ℝ
  let p : Plank := ⟨⟨0, 0⟩, frame, frame.orthonormal, M * D, M * D⟩
  have hproj (i : ι) (hi : i ∈ indices) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (j : Fin 2) : |⟪(trace i).atTime t - p.center.atTime t, p.frame j⟫| ≤ (M : ℝ) := by
    change |⟪(trace i).atTime t - (0 + t • 0), frame j⟫| ≤ (M : ℝ)
    rw [smul_zero, add_zero, sub_zero]
    have hnorm := abs_real_inner_le_norm ((trace i).atTime t) (frame j)
    rw [frame.norm_eq_one, mul_one] at hnorm
    refine hnorm.trans ?_
    obtain ⟨hintercept, hvelocity⟩ := hchart i hi
    calc
      ‖(trace i).atTime t‖ ≤ ‖(trace i).intercept‖ + t * ‖(trace i).velocity‖ := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
          norm_add_le (trace i).intercept (t • (trace i).velocity)
      _ ≤ R + R := add_le_add hintercept
        ((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hvelocity))
      _ ≤ (M : ℝ) := by linarith
  have hall : ∀ i ∈ indices, p.ContainsTrace D⁻¹ (trace i) := by
    intro i hi t ht j
    have hwidth : p.width j * D⁻¹ = (M : ℝ) := by
      unfold Plank.width
      change (if j = 0 then (M : ℝ) * D else (M : ℝ) * D) * D⁻¹ = (M : ℝ)
      simp only [ite_self, mul_assoc, mul_inv_cancel₀ (ne_of_gt hDpos), mul_one]
    rw [hwidth]
    exact hproj i hi t ht j
  have hp : 1 ≤ p.narrow := by
    change 1 ≤ (M : ℝ) * D
    nlinarith
  have hpMass := plankMass_le_of_clippedEndpointPlanks indices trace weight D A M p hD hA
    hp (by rfl) hweight
    (fun i hi endpoint j => hproj i hi _ (by fin_cases endpoint <;> norm_num) j) hmass
  have hfilter : indices.filter (fun i => p.ContainsTrace D⁻¹ (trace i)) = indices :=
    Finset.filter_eq_self.mpr hall
  unfold plankMass at hpMass
  rw [hfilter] at hpMass
  calc
    (∑ i ∈ indices, weight i) ≤ _ := hpMass
    _ = _ := by dsimp [p]; ring

/-- Lemma 3.3 on the bounded range `1 ≤ D ≤ Dmax`. The constant may
depend on the cutoff. No lower density hypothesis on the marks is needed. -/
theorem weightedSetEstimate_boundedResolution (R Dmax : ℝ) (hmax : 1 ≤ Dmax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type} {D : ℕ} (indices : Finset ι) (trace : ι → Trace)
        (marked : ι → Finset (Fin D)) (weight : ι → ℝ) (A ε : ℝ),
        1 ≤ (D : ℝ) → (D : ℝ) ≤ Dmax → 0 ≤ A → 0 ≤ ε →
        (∀ i ∈ indices, ‖(trace i).intercept‖ ≤ R ∧ ‖(trace i).velocity‖ ≤ R) →
        (∀ i ∈ indices, 0 ≤ weight i) →
        (∀ p : Plank, 1 ≤ p.narrow → p.narrow ≤ p.wide → p.wide ≤ (D : ℝ) →
          plankMass indices trace weight ((D : ℝ)⁻¹) p ≤ A * p.narrow * p.wide) →
        (∑ i ∈ indices, weight i * ((marked i).card : ℝ)) ≤
          C * A * (D : ℝ) ^ ε * ((occupiedCells indices trace marked).card : ℝ) := by
  obtain ⟨C, hC, hmass⟩ := totalMass_le_of_boundedChart R
  have hmaxpos : 0 < Dmax := by linarith
  refine ⟨C * Dmax ^ 2, by positivity, ?_⟩
  intro ι D indices trace marked weight A ε hD hcut hA hε hchart hweight hplank
  have hscale : 1 ≤ (D : ℝ) ^ ε := Real.one_le_rpow hD hε
  have hDsq : (D : ℝ) ^ 2 ≤ Dmax ^ 2 := by nlinarith
  have hCA : 0 ≤ C * A := mul_nonneg hC.le hA
  have hCAD : 0 ≤ C * A * Dmax ^ 2 := mul_nonneg hCA (sq_nonneg Dmax)
  calc
    _ ≤ (∑ i ∈ indices, weight i) * ((occupiedCells indices trace marked).card : ℝ) :=
      weighted_incidence_le_total_mass_mul_cells indices trace marked weight hweight
    _ ≤ (C * A * (D : ℝ) ^ 2) * ((occupiedCells indices trace marked).card : ℝ) :=
      mul_le_mul_of_nonneg_right
        (hmass indices trace weight D A hD hA hchart hweight hplank) (by positivity)
    _ ≤ (C * A * Dmax ^ 2) * ((occupiedCells indices trace marked).card : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDsq hCA) (by positivity)
    _ ≤ (C * A * Dmax ^ 2 * (D : ℝ) ^ ε) * ((occupiedCells indices trace marked).card : ℝ) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCAD hscale) (by positivity)
    _ = _ := by ring

/-- If a cluster of tubes fits into admissible planks with a total physical
cross-sectional width product comparable to the enclosing volume, the plank
mass hypothesis gives the weighted convex-clustering inequality. Here
`selected` is the set of indices of tubes contained in the convex body. -/
theorem convexClustering_of_plank_cover {ι κ : Type*}
    (indices selected : Finset ι) (hselected : selected ⊆ indices)
    (trace : ι → Trace) (weight tubeVolume : ι → ℝ) (D A B L convexVolume : ℝ)
    (hD : 0 < D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (cover : Finset κ) (plank : κ → Plank)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i)
    (hcover : ∀ i ∈ selected, ∃ p ∈ cover, (plank p).ContainsTrace D⁻¹ (trace i))
    (hmass : ∀ p ∈ cover,
      plankMass indices trace weight D⁻¹ (plank p) ≤ A * (plank p).narrow * (plank p).wide)
    (harea : (∑ p ∈ cover, (plank p).narrow * (plank p).wide) ≤ B * convexVolume * D ^ 2)
    (htube : ∀ i ∈ selected, tubeVolume i ≤ L / D ^ 2) :
    (∑ i ∈ selected, weight i * tubeVolume i) ≤ L * A * B * convexVolume := by
  have hsum : (∑ i ∈ selected, weight i) ≤ A * (B * convexVolume * D ^ 2) := calc
    _ ≤ ∑ p ∈ cover, plankMass indices trace weight D⁻¹ (plank p) :=
      mass_le_sum_plankMass_of_cover indices selected hselected trace weight D⁻¹
        cover plank hweight hcover
    _ ≤ ∑ p ∈ cover, A * ((plank p).narrow * (plank p).wide) :=
      Finset.sum_le_sum fun p hp => by simpa only [mul_assoc] using hmass p hp
    _ = A * (∑ p ∈ cover, (plank p).narrow * (plank p).wide) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left harea hA
  calc
    (∑ i ∈ selected, weight i * tubeVolume i) ≤ ∑ i ∈ selected, weight i * (L / D ^ 2) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (htube i hi) (hweight i (hselected hi))
    _ = (∑ i ∈ selected, weight i) * (L / D ^ 2) := by rw [Finset.sum_mul]
    _ ≤ (A * (B * convexVolume * D ^ 2)) * (L / D ^ 2) :=
      mul_le_mul_of_nonneg_right hsum (div_nonneg hL (sq_nonneg D))
    _ = _ := by field_simp [ne_of_gt hD]; ring

/-- Weighted clustering for a nonempty family enclosed by a sheared
ellipsoid. The volume comparison for the enclosing ellipsoid is supplied as
`hvolume`; the time and spatial semiaxis lower bounds are derived from the
endpoint disks. The uniform bound on physical spatial widths controls the
cost of clipping oversized planks. -/
theorem convexClustering_of_ellipsoid {ι : Type*}
    (indices selected : Finset ι) (hselected : selected ⊆ indices)
    (hnonempty : selected.Nonempty) (trace : ι → Trace) (weight tubeVolume : ι → ℝ)
    (p : Plank) (D A B L convexVolume mid timeRadius : ℝ) (M : ℕ)
    (hD : 1 ≤ D) (hA : 0 ≤ A) (hL : 0 ≤ L) (htime : 0 < timeRadius)
    (hnarrow : 0 < p.narrow) (horder : p.narrow ≤ p.wide)
    (hwide : p.wide ≤ (M : ℝ))
    (hweight : ∀ i ∈ indices, 0 ≤ weight i)
    (hdisks : ∀ i ∈ selected, ∀ v : Plane, ‖v‖ ≤ D⁻¹ →
      InShearedEllipsoid p mid timeRadius 0 ((trace i).atTime 0 + v) ∧
      InShearedEllipsoid p mid timeRadius 1 ((trace i).atTime 1 + v))
    (hvolume : timeRadius * p.narrow * p.wide ≤ B * convexVolume)
    (hmass : ∀ q : Plank, 1 ≤ q.narrow → q.narrow ≤ q.wide → q.wide ≤ D →
      plankMass indices trace weight D⁻¹ q ≤ A * q.narrow * q.wide)
    (htube : ∀ i ∈ selected, tubeVolume i ≤ L / D ^ 2) :
    (∑ i ∈ selected, weight i * tubeVolume i) ≤
      L * A * (2 * (Fintype.card (EndpointLabels M) : ℝ) * B) * convexVolume := by
  classical
  have hDpos : 0 < D := by linarith
  have hpos (j : Fin 2) : 0 < p.width j := by
    unfold Plank.width
    split
    · exact hnarrow
    · exact hnarrow.trans_le horder
  have endpoints (i : ι) (hi : i ∈ selected) :
      InShearedEllipsoid p mid timeRadius 0 ((trace i).atTime 0) ∧
      InShearedEllipsoid p mid timeRadius 1 ((trace i).atTime 1) := by
    simpa only [add_zero] using hdisks i hi 0 (by simp [inv_nonneg.mpr hDpos.le])
  obtain ⟨i, hi⟩ := hnonempty
  have hhalf := half_le_timeRadius_of_endpoints p mid timeRadius _ _ htime
    (endpoints i hi).1 (endpoints i hi).2
  have hwidth : D⁻¹ ≤ p.narrow := by
    simpa only [Plank.width, if_pos rfl] using
      radius_le_width_of_disk p mid timeRadius 0 D⁻¹ ((trace i).atTime 0)
        (inv_nonneg.mpr hDpos.le) hpos (fun v hv => (hdisks i hi v hv).1) 0
  have harea : p.narrow * p.wide ≤ 2 * (B * convexVolume) := by
    have hprod : 0 ≤ p.narrow * p.wide := mul_nonneg hnarrow.le (hnarrow.le.trans horder)
    have h := mul_le_mul_of_nonneg_right hhalf hprod
    nlinarith only [h, hvolume]
  let q : Plank := { p with narrow := p.narrow * D, wide := p.wide * D }
  let cover := (Finset.univ : Finset (EndpointLabels M))
  let clipped := clippedEndpointPlank q D (M := M)
  have hqlo : 1 ≤ q.narrow := by
    change 1 ≤ p.narrow * D
    simpa only [inv_mul_cancel₀ (ne_of_gt hDpos)] using
      mul_le_mul_of_nonneg_right hwidth hDpos.le
  have hqord : q.narrow ≤ q.wide := mul_le_mul_of_nonneg_right horder hDpos.le
  refine convexClustering_of_plank_cover indices selected hselected trace weight tubeVolume
    D A (2 * (Fintype.card (EndpointLabels M) : ℝ) * B) L convexVolume hDpos hA hL
    cover clipped hweight ?_ ?_ ?_ htube
  · intro k hk
    have hq := ellipsoid_endpoints_in_plank p mid timeRadius D (trace k) hDpos hpos
      (endpoints k hk).1 (endpoints k hk).2
    obtain ⟨label, hl⟩ := exists_clippedEndpointPlank q D M (trace k) hDpos hq (by
      intro e j
      have haxis : p.width j ≤ (M : ℝ) := by
        unfold Plank.width
        split
        · exact horder.trans hwide
        · exact hwide
      refine le_trans ?_ haxis
      apply abs_projection_le_of_mem_ellipsoid p mid timeRadius _ _ hpos
      fin_cases e
      · simpa using (endpoints k hk).1
      · simpa using (endpoints k hk).2)
    exact ⟨label, Finset.mem_univ _, hl⟩
  · intro label _
    exact hmass (clipped label) (le_min hqlo hD) (min_le_min_right D hqord) (min_le_right _ _)
  · have hcap : min q.narrow D * min q.wide D ≤ q.narrow * q.wide :=
      mul_le_mul (min_le_left _ _) (min_le_left _ _)
        (le_min (by linarith) hDpos.le) (by linarith)
    calc
      (∑ label ∈ cover, (clipped label).narrow * (clipped label).wide) =
          (Fintype.card (EndpointLabels M) : ℝ) * (min q.narrow D * min q.wide D) := by
        simp [cover, clipped, clippedEndpointPlank, nsmul_eq_mul]
      _ ≤ (Fintype.card (EndpointLabels M) : ℝ) * (q.narrow * q.wide) :=
        mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = (Fintype.card (EndpointLabels M) : ℝ) * (D ^ 2 * (p.narrow * p.wide)) := by
        dsimp [q]
        ring
      _ ≤ (Fintype.card (EndpointLabels M) : ℝ) * (D ^ 2 * (2 * (B * convexVolume))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left harea (sq_nonneg D)) (by positivity)
      _ = _ := by ring

/-- Cancel the common ball-volume scale when transferring a weighted shading
volume bound to an incidence bound. The geometric volume comparisons are
explicit hypotheses. -/
theorem incidence_le_of_shading_bounds {ι : Type*} {D : ℕ}
    (indices : Finset ι) (trace : ι → Trace) (marked : ι → Finset (Fin D))
    (weight shadeVolume : ι → ℝ) (unitVolume unionVolume K B : ℝ)
    (hunit : 0 < unitVolume) (hK : 0 ≤ K)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i)
    (hshade : ∀ i ∈ indices, unitVolume * ((marked i).card : ℝ) ≤ shadeVolume i)
    (hweighted : (∑ i ∈ indices, weight i * shadeVolume i) ≤ K * unionVolume)
    (hunion : unionVolume ≤ unitVolume * (B * ((occupiedCells indices trace marked).card : ℝ))) :
    (∑ i ∈ indices, weight i * ((marked i).card : ℝ)) ≤
      K * B * ((occupiedCells indices trace marked).card : ℝ) := by
  apply le_of_mul_le_mul_left _ hunit
  calc
    unitVolume * (∑ i ∈ indices, weight i * ((marked i).card : ℝ)) =
        ∑ i ∈ indices, weight i * (unitVolume * ((marked i).card : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ indices, weight i * shadeVolume i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hshade i hi) (hweight i hi)
    _ ≤ K * unionVolume := hweighted
    _ ≤ K * (unitVolume * (B * ((occupiedCells indices trace marked).card : ℝ))) :=
      mul_le_mul_of_nonneg_left hunion hK
    _ = unitVolume * (K * B * ((occupiedCells indices trace marked).card : ℝ)) := by ring

/-- A weighted volume estimate for these explicit shadings implies the
weighted incidence estimate with a factor of 27 from the enlarged cells. -/
theorem incidence_le_of_markedBox_volume {ι : Type*} {D : ℕ}
    (indices : Finset ι) (trace : ι → Trace) (marked : ι → Finset (Fin D))
    (weight : ι → ℝ) (K : ℝ) (hD : 0 < D) (hK : 0 ≤ K)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i)
    (hweighted :
      (∑ i ∈ indices, weight i * (volume (⋃ bin ∈ marked i, markedBox (trace i) bin)).toReal) ≤
        K * (volume (⋃ i ∈ indices, ⋃ bin ∈ marked i, markedBox (trace i) bin)).toReal) :
    (∑ i ∈ indices, weight i * ((marked i).card : ℝ)) ≤
      K * 27 * ((occupiedCells indices trace marked).card : ℝ) := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hside : 0 < 1 / (2 * (D : ℝ)) := by positivity
  have hlarge : 0 ≤ 3 / (2 * (D : ℝ)) := by positivity
  have hunit : 0 < (1 / (2 * (D : ℝ))) ^ 3 := pow_pos hside _
  refine incidence_le_of_shading_bounds indices trace marked weight
    (fun i => (volume (⋃ bin ∈ marked i, markedBox (trace i) bin)).toReal)
    ((1 / (2 * (D : ℝ))) ^ 3)
    ((volume (⋃ i ∈ indices, ⋃ bin ∈ marked i, markedBox (trace i) bin)).toReal)
    K 27 hunit hK hweight ?_ hweighted ?_
  · intro i _
    dsimp only
    rw [volume_markedBoxes, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hside.le, mul_comm]
  · have hfinite :
        (occupiedCells indices trace marked).card * ENNReal.ofReal (3 / (2 * (D : ℝ))) ^ 3 ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (by simp)
    have h := ENNReal.toReal_mono hfinite (volume_allMarkedBoxes_le indices trace marked)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hlarge] at h
    refine h.trans_eq ?_
    ring

/-- The number-of-marks threshold yields a lower bound on relative shading
volume for any assigned tube volume bounded by `L / D²`. -/
theorem tubeVolume_mul_rpow_le_markedVolume {D : ℕ} (trace : Trace)
    (bins : Finset (Fin D)) (η tubeVolume L : ℝ) (hD : 0 < D) (hL : 0 ≤ L)
    (htube : tubeVolume ≤ L / (D : ℝ) ^ 2)
    (hmarks : (D : ℝ) ^ (1 - η) ≤ (bins.card : ℝ)) :
    tubeVolume * (D : ℝ) ^ (-η) ≤
      8 * L * (volume (⋃ bin ∈ bins, markedBox trace bin)).toReal := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hside : 0 ≤ 1 / (2 * (D : ℝ)) := by positivity
  have hp : 0 ≤ (D : ℝ) ^ (-η) := Real.rpow_nonneg hDr.le _
  have hscale : 0 ≤ 8 * L * (1 / (2 * (D : ℝ))) ^ 3 := by positivity
  rw [volume_markedBoxes, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hside]
  calc
    _ ≤ (L / (D : ℝ) ^ 2) * (D : ℝ) ^ (-η) := mul_le_mul_of_nonneg_right htube hp
    _ = (8 * L * (1 / (2 * (D : ℝ))) ^ 3) * (D : ℝ) ^ (1 - η) := by
      rw [sub_eq_add_neg, Real.rpow_add hDr, Real.rpow_one]
      field_simp [ne_of_gt hDr]; ring
    _ ≤ (8 * L * (1 / (2 * (D : ℝ))) ^ 3) * (bins.card : ℝ) :=
      mul_le_mul_of_nonneg_left hmarks hscale
    _ = _ := by ring

/-- Quantified target for the standard mesh. A Euclidean bound on the intercept
and velocity represents the fixed bounded chart, up to changing its constant. -/
def WeightedSetEstimate (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {ι : Type} {D : ℕ} (_hD : 1 ≤ D) (indices : Finset ι)
        (trace : ι → Trace) (marked : ι → Finset (Fin D)) (weight : ι → ℝ) (A : ℝ),
        0 ≤ A →
        (∀ i ∈ indices, ‖(trace i).intercept‖ ≤ R ∧ ‖(trace i).velocity‖ ≤ R) →
        (∀ i ∈ indices, 0 < weight i) →
        (∀ plank : Plank, 1 ≤ plank.narrow → plank.narrow ≤ plank.wide →
          plank.wide ≤ (D : ℝ) →
          plankMass indices trace weight ((D : ℝ)⁻¹) plank ≤
            A * plank.narrow * plank.wide) →
        (∀ i ∈ indices, (D : ℝ) ^ (1 - η) ≤ ((marked i).card : ℝ)) →
        (∑ i ∈ indices, weight i * ((marked i).card : ℝ)) ≤
          C * A * (D : ℝ) ^ ε * ((occupiedCells indices trace marked).card : ℝ)

#print axioms plankMass_eq_endpoint_sum
#print axioms weighted_incidence_le_total_mass_mul_cells
#print axioms incidence_le_of_shading_bounds
#print axioms volume_markedBoxes
#print axioms volume_allMarkedBoxes_le
#print axioms incidence_le_of_markedBox_volume
#print axioms tubeVolume_mul_rpow_le_markedVolume
#print axioms convexClustering_of_plank_cover
#print axioms convexClustering_of_ellipsoid
#print axioms plankMass_le_of_clippedEndpointPlanks
#print axioms weightedSetEstimate_boundedResolution

end KakeyaWeightedPlank
