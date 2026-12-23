module
public import Mathlib

/-! # Exactly uniform iid Euclidean distances in the plane

This challenge fixes one explicit probability measure on the complex plane,
rather than a distribution over point laws or dependent endpoints.
Independent points from the same law have pair distance Uniform[0,1].
The harmonic coefficient and projected-sphere construction are literal.
The height-zero modification is on a null set; the density is positive in the
open disk. The scaled planar probability is not invariant under a quarter-turn.
-/
@[expose] public section
open MeasureTheory

namespace PlanarUniform
/-- Central binomial coefficient divided by 4^k. -/
noncomputable def b (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4^k
/-- The harmonic coefficient at frequency 2k. -/
noncomputable def c (k : ℕ) : ℝ := Real.sqrt (((4 : ℝ)*k+1)/2) * b k
/-- The harmonic tilt 1+2 Σ_{k≥1} c_k Re(z^(2k)), defined by the actual series. -/
noncomputable def H (z : ℂ) : ℝ :=
    1 + 2 * (∑' k : ℕ, c (k+1) * (z^(2*(k+1))).re)
/-- Complex polar coordinate with real angle. -/
noncomputable def polar (r x : ℝ) : ℂ := (r:ℂ) * Complex.exp ((x:ℂ)*Complex.I)
/-- Spherical latitude radius, modified only at height zero inside [-1,1]. -/
noncomputable def radius (t : ℝ) : ℝ := if t=0 then 0 else Real.sqrt (1-t^2)
/-- Orthogonal projection of the height-angle chart to the unit disk. -/
noncomputable def direction (p : ℝ × ℝ) : ℂ := polar (radius p.1) p.2
/-- Unnormalized Lebesgue measure on the vertical height interval. -/
noncomputable def heightMeasure : Measure ℝ := volume.restrict (Set.Ioc (-1) 1)
/-- Unnormalized Lebesgue measure on the azimuth interval. -/
noncomputable def angleMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 (2*Real.pi))
/-- The tilted product measure before normalization. -/
noncomputable def physicalJoint : Measure (ℝ × ℝ) :=
    (heightMeasure.prod angleMeasure).withDensity (fun p => ENNReal.ofReal (H (direction p)))
/-- The explicit planar law scaled to diameter one. -/
noncomputable def planarMeasure : Measure ℂ :=
  Measure.map (fun p => direction p / 2) ((ENNReal.ofReal (4*Real.pi))⁻¹ • physicalJoint)
/-- A strictly positive quantitative lower bound in the open unit disk. -/
theorem H_positive (z : ℂ) (hz : ‖z‖ < 1) : 5/48 < H z := by sorry
/-- The explicitly defined law has total mass one. -/
theorem planarMeasure_probability : IsProbabilityMeasure planarMeasure := by sorry
/-- The physical scaled law has support in the disk of radius one-half. -/
theorem planar_halfdisk_mass_outside :
    planarMeasure {z : ℂ | (1/2 : ℝ) < ‖z‖} = 0 := by sorry
/-- Rotation by a quarter turn changes the scaled law. -/
theorem planar_nonradial_quarter_turn :
    Measure.map (fun z : ℂ => Complex.I*z) planarMeasure ≠ planarMeasure := by sorry
/-- There is a nonradial planar probability with the exact uniform distance distribution. -/
theorem exists_planar_uniform_iid_distance :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
      μ {z : ℂ | (1/2 : ℝ) < ‖z‖} = 0 ∧
      Measure.map (fun p : ℂ × ℂ => dist p.1 p.2) (μ.prod μ) =
        volume.restrict (Set.Icc (0 : ℝ) 1) ∧
      Measure.map (fun z : ℂ => Complex.I*z) μ ≠ μ := by sorry
end PlanarUniform

namespace PlanarUniformMoments
/-- Lebesgue probability on the closed unit interval. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Set.Icc 0 1)
end PlanarUniformMoments

namespace PlanarUniform
open PlanarUniformMoments
/-- The actual iid distance pushforward is exactly the unit-interval uniform law. -/
theorem literal_planar_distance_uniform :
    Measure.map (fun p : ℂ × ℂ => dist p.1 p.2) (planarMeasure.prod planarMeasure) = unitUniform := by sorry
end PlanarUniform

namespace PlanarUniform
/-- No real probability has independent-pair distance law Uniform[0,1]. -/
theorem real_no_uniform_iid_distance (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (fun p : ℝ × ℝ => dist p.1 p.2) (μ.prod μ) ≠ volume.restrict (Set.Icc 0 1) := by sorry
end PlanarUniform
