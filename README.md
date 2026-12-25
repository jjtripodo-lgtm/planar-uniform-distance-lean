# Exactly uniform distances between independent random points: the plane is the minimum dimension

[Paper on Hexagon](https://hexagonmath.org/2612.06712v1) · [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000220&version=1) · [Registered source](https://github.com/jjtripodo-lgtm/planar-uniform-distance-lean/tree/2724d59f926b2200dcb3c9797db13912c6c6ac1b)

Palomar registered 7 Lean declarations at commit `2724d59f926b`. See [comparator.json](https://github.com/jjtripodo-lgtm/planar-uniform-distance-lean/blob/2724d59f926b2200dcb3c9797db13912c6c6ac1b/comparator.json) for the exact theorem names.

An explicit positive probability on `ℂ` (the Euclidean plane), supported on the disk of radius 1/2, has the remarkable property that if X and Y are independently drawn from that probability, then their distance is exactly uniform on [0,1]. The result is equality of the actual product-measure distance pushforward with Lebesgue measure restricted to [0,1]. The endpoints do not share a latent random radius or any other randomness.

The construction takes the uniform height-angle chart of the unit sphere, forms its horizontal complex coordinate z, and tilts by
`H(z) = 1 + 2 Σ_{k≥1} c_k Re(z^(2k))`, where
`c_k = sqrt((4k+1)/2) binom(2k,k)/4^k`.
It then maps z to z/2. The single height-zero slice is modified on a base-null set. The tilt is strictly greater than 5/48 throughout the open disk.

## Formal statements

The short Challenge is independent of the Solution and declares the actual measure, not an unspecified witness. Principal theorems:

- `PlanarUniform.H_positive`: quantitative positivity for every point inside the unscaled open disk.
- `PlanarUniform.planarMeasure_probability`: total mass one of the actual planar measure.
- `PlanarUniform.planar_halfdisk_mass_outside`: no mass outside the disk of radius 1/2.
- `PlanarUniform.literal_planar_distance_uniform`: equality of measure pushforwards for the exact independent pair.
- `PlanarUniform.planar_nonradial_quarter_turn`: rotation by π/2 changes that law.
- `PlanarUniform.exists_planar_uniform_iid_distance`: literal existential conjunction of probability, support, exact distance law and nonradiality.
- `PlanarUniform.real_no_uniform_iid_distance`: no probability on the real line realizes uniform iid distances, so two is the sharp minimum ambient dimension.

The proof is not a finite-n check or a statement about a discrete Erdős separated-distance problem. It proves every mixed moment, converts the actual iid distance integral to a finite binomial sum, evaluates the sum by an explicit telescoping recurrence for all natural numbers, and invokes compact moment uniqueness. The planar area-density Jacobian and central symmetry follow in writing; the supplementary rotation-invariant and square-integrable-density impossibilities are written proofs. No assertion of a finite point set with equally spaced distances follows.

## Build and verification

Lean 4.36.0, pinned Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842; see the committed toolchain and manifest. Build from a fresh directory with the toolchain selected:

```sh
lake exe cache get
lake build PlanarUniformRelease
lake comparator --config comparator.json
```

The Challenge has deliberate proof holes, never imported into the Solution. The Solution has no sorry or custom axioms. Strict kernel replay of the original integrated theorem, module-system port and dimension-one impossibility reports only propext, Classical.choice and Quot.sound. Seven independently stated theorem types were checked by direct exact proof substitution. A subsequent independent replay on a working protected host built the exact proof package from an empty build directory (pinned dependency objects reused) and ran `lake comparator --config comparator.json` successfully, with all seven declarations accepted and only the standard axioms. The earlier local sandbox startup failure was not bypassed. For a reproducible build, use the registered source linked above.

## Origins, credit and limitations

The inverse distance-law question was publicly posed in 2022 (Mathematics Stack Exchange question 4415821). Aldous–Blanc–Curien (2025) formulate the distance problem for measured metric spaces; Gross (2025) obtains uniform distances with arc-length and Hamming metrics, not fixed planar Euclidean distance. The real-line obstruction uses the classical characteristic-function argument (Did, 2014). See the accompanying paper and structured citations for these and other related works. The result is independently constructed, with no worldwide-priority assertion. The work used AI-assisted mathematics and formalization and separate AI review; these checks do not constitute human mathematical review.

## License

[Apache License 2.0](LICENSE)
