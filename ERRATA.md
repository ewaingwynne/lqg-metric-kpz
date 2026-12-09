# Author rulings, AUTO decisions and errata

## Author rulings

- **R1 (2026-12-08, Q1).** Whole-plane setting: U = ℂ, h a whole-plane GFF plus a continuous
  function (`IsGFFPlusCont`), D any strong γ-LQG metric (`IsStrongLQGMetric γ D`), γ ∈ (0,2).
- **R2 (2026-12-08, Q2).** "Random Borel set independent from h": deterministic Borel X, plus the
  product-space form (Ω × Ω', P ⊗ P'), h = h(ω), X = X(ω') Borel, conclusion "for P'-a.e. ω',
  P-a.s.".
- **R3 (2026-12-08, Q3).** γ = √(8/3) statements (Cor 1.11, the value (4+√15)/6 in the discussion of
  Cor 1.10) are formalized as conditional versions under distinct names, with the hypotheses
  d_{√8/3} = 4 (and, for Cor 1.11, quantum dimension ≤ 2 of each complementary-component boundary),
  recorded as deviations in RESULTS.md.
- **R4 (2026-12-08, Q4).** `leobon12/lean-formalizations` @ `d9e0f7d` is used as an unmodified Lake
  git dependency; nothing is copied without a PROVENANCE entry; attribution in README.

## AUTO decisions (retroactive veto)

- **R5 (2026-12-09, M1+M2 packet).** The statement surface `review/plans/M2-surface-draft.lean.txt`
  (sha256 e54af23fc42ad794c4876e36db4f0ec385ce9423f87c2a65e9b0734bb1835354; 2 definitions + 18 theorems) is
  approved as is (`review/approvals/M1-M2.md`).
- **R6 (2026-12-09, S1-Q1).** `thm_1_3` re-exports the base `theorem12_proved` for `IsStrongLQGMetric`; the two
  differences from Def 1.2 (no rotations in Axiom IV; locality as measurability) are recorded as a deviation.
- **R7 (2026-12-09, S1-Q6).** Cor 1.11 uses the closed ball `{w : D_h(z,w) ≤ s}`: components of `{s < D_h(z,·)}`,
  boundary `frontier C`.

- **AUTO-1.** Adopt the base pins (Lean v4.34.0-rc2, Mathlib a4c8ef0a) and a non-module layout
  (the base is not a module project); frozen-anchor checker runs with `--allow-non-module`.
- **AUTO-2.** Dimensions via Mathlib `dimH`, with a proved lemma that the paper's ball-content
  definition (1.5)–(1.6) gives the same value (two fresh reviews required before freeze).

## Errata (source typos, AUTO unless noted)

Recorded in PLAN.md §7 (M1); to be confirmed by the M1 source audits.

## AUTO decisions from source audit S1 (2026-12-08)

- **AUTO-3 (S1-Q2, W1).** Thick points are defined from a version of the circle-average process:
  `thickPts (H : ℝ → ℂ → ℝ) α := {z | Tendsto (fun ε => H ε z / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 α)}`. The
  anchors quantify over every version H that is jointly continuous for every ω and equals `circleAvg`
  a.s. at each fixed (ε, z) (for h = g + f: the GFF version plus the circle average of f). Two such
  versions agree a.s. everywhere (proved lemma), and existence comes from the base's
  `exists_continuous_version_circleAvg`. Needs two fresh ACCEPT reviews at M2.
- **AUTO-4 (S1-Q5).** Remark 1.9's (1.16) is an anchor (a.s., every Borel X). The Hölder continuity of
  the identity map in both directions (DFGPS Thm 1.7, existence half only) is a graph node proved
  in-project from the base's DFGPS Prop 3.18 and Lemmas 3.20, 3.22.
- **AUTO-5 (S1-Q7).** Thresholds in Thm 1.8 are ℝ≥0∞ comparisons, e.g.
  `dim⁰ X < ENNReal.ofReal (2 − γ²/2)`; the formulas apply `toReal` only on the finite branch.
- **AUTO-6 (S1-Q8).** Cor 1.10 is anchored for D_h-rectifiable paths (continuous P on [a, b] with finite
  `ContMetric.len`, constant paths included), with the geodesic case as a mechanical companion.
- **AUTO-7 (S1 F1–F3, P1–P12, T1–T10).** Local repairs as listed in `review/source-audit/S1.md` §6
  (re-centre the field at zᵢ for the independence step; o(1) slack absorbs the z-dependent variance;
  constant ½ in Lemma 2.6; ranges ℓ ∈ (0, 4d_γ/γ²) and (dim, ∞) in place of [0, d_γ]; ε̄ = 1/n in
  Lemma 2.1; typos). None changes a numbered statement.

## AUTO decisions from source audit S2 (2026-12-08)

- **AUTO-8 (S2-F1, F1′).** The worst-case steps (tex:L1115–1120 and tex:L1306–1314) are repaired by
  bounding the sum over each class by its size bound (summing all k ≤ K with the class upper bounds and
  using the monotonicity of the exponent), at cost o_ζ(1). The statements (1.14)/(1.15) are unchanged.
- **AUTO-9 (S2-F2, Q3).** ℛ_m is treated as a set of squares covering [0,1]² for m ≥ m₁(ω); the
  "tiling" sentence (tex:L1187) is not used. The root-square case (S2-P12) is handled explicitly.
- **AUTO-10 (S2-F3).** #(𝒮 ∩ ℛ_m) ≤ 2^{ℓ(m+1)} in place of 2^{ℓm+1} (tex:L1297); this changes only constants.
- **AUTO-11 (S2-Q1).** The ℓ-range in the proof of the Thm 1.4 lower bound is (0, 4d_γ/γ²) (as S1-P1);
  this also yields dim^γ X ≤ d_γ, which the d_γ branch of (1.14) uses (S2-Q2, recorded as a graph edge
  from the upper half of Cor 1.7 / Thm 1.4 into Thm 1.8).
- **AUTO-12 (S2-G6).** Lemma 4.3 is proved directly (route in S2 §G6: base `prop3_1_centre_ann` + a
  centre-uniform Gaussian tail + a path-truncation geometry lemma), not "by the same proof as DFGPS 3.21".
- **AUTO-13 (S2 T1–T8, P1–P13).** Local repairs as listed in `review/source-audit/S2.md`.
- **AUTO-14 (M2 draft).** Split names: `thm_1_4_det/_indep`, `thm_1_5_det/_indep`, `cor_1_6_det/_indep` (R2),
  `thm_1_8_quantum` / `thm_1_8_euclid` ((1.14)/(1.15): a conjunct split, no shared witness),
  `cor_1_10_rectifiable` / `_geodesic` / `_sqrt83_of_dGamma` (AUTO-6, R3). Paths in Cor 1.10 are
  `D_h`-continuous (`ContinuousOn (D.pt ∘ η)`), equivalent to Euclidean continuity for a continuous metric.
- **AUTO-15 (HO).** Unconditional base inputs are re-wrapped under distinct names in
  `LQGMetricKPZ/Internal/BaseInputs.lean` (`SmallGammaGeodesics` is not a built library of the dependency).

## AUTO decisions from source audit S3 (GHM15 §3.4/§4, HMP10; 2026-12-08)

- **AUTO-16 (S3-F1, Q4).** GHM Lemma 3.15's union bound over net pairs is false for r > 1/3; the lemma is true
  and is proved by the pair-free route (S3 §3.15); our Lemma 2.3 keeps ρ ∈ (0, 1/2).
- **AUTO-17 (S3-Q1, Q2, Q3, Q6).** Thick-point dimension (1.11 in the PDF) is a graph node: only its lower bound
  for α ∈ [−2, 2], proved directly for the whole-plane field (no local absolute continuity); Frostman via
  `exists_compact_hausdorffMeasure_ne_zero` + `frostman_compact`; conclusion `∀ᵐ` with no measurability claim.
- **AUTO-18 (S3-Q5, 0–1 law, T1–T8, P1–P13).** Brownian tube positivity re-proved if the base closure is heavy;
  0–1 law via the base `QuantumZipper.ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift`; (2.21) restricted
  to a bounded ball; half-open squares in ν_n; other local repairs as listed in `review/source-audit/S3.md`.
- **AUTO-19 (BC).** The AUTO-2 bridge `ballDim_eq_dimH` carries `[Nonempty X]`. On an empty space no ball cover
  indexed by ℕ exists, so the paper's content is `⊤`. The anchors apply it to `D.Space = ℂ` and to `ℂ`.

## AUTO decisions from the global graph review (M3; 2026-12-09)

- **AUTO-20 (global U1).** `ext:ms17-prop2.8` removed from the graph. Under R1 (U = ℂ) the reduction
  `red:normalize` does not need the Markov-property comparison with a zero-boundary GFF (S1 §5.5); the
  citation item `inv:cite:L654:MS17` is EXCLUDED with that reason. Follows R1.
- **AUTO-21 (global U2).** One external family for Duplantier–Sheffield: `ext:ds08-circleavg-cov-zero-boundary`
  renamed `ext:ds11-circleavg-cov-zero-boundary` (naming only).
- **AUTO-22 (global U3).** (1.11) for α ≤ 0 and the whole plane has no source text (GHM Thm 4.1 is for α > 0,
  zero-boundary). The graph models the extensions as in-project steps (`ghm15:thm4.1.lower#reduce`,
  `hmp10:lemA.3#alpha-zero`), as already decided in AUTO-17. No statement changes.
- **AUTO-23 (global U4).** The proof of Lemma 2.2 applies Lemma 2.3 with ρ = ζ², which needs ζ < 1/√2 (Lemma 2.3
  holds for ρ < 1/2, AUTO-16). Lemma 2.2 is an internal step, not a frozen anchor, and only ζ → 0 is used, so
  its graph node carries ζ ∈ (0, 1/√2) (S1-P6a). No frozen statement is affected.
- **AUTO-24 (G1, re-route keeping the statement).** GHM15 Lemma 3.13 (`ghm15:lem3.13`) is proved without HMP10
  Prop 2.1 / Lemma A.4: Kolmogorov–Čentsov with the moment bound on the Hölder constant
  (`countable_kolmogorov_chentsov`, dependency `BrownianMotion/Continuity/`) on unit blocks of each rescaled scale
  band, plus Borel–Cantelli over the bands. Proved for the whole-plane GFF directly (no absolute-continuity transfer
  from the zero-boundary field). `LQGMetricKPZ.Internal.circleAvg_modulus_ae` / `circleAvg_modulus_prob`.
- **AUTO-25 (G2, re-route keeping the statement).** GHM15 Lemma 3.15 / paper Lemma 2.3 proved by a variant of the
  AUTO-16 pair-free route: modulus exponent β = 1/3 (G1), net of mesh δ^{3/2}/2, same-centre BM tail 2δ⁵, and the
  scale grid ζ(j,i) = 2^{−j} + i·4^{−j} instead of ζ_n = n^{−q}. The route works for every r ∈ (0,1); the
  conclusion (ρ ∈ (0,1/2), constant 3√(10ρ)) is unchanged. `LQGMetricKPZ.Internal.lem23_circleAvg_continuity`.
- **AUTO-26 (K2, re-route keeping the statement).** Prop 2.5 proved without the circle-average continuity estimate
  (2.21) and without DFGPS Thm 1.7: covering balls are centred in the set, the lattice scale 1/n is chosen from the
  Euclidean radius ρ (ρ/3 ≤ 1/n ≤ ρ/2, spacing 1/(8n)) so Lemma 2.2 applies at the lattice point itself, and
  "D_h-small ⇒ Euclid-small" comes from compactness plus the length-space crossing. Lemma 2.7 uses the base annulus
  B̄_{3s/4} → ∂B_{3s/2} in B_{2s} (another instance of DFGPS Prop 3.1) instead of ∂B_{7r/8}, ∂B_{5r/8}; Lemma 2.1 is
  used in its sup form (S1 P4/P10). Graph nodes `lem:2.6#circleavg-continuity` and `prop:2.5#holder-step` are not
  consumed on this route; the anchor statement is unchanged. `LQGMetricKPZ.Internal.prop_2_5`.
