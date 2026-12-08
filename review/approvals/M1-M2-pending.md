# Items for the M1+M2 author packet (collecting)

1. **S1-Q1 — Thm 1.3 re-export is weaker than the literal Def 1.2 for U = ℂ.** The base's
   `IsStrongLQGMetric` has Axiom IV only for z ↦ rz + c (r > 0), with no rotations, and locality only in
   the form "D_h(·,·;V) is a.s. a measurable function of h|_V". The paper's whole-plane Def 1.2 (tex:L350)
   requires complex affine maps (rotations too) and D_h(·,·;V) = D_{h|V}. Default: re-export
   `theorem12_proved` as `thm_1_3` for `IsStrongLQGMetric` and record the two differences as deviations.
   This affects only Thm 1.3's existence half. The KPZ anchors take the weaker predicate as hypothesis,
   which makes them stronger. Alternative: also prove rotation covariance (via rotation invariance of the
   GFF law + uniqueness), a medium extra packet.
2. **S1-Q6 — Cor 1.11 under R3.** Default: closed D_h-ball {w : D_h(z, w) ≤ s}, connected components C
   of its complement, boundary = `frontier C`; hypotheses `dGamma √(8/3) = 4` and
   "a.s. every such frontier has quantum dimension ≤ 2"; conclusion a.s. dim⁰(frontier C) ≤ (3+2√2)/3.
