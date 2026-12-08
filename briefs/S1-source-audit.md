# Source audit S1 — §1 (statements) and §2 (thick points), tex:L285–L932

Read `briefs/_source_audit_common.md` first; it applies in full.

Range: Def 1.1, Def 1.2 and Thm 1.3 (compare with the base statement layer `LQGMetric/Statement/*`
in `.lake/packages/lean-formalizations`: is `IsStrongLQGMetric` a faithful whole-plane reading of
Def 1.2? note every difference), the Hausdorff content/dimension definition (tex:L359–363) vs Mathlib
`dimH`, Thms 1.4, 1.5, Cor 1.6, Cor 1.7, Thm 1.8, Remark 1.9, Cor 1.10, Cor 1.11 (statements only;
check the closed forms: e.g. Cor 1.6's α, Cor 1.7's d_γ = (from Cor 1.6 with X = ℂ), Cor 1.10's value
from (1.12) with dim^γ = 1, Cor 1.11's (3+2√2)/3 from (1.11)/(1.12) with ξ = 1/√6, Q = 5/√6), the
thick-point definition (1.7) (which circle-average version? see W1 in the base survey), and all of §2:
Lemmas 2.1–2.4, Prop 2.5, Lemmas 2.6, 2.7, the proofs of Thm 1.5 (upper bound tex:L676–787, lower
bound tex:L868–932), including the reductions at tex:L652–658 (deterministic X, compact X, whole-plane
normalized GFF via Markov property + Weyl scaling — under R1 which of these are still needed?).
Check every exponent inequality in the upper-bound proof (choice of x, (2.12)–(2.17) in the PDF) and
the Borel–Cantelli step (the covers depend on ε). For Lemma 2.1 check whether ε̄ needs to exist for
each X separately and how "a.s. for each bounded Borel X" is achieved (countable stability argument).
For Lemma 2.2 check the constant 3√10 and the role of δ₁^{1/(1−ζ²)}.
