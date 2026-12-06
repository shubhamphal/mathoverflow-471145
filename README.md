# Closedness Criteria and Counterexamples for Unbounded Shift-Averaging Operators on L^2(R)

Lean 4 and Mathlib formalization resolving
[MathOverflow Question 471145](https://mathoverflow.net/questions/471145) posed by H A Helfgott
(May 13, 2024), accompanied by a self-contained 17-page AMS paper
([`paper/mathoverflow_471145.pdf`](paper/mathoverflow_471145.pdf)).

## Mathematical Summary

For a real coefficient sequence `a : Nat -> Real` (indexed by `a_n = a n` for `n >= 1`) and a
function `f` in the real Hilbert space `RealL2 = Lp Real 2 volume` on `R`, define the integer-shift
operators `(shiftL2 k f)(x) = f(x + k)` and the symmetric, left, and right partial-sum operators
`S_N(a) f = sum_{n=1}^N a_n (f(. + n) + f(. - n))` (`partialSum`),
`L_N(a) f = sum_{n=1}^N a_n f(. + n)` (`leftPartialSum`), and
`R_N(a) f = sum_{n=1}^N a_n f(. - n)` (`rightPartialSum`). The operator `A_a` is defined on
`operatorDomain a` via convergence of `S_N(a) f` in `L^2(R)`, with graph `operatorGraph a` and
kernel `operatorKernel a`; companion operators `A_a^sep`, `A_a^+`, `A_a^-`, `A_a^abs`, and the
norm-absolute domain `normAbsDomain a` capture independent two-sided convergence, one-sided
convergence, pointwise-absolute convergence, and `L^2`-norm absolute convergence.

All definitions and proofs in [`Mathoverflow471145.lean`](Mathoverflow471145.lean) compile with
zero `sorry` declarations and depend only on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`. Specifically, we prove:

1. **General Bloch-Floquet-Zak multiplier criteria (Theorem 1.1).** In terms of the maximal
   local-`L^2` cosine limit set `Omega(a)` (`symLimitSet`) with measurable cosine symbol `s(theta)`
   and maximal multiplier `S_*(a, theta) = sup_{N>=0} |2 sum_{n=1}^N a_n cos(2 pi n theta)|`
   (`cosMaximal`), together with the exponential analogues `Omega_exp(a)` (`expLimitSet`),
   `e(theta)`, and `E_*(a, theta)` (`expMaximal`):
   - `A_a` is always symmetric and closable (`operatorGraph_symmetric_and_closable`);
   - `operatorDomain a` is dense in `L^2(R)` if and only if `|[0, 1) \ Omega(a)| = 0`, and
     `sepDomain a` (equivalently `leftDomain a` or `rightDomain a`) is dense if and only if
     `|[0, 1) \ Omega_exp(a)| = 0` (`domain_dense_characterization`);
   - `A_a` is bounded (equivalently everywhere defined) if and only if `S_*(a, .)` is essentially
     bounded on `[0, 1)`, whereas the closure of `operatorGraph a` is everywhere defined and
     bounded if and only if `|[0, 1) \ Omega(a)| = 0` and `s` is essentially bounded on `Omega(a)`
     (`bounded_everywhere_and_closure_iff`);
   - `operatorGraph a` is closed if and only if `S_*(a, theta) <= C (1 + |s(theta)|)` almost
     everywhere on `Omega(a)` (`operatorGraph_isClosed_iff`), and `operatorKernel a` is closed if
     and only if `S_*(a, .)` is essentially bounded on `{theta in Omega(a) : s(theta) = 0}`
     (`operatorKernel_isClosed_iff`);
   - `sepOperatorGraph a` is closed if and only if `E_*(a, theta) <= C (1 + |s(theta)|)` almost
     everywhere on `Omega_exp(a)`, `sepOperatorKernel a` is closed if and only if `E_*(a, .)` is
     essentially bounded on `{theta in Omega_exp(a) : s(theta) = 0}`, and `leftOperatorGraph a`
     (equivalently `rightOperatorGraph a`) is closed if and only if
     `E_*(a, theta) <= C (1 + |e(theta)|)` almost everywhere on `Omega_exp(a)`
     (`sep_and_oneSided_isClosed_iff`).
2. **Convex null sequences (Theorem 1.2).** For every convex decreasing null sequence `a_n -> 0`
   (`IsConvexNullSeq`), `operatorDomain a` and `sepDomain a` are dense, `operatorKernel a` and
   `sepOperatorKernel a` are closed, `leftOperatorGraph a` and `rightOperatorGraph a` are always
   closed (`convexNullSeq_oneSided_and_kernel_closed`), and closedness of `operatorGraph a` is
   equivalent to closedness of `sepOperatorGraph a` and to the pure coefficient Cesaro-excess bound
   `M a_{M+1} <= K (1 + sum_{n=1}^M a_n - M a_{M+1})` for all `M >= 1`
   (`convexNullSeq_closed_iff`).
3. **Power series, logarithmic counterexamples, and main disproof (Theorem 1.3).** Every power
   sequence `a_n = n^{-alpha}` (`powerSeq`, `alpha > 0`) yields dense domains and closed
   `operatorGraph` and `sepOperatorGraph`, outside `l^2` and unbounded whenever `0 < alpha <= 1/2`
   (`powerSeq_closed_and_unbounded`). Every logarithmic sequence `a_n = (log(n + 2))^{-beta}`
   (`logSeq`, `beta > 0`) lies outside `l^2`, has dense `operatorDomain` and `sepDomain`, and has
   closed `operatorKernel`, `sepOperatorKernel`, `leftOperatorGraph`, and `rightOperatorGraph`, yet
   neither `operatorGraph` nor `sepOperatorGraph` is closed (`logSeq_counterexample`). Taking
   `beta = 1` disproves the implication from closedness of `ker(A_a)` to closedness of `A_a` for
   densely defined non-`l^2` sequences (`mathoverflow_471145`).
4. **Companion separation, bounded-closure, and absolute-domain theorems (Theorems 1.4-1.5).**
   There exists a non-`l^2` sequence with dense `operatorDomain` and non-closed `operatorKernel`
   and `operatorGraph` (`exists_dense_nonL2_nonClosed_kernel`); the explicit non-`l^2` sequence
   `sepSplitSeq` has closed `operatorGraph` and non-closed `sepOperatorGraph`
   (`sepSplitSeq_separates_sym_and_sep`); the explicit coupled-Fejer sequence
   `fejerBoundedClosureSeq` in `l^2 \ l^1` has dense domain and bounded everywhere-defined closure
   yet non-closed graph (`fejerBoundedClosureSeq_properties`); for nonnegative nonincreasing
   sequences `absOperatorGraph a` is closed if and only if `a in l^2`
   (`absOperatorGraph_l2_dichotomy`); and for arbitrary real sequences `normAbsDomain a` is
   nontrivial (equivalently all of `L^2(R)`) if and only if `a in l^1` (`normAbsDomain_dichotomy`).

## Repository Layout

- [`Mathoverflow471145.lean`](Mathoverflow471145.lean) -- complete self-contained formalization
  (38 public definitions/abbreviations and 16 exported theorems, zero `sorry`).
- [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean) -- statement-only
  challenge module and solution import wrapper paired with [`comparator.json`](comparator.json) for
  kernel-level verification via [`comparator`](https://github.com/leanprover/comparator).
- [`paper/mathoverflow_471145.tex`](paper/mathoverflow_471145.tex) and
  [`paper/mathoverflow_471145.pdf`](paper/mathoverflow_471145.pdf) -- accompanying 17-page AMS
  LaTeX source and compiled PDF.
- [`formalization.yaml`](formalization.yaml) -- Palomar `v0.4` metadata and 1-to-1 source-to-Lean
  alignment record.
- [`docbuild/`](docbuild/) -- `doc-gen4` API documentation build configuration.
- [`scripts/`](scripts/) and [`test/`](test/) -- Lean source hygiene, schema validation, and
  comparator verification scripts with unit tests.

## Public Definitions and Abbreviations (38)

| Declaration | Kind | Paper | Location |
| :--- | :--- | :--- | :--- |
| `Mathoverflow471145.RealL2` | `abbrev` | Real Hilbert space L^2(R) | [`Mathoverflow471145.lean#L17`](Mathoverflow471145.lean#L17) |
| `Mathoverflow471145.shiftL2` | `def` | Integer shift U_k on L^2(R) | [`Mathoverflow471145.lean#L21`](Mathoverflow471145.lean#L21) |
| `Mathoverflow471145.leftPartialSum` | `def` | Left partial sum L_N(a) f | [`Mathoverflow471145.lean#L26`](Mathoverflow471145.lean#L26) |
| `Mathoverflow471145.rightPartialSum` | `def` | Right partial sum R_N(a) f | [`Mathoverflow471145.lean#L30`](Mathoverflow471145.lean#L30) |
| `Mathoverflow471145.partialSum` | `def` | Symmetric partial sum S_N(a) f | [`Mathoverflow471145.lean#L35`](Mathoverflow471145.lean#L35) |
| `Mathoverflow471145.operatorGraph` | `def` | Symmetric graph G(A_a) | [`Mathoverflow471145.lean#L40`](Mathoverflow471145.lean#L40) |
| `Mathoverflow471145.operatorDomain` | `def` | Symmetric domain D(A_a) | [`Mathoverflow471145.lean#L44`](Mathoverflow471145.lean#L44) |
| `Mathoverflow471145.operatorKernel` | `def` | Kernel ker(A_a) | [`Mathoverflow471145.lean#L48`](Mathoverflow471145.lean#L48) |
| `Mathoverflow471145.sepOperatorGraph` | `def` | Separate operator graph | [`Mathoverflow471145.lean#L53`](Mathoverflow471145.lean#L53) |
| `Mathoverflow471145.sepOperatorDomain` | `def` | Separate operator domain | [`Mathoverflow471145.lean#L60`](Mathoverflow471145.lean#L60) |
| `Mathoverflow471145.sepOperatorKernel` | `def` | Separate operator kernel | [`Mathoverflow471145.lean#L64`](Mathoverflow471145.lean#L64) |
| `Mathoverflow471145.leftOperatorGraph` | `def` | Left one-sided graph | [`Mathoverflow471145.lean#L69`](Mathoverflow471145.lean#L69) |
| `Mathoverflow471145.rightOperatorGraph` | `def` | Right one-sided graph | [`Mathoverflow471145.lean#L74`](Mathoverflow471145.lean#L74) |
| `Mathoverflow471145.absOperatorGraph` | `def` | Pointwise absolute graph | [`Mathoverflow471145.lean#L81`](Mathoverflow471145.lean#L81) |
| `Mathoverflow471145.absOperatorDomain` | `def` | Pointwise absolute domain | [`Mathoverflow471145.lean#L90`](Mathoverflow471145.lean#L90) |
| `Mathoverflow471145.normAbsDomain` | `def` | Norm-absolute domain | [`Mathoverflow471145.lean#L95`](Mathoverflow471145.lean#L95) |
| `Mathoverflow471145.IsSymmetricGraph` | `def` | Graph symmetry predicate | [`Mathoverflow471145.lean#L100`](Mathoverflow471145.lean#L100) |
| `Mathoverflow471145.IsClosableGraph` | `def` | Graph closability predicate | [`Mathoverflow471145.lean#L106`](Mathoverflow471145.lean#L106) |
| `Mathoverflow471145.IsBoundedEverywhereGraph` | `def` | Everywhere-bounded graph | [`Mathoverflow471145.lean#L110`](Mathoverflow471145.lean#L110) |
| `Mathoverflow471145.cosinePartialSum` | `def` | Cosine sum S_N(a,theta) | [`Mathoverflow471145.lean#L116`](Mathoverflow471145.lean#L116) |
| `Mathoverflow471145.cosineMaximal` | `def` | Cosine maximal function | [`Mathoverflow471145.lean#L121`](Mathoverflow471145.lean#L121) |
| `Mathoverflow471145.expPartialSum` | `def` | Exponential sum E_N(a,theta) | [`Mathoverflow471145.lean#L126`](Mathoverflow471145.lean#L126) |
| `Mathoverflow471145.expMaximal` | `def` | Exponential maximal function | [`Mathoverflow471145.lean#L131`](Mathoverflow471145.lean#L131) |
| `Mathoverflow471145.pointwiseConvSet` | `def` | Pointwise convergence set | [`Mathoverflow471145.lean#L136`](Mathoverflow471145.lean#L136) |
| `Mathoverflow471145.IsLocalL2Set` | `def` | Local-L^2 cosine set | [`Mathoverflow471145.lean#L141`](Mathoverflow471145.lean#L141) |
| `Mathoverflow471145.HasLocalL2Symbol` | `def` | Maximal local-L^2 symbol | [`Mathoverflow471145.lean#L152`](Mathoverflow471145.lean#L152) |
| `Mathoverflow471145.IsSepLocalL2Set` | `def` | Separate local-L^2 set | [`Mathoverflow471145.lean#L163`](Mathoverflow471145.lean#L163) |
| `Mathoverflow471145.HasSepLocalL2Symbol` | `def` | Maximal separate symbol | [`Mathoverflow471145.lean#L173`](Mathoverflow471145.lean#L173) |
| `Mathoverflow471145.IsConvexNullSeq` | `def` | Convex null predicate | [`Mathoverflow471145.lean#L185`](Mathoverflow471145.lean#L185) |
| `Mathoverflow471145.cesaroExcess` | `def` | Cesaro excess D_M(a) | [`Mathoverflow471145.lean#L191`](Mathoverflow471145.lean#L191) |
| `Mathoverflow471145.HasBoundedCesaroRatio` | `def` | Bounded Cesaro ratio | [`Mathoverflow471145.lean#L195`](Mathoverflow471145.lean#L195) |
| `Mathoverflow471145.HasSubunitTailRatio` | `def` | Subunit tail ratio | [`Mathoverflow471145.lean#L199`](Mathoverflow471145.lean#L199) |
| `Mathoverflow471145.powerSeq` | `def` | Power sequence n^{-alpha} | [`Mathoverflow471145.lean#L204`](Mathoverflow471145.lean#L204) |
| `Mathoverflow471145.invLogPowSeq` | `def` | Sequence (log(n+2))^{-beta} | [`Mathoverflow471145.lean#L208`](Mathoverflow471145.lean#L208) |
| `Mathoverflow471145.invLogSeq` | `def` | Sequence 1/log(n+2) | [`Mathoverflow471145.lean#L212`](Mathoverflow471145.lean#L212) |
| `Mathoverflow471145.boundedNonL1Seq` | `def` | Sequence sin(n)/n | [`Mathoverflow471145.lean#L217`](Mathoverflow471145.lean#L217) |
| `Mathoverflow471145.fejerBoundedClosureSeq` | `def` | Fej\'er packet sequence (11) | [`Mathoverflow471145.lean#L222`](Mathoverflow471145.lean#L222) |
| `Mathoverflow471145.sepSplitSeq` | `def` | Split sequence in Theorem 1.4(2) | [`Mathoverflow471145.lean#L233`](Mathoverflow471145.lean#L233) |

## Exported Theorems (16)

| Theorem | Paper | Location |
| :--- | :--- | :--- |
| `Mathoverflow471145.operatorGraph_symmetric_and_closable` | Theorem 1.1(1) | [`Mathoverflow471145.lean#L2313`](Mathoverflow471145.lean#L2313) |
| `Mathoverflow471145.localL2Symbol_and_density` | Theorem 1.1(2) | [`Mathoverflow471145.lean#L2372`](Mathoverflow471145.lean#L2372) |
| `Mathoverflow471145.bounded_everywhere_and_closure_iff` | Theorem 1.1(3) | [`Mathoverflow471145.lean#L2559`](Mathoverflow471145.lean#L2559) |
| `Mathoverflow471145.operatorGraph_isClosed_iff` | Theorem 1.1(4), (5) | [`Mathoverflow471145.lean#L2797`](Mathoverflow471145.lean#L2797) |
| `Mathoverflow471145.operatorKernel_isClosed_iff` | Theorem 1.1(4), (6) | [`Mathoverflow471145.lean#L2811`](Mathoverflow471145.lean#L2811) |
| `Mathoverflow471145.sep_and_oneSided_isClosed_iff` | Theorem 1.1(5), (7)-(9) | [`Mathoverflow471145.lean#L2833`](Mathoverflow471145.lean#L2833) |
| `Mathoverflow471145.convexNullSeq_closed_iff` | Theorem 1.2(1)-(4) | [`Mathoverflow471145.lean#L3615`](Mathoverflow471145.lean#L3615) |
| `Mathoverflow471145.convexNullSeq_oneSided_isClosed` | Theorem 1.2 (one-sided) | [`Mathoverflow471145.lean#L3874`](Mathoverflow471145.lean#L3874) |
| `Mathoverflow471145.powerSeq_classification` | Theorem 1.3(1) | [`Mathoverflow471145.lean#L3914`](Mathoverflow471145.lean#L3914) |
| `Mathoverflow471145.invLogPowSeq_counterexample` | Theorem 1.3(2) | [`Mathoverflow471145.lean#L4073`](Mathoverflow471145.lean#L4073) |
| `Mathoverflow471145.mathoverflow_471145` | Theorem 1.3(3) | [`Mathoverflow471145.lean#L4137`](Mathoverflow471145.lean#L4137) |
| `Mathoverflow471145.exists_dense_nonL2_nonClosed_kernel` | Theorem 1.4(1) | [`Mathoverflow471145.lean#L6138`](Mathoverflow471145.lean#L6138) |
| `Mathoverflow471145.sepSplitSeq_separates_sym_and_sep` | Theorem 1.4(2) | [`Mathoverflow471145.lean#L6150`](Mathoverflow471145.lean#L6150) |
| `Mathoverflow471145.fejerBoundedClosureSeq_properties` | Theorem 1.4(3) | [`Mathoverflow471145.lean#L7373`](Mathoverflow471145.lean#L7373) |
| `Mathoverflow471145.absOperatorGraph_l2_dichotomy` | Theorem 1.5(1) | [`Mathoverflow471145.lean#L7386`](Mathoverflow471145.lean#L7386) |
| `Mathoverflow471145.normAbsDomain_dichotomy` | Theorem 1.5(2) | [`Mathoverflow471145.lean#L7398`](Mathoverflow471145.lean#L7398) |

## Building and Verification

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects
`leanprover/lean4:v4.35.0-rc2` from [`lean-toolchain`](lean-toolchain), paired with Mathlib
`v4.35.0-rc2`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
ruby test/validate_formalization_test.rb
./scripts/verify-comparator.sh
```

The metadata follows the Palomar Registry `v0.4` specification
(<https://submit.palomar-registry.org/>).

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
