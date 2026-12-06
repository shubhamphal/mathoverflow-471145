module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace Mathoverflow471145

/-- Real Hilbert space `L^2(R)` equipped with Lebesgue measure. -/
abbrev RealL2 : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- Unitary integer translation `(T_k f)(x) = f(x + k)` on `L^2(R)`. -/
noncomputable def shiftL2 (k : ℤ) (f : RealL2) : RealL2 :=
  MeasureTheory.Lp.compMeasurePreserving (fun x : ℝ => x + (k : ℝ))
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (k : ℝ)) f

/-- Positive-shift `N`-th partial sum `(A_N^+ f)(x) = sum_{n=1}^N a_n f(x + n)` on `L^2(R)`. -/
noncomputable def leftPartialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) : RealL2 :=
  ∑ n ∈ Finset.Icc 1 N, a n • shiftL2 (n : ℤ) f

/-- Negative-shift `N`-th partial sum `(A_N^- f)(x) = sum_{n=1}^N a_n f(x - n)` on `L^2(R)`. -/
noncomputable def rightPartialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) : RealL2 :=
  ∑ n ∈ Finset.Icc 1 N, a n • shiftL2 (-(n : ℤ)) f

/-- Symmetric `N`-th partial sum `(A_N f)(x) = sum_{n=1}^N a_n (f(x + n) + f(x - n))` on `L^2(R)`.
-/
noncomputable def partialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) : RealL2 :=
  ∑ n ∈ Finset.Icc 1 N, a n • (shiftL2 (n : ℤ) f + shiftL2 (-(n : ℤ)) f)

/-- Graph of the symmetric translation-averaging operator `A_a` defined by `L^2(R)` convergence
of the symmetric partial sums `partialSum a N f`. -/
def operatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | Filter.Tendsto (fun N => partialSum a N p.1) Filter.atTop (nhds p.2)}

/-- Domain `{f in L^2(R) : exists  g in L^2(R), A_N f -> g in L^2(R)}` of `A_a`. -/
def operatorDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | ∃ g : RealL2, (f, g) ∈ operatorGraph a}

/-- Kernel `{f in L^2(R) : A_N f -> 0 in L^2(R)}` of `A_a`. -/
def operatorKernel (a : ℕ → ℝ) : Set RealL2 :=
  {f | (f, 0) ∈ operatorGraph a}

/-- Graph of the separate two-series averaging operator `A_a^{sep}`, requiring `A_N^+ f` and
`A_N^- f` to converge individually in `L^2(R)` and summing their limits. -/
def sepOperatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | ∃ g₁ g₂ : RealL2,
    Filter.Tendsto (fun N => leftPartialSum a N p.1) Filter.atTop (nhds g₁) ∧
      Filter.Tendsto (fun N => rightPartialSum a N p.1) Filter.atTop (nhds g₂) ∧
      p.2 = g₁ + g₂}

/-- Domain of the separate two-series averaging operator `A_a^{sep}`. -/
def sepOperatorDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | ∃ g : RealL2, (f, g) ∈ sepOperatorGraph a}

/-- Kernel of the separate two-series averaging operator `A_a^{sep}`. -/
def sepOperatorKernel (a : ℕ → ℝ) : Set RealL2 :=
  {f | (f, 0) ∈ sepOperatorGraph a}

/-- Graph of the one-sided positive-shift operator `A_a^+ f = lim_{N -> infty} sum_{n=1}^N a_n T_n
f`. -/
def leftOperatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | Filter.Tendsto (fun N => leftPartialSum a N p.1) Filter.atTop (nhds p.2)}

/-- Graph of the one-sided negative-shift operator `A_a^-` defined by `L^2(R)` limits of
`rightPartialSum a N f`. -/
def rightOperatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | Filter.Tendsto (fun N => rightPartialSum a N p.1) Filter.atTop (nhds p.2)}

/-- Graph of the pointwise almost-everywhere absolutely convergent averaging operator `A_a^{abs}`,
consisting of pairs `(f, g) in L^2(R) x L^2(R)` such that `sum_{n >= 1} |a_n| (|f(x+n)| + |f(x-n)|)
< infty`
and `g(x) = sum_{n >= 1} a_n f(x+n) + sum_{n >= 1} a_n f(x-n)` for almost every `x in R`. -/
def absOperatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | (∀ᵐ x ∂MeasureTheory.volume,
      Summable (fun n : ℕ =>
        |a (n + 1)| * (|p.1 (x + ((n + 1 : ℕ) : ℝ))| + |p.1 (x - ((n + 1 : ℕ) : ℝ))|))) ∧
    ∀ᵐ x ∂MeasureTheory.volume,
      p.2 x = (∑' n : ℕ, a (n + 1) * p.1 (x + ((n + 1 : ℕ) : ℝ))) +
        ∑' n : ℕ, a (n + 1) * p.1 (x - ((n + 1 : ℕ) : ℝ))}

/-- Domain of the pointwise almost-everywhere absolutely convergent operator `A_a^{abs}`. -/
def absOperatorDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | ∃ g : RealL2, (f, g) ∈ absOperatorGraph a}

/-- `L^2(R)`-norm absolute convergence domain requiring `sum ||a_n T_n f|| < infty` and
`sum ||a_n T_{-n} f|| < infty`. -/
def normAbsDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | Summable (fun n : ℕ => ‖a (n + 1) • shiftL2 ((n + 1 : ℕ) : ℤ) f‖) ∧
    Summable (fun n : ℕ => ‖a (n + 1) • shiftL2 (-((n + 1 : ℕ) : ℤ)) f‖)}

/-- Symmetry of a graph `G <= L^2(R) x L^2(R)` with respect to the `L^2(R)` inner product. -/
def IsSymmetricGraph (G : Set (RealL2 × RealL2)) : Prop :=
  ∀ f₁ g₁ f₂ g₂ : RealL2, (f₁, g₁) ∈ G → (f₂, g₂) ∈ G →
    (∫ x : ℝ, f₁ x * g₂ x) = ∫ x : ℝ, g₁ x * f₂ x

/-- Closability of a linear operator graph `G <= L^2(R) x L^2(R)`: `(0, g) in closure G` implies
`g = 0`. -/
def IsClosableGraph (G : Set (RealL2 × RealL2)) : Prop :=
  ∀ g : RealL2, ((0 : RealL2), g) ∈ closure G → g = 0

/-- Everywhere-defined boundedness of an operator graph `G <= L^2(R) x L^2(R)`. -/
def IsBoundedEverywhereGraph (G : Set (RealL2 × RealL2)) : Prop :=
  (∀ f : RealL2, ∃ g : RealL2, (f, g) ∈ G) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : RealL2, (f, g) ∈ G → ‖g‖ ≤ C * ‖f‖

/-- Trigonometric cosine partial-sum multiplier `S_N(a, theta) = 2 sum_{n=1}^N a_n cos(2pi n
theta)`. -/
noncomputable def cosinePartialSum (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 N, a n * Real.cos (2 * Real.pi * (n : ℝ) * θ)

/-- Maximal cosine partial-sum multiplier `S_*(a, theta) = sup_{N >= 0} |S_N(a, theta)| in [0,
infty]`. -/
noncomputable def cosineMaximal (a : ℕ → ℝ) (θ : ℝ) : ENNReal :=
  ⨆ N : ℕ, ENNReal.ofReal |cosinePartialSum a N θ|

/-- One-sided exponential partial-sum multiplier `E_N(a, theta) = sum_{n=1}^N a_n exp(2pi i n
theta)`. -/
noncomputable def expPartialSum (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) * Complex.exp (2 * Real.pi * (n : ℝ) * θ * Complex.I)

/-- Maximal one-sided partial-sum multiplier `E_*(a, theta) = sup_{N >= 0} ||E_N(a, theta)|| in [0,
infty]`. -/
noncomputable def expMaximal (a : ℕ → ℝ) (θ : ℝ) : ENNReal :=
  ⨆ N : ℕ, ENNReal.ofReal ‖expPartialSum a N θ‖

/-- Pointwise convergence set `Omega_{pt}(a) = {theta in [0, 1) : lim_{N -> infty} S_N(a, theta)
exists in R}`. -/
def pointwiseConvSet (a : ℕ → ℝ) : Set ℝ :=
  {θ ∈ Set.Ico (0 : ℝ) 1 |
    ∃ y : ℝ, Filter.Tendsto (fun N => cosinePartialSum a N θ) Filter.atTop (nhds y)}

/-- A measurable subset `E <= [0, 1)` on which `S_N(a, .)` converges in `L^2(E)` to a real limit. -/
def IsLocalL2Set (a : ℕ → ℝ) (E : Set ℝ) : Prop :=
  MeasurableSet E ∧ E ⊆ Set.Ico (0 : ℝ) 1 ∧
    ∃ s : ℝ → ℝ, Measurable s ∧
      Filter.Tendsto
        (fun N => ∫⁻ θ in E, ENNReal.ofReal ((cosinePartialSum a N θ - s θ) ^ 2))
        Filter.atTop (nhds 0)

/-- Maximal local-`L^2` convergence locus `Omega <= [0, 1)` and measurable cosine symbol `s : R ->
R`
for a real sequence `a`: `Omega` is exhausted by measurable sets `E_k` on which `S_N(a) -> s` in
`L^2(E_k)`, and contains every `IsLocalL2Set a F` up to a Lebesgue-null set. -/
def HasLocalL2Symbol (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ) : Prop :=
  MeasurableSet Ω ∧ Ω ⊆ Set.Ico (0 : ℝ) 1 ∧ Measurable s ∧
    (∃ E : ℕ → Set ℝ,
      (∀ k : ℕ, MeasurableSet (E k) ∧ E k ⊆ Ω ∧
        Filter.Tendsto
          (fun N => ∫⁻ θ in E k, ENNReal.ofReal ((cosinePartialSum a N θ - s θ) ^ 2))
          Filter.atTop (nhds 0)) ∧
      Ω = ⋃ k : ℕ, E k) ∧
    ∀ F : Set ℝ, IsLocalL2Set a F → MeasureTheory.volume (F \ Ω) = 0

/-- A measurable subset `E <= [0, 1)` on which `E_N(a, .)` converges in `L^2(E; C)`. -/
def IsSepLocalL2Set (a : ℕ → ℝ) (E : Set ℝ) : Prop :=
  MeasurableSet E ∧ E ⊆ Set.Ico (0 : ℝ) 1 ∧
    ∃ e : ℝ → ℂ, Measurable e ∧
      Filter.Tendsto
        (fun N => ∫⁻ θ in E, ENNReal.ofReal (‖expPartialSum a N θ - e θ‖ ^ 2))
        Filter.atTop (nhds 0)

/-- Maximal local-`L^2` convergence locus `Omega <= [0, 1)` and measurable one-sided symbol `e : R
-> C`
for `E_N(a, .)`; the induced symmetric symbol on `Omega` is `2 Re e`. -/
def HasSepLocalL2Symbol (a : ℕ → ℝ) (Ω : Set ℝ) (e : ℝ → ℂ) : Prop :=
  MeasurableSet Ω ∧ Ω ⊆ Set.Ico (0 : ℝ) 1 ∧ Measurable e ∧
    (∃ E : ℕ → Set ℝ,
      (∀ k : ℕ, MeasurableSet (E k) ∧ E k ⊆ Ω ∧
        Filter.Tendsto
          (fun N => ∫⁻ θ in E k, ENNReal.ofReal (‖expPartialSum a N θ - e θ‖ ^ 2))
          Filter.atTop (nhds 0)) ∧
      Ω = ⋃ k : ℕ, E k) ∧
    ∀ F : Set ℝ, IsSepLocalL2Set a F → MeasureTheory.volume (F \ Ω) = 0

/-- Convex nonincreasing null sequence `(a_n)_{n >= 1}`: `a_{n+1} <= a_n`,
`Delta^2 a_n = a_n - 2 a_{n+1} + a_{n+2} >= 0` for all `n >= 1`, and `lim_{n -> infty} a_n = 0`. -/
def IsConvexNullSeq (a : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → a (n + 1) ≤ a n) ∧
    (∀ n : ℕ, 1 ≤ n → 0 ≤ a n - 2 * a (n + 1) + a (n + 2)) ∧
    Filter.Tendsto a Filter.atTop (nhds 0)

/-- Discrete Cesaro excess `D_M(a) = sum_{k=1}^M (a_k - a_{M+1})` of a sequence `a`. -/
def cesaroExcess (a : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, (a k - a (M + 1))

/-- Uniform Karamata-Cesaro ratio bound `sup_{M >= 1} M a_{M+1} / (1 + D_M(a)) < infty`. -/
def HasBoundedCesaroRatio (a : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 1 ≤ M → (M : ℝ) * a (M + 1) ≤ K * (1 + cesaroExcess a M)

/-- Eventual strict subunit tail ratio `limsup_{M -> infty} M a_{M+1} / sum_{k=1}^M a_k < 1`. -/
def HasSubunitTailRatio (a : ℕ → ℝ) : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∃ M₀ : ℕ,
    ∀ M : ℕ, M₀ ≤ M → (M : ℝ) * a (M + 1) ≤ ρ * ∑ k ∈ Finset.Icc 1 M, a k

/-- Power-law coefficient sequence `a_n = n^{-alpha}` for `n >= 1` (`a_0 = 0`). -/
noncomputable def powerSeq (α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ (-α)

/-- Inverse-logarithmic power sequence `a_n = (log(n + 2))^{-beta}` for `n >= 1` (`a_0 = 0`). -/
noncomputable def invLogPowSeq (β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (Real.log ((n : ℝ) + 2)) ^ (-β)

/-- Canonical inverse-logarithmic counterexample sequence `a_n = (log(n + 2))^(-1)` for `n >= 1`. -/
noncomputable def invLogSeq (n : ℕ) : ℝ :=
  if n = 0 then 0 else (Real.log ((n : ℝ) + 2))⁻¹

/-- Oscillatory sequence `a_n = sin(n) / n` in `l^2 \ l^1` defining a bounded everywhere-defined
averaging operator on `L^2(R)`. -/
noncomputable def boundedNonL1Seq (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.sin (n : ℝ) / (n : ℝ)

/-- Explicit Fejer-packet sequence in `l^2 \ l^1` whose closure and pointwise-absolute operator are
bounded and everywhere defined while its symmetric partial-sum operator is not closed. -/
noncomputable def fejerBoundedClosureSeq (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    if 3 * 2 ^ (k ^ 3) ≤ n ∧ n < 4 * 2 ^ (k ^ 3) then
      1 / ((k : ℝ) ^ 2 * ((4 * 2 ^ (k ^ 3) - n : ℕ) : ℝ))
    else if 4 * 2 ^ (k ^ 3) < n ∧ n ≤ 5 * 2 ^ (k ^ 3) then
      -(1 / ((k : ℝ) ^ 2 * ((n - 4 * 2 ^ (k ^ 3) : ℕ) : ℝ)))
    else 0

/-- Explicit signed sequence outside `l^2` whose symmetric operator `A_a` is densely defined,
unbounded, and closed while its separate two-series operator `A_a^{sep}` is densely defined,
has closed kernel, and is not closed. -/
noncomputable def sepSplitSeq (n : ℕ) : ℝ :=
  if n % 4 = 1 then
    1 / ((n / 4 + 1 : ℕ) : ℝ)
  else if n % 4 = 3 then
    -(1 / ((n / 4 + 1 : ℕ) : ℝ))
  else if n % 4 = 0 ∧ 0 < n then
    (-1 : ℝ) ^ (n / 4) * ((n / 4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  else 0

noncomputable section
open MeasureTheory Measure Filter Set Finset ENNReal Real
private abbrev unitIco : Set ℝ := Set.Ico (0 : ℝ) 1
private abbrev unitBox : Set (ℝ × ℝ) := unitIco ×ˢ unitIco
private noncomputable abbrev unitMeas : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict
 unitIco
private noncomputable abbrev boxMeas : MeasureTheory.Measure (ℝ × ℝ) :=
 MeasureTheory.volume.restrict unitBox
private abbrev BoxL2 : Type := MeasureTheory.Lp ℂ 2 boxMeas
private abbrev c1_ac (H : BoxL2) := Lp.aestronglyMeasurable H
private abbrev c1_M (H : BoxL2) := (Lp.memLp H).norm.integrable_sq
private lemma boxMeas_eq_prod : boxMeas = unitMeas.prod unitMeas := by
 unfold boxMeas unitBox unitMeas
 exact (prod_restrict unitIco unitIco).symm
private abbrev c1_0 := boxMeas_eq_prod
private lemma measurableSet_unitIco : MeasurableSet unitIco := measurableSet_Ico
private abbrev c1_1 := measurableSet_unitIco
private lemma measurableSet_unitBox : MeasurableSet unitBox := c1_1.prod c1_1
private abbrev c1_9 := measurableSet_unitBox
private instance : IsFiniteMeasure unitMeas :=
 ⟨by rw [restrict_apply_univ, volume_Ico]; exact ofReal_lt_top⟩
private instance : IsFiniteMeasure boxMeas := ⟨by
 rw [c1_0, ← univ_prod_univ, prod_prod]
 exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
private lemma unitMeas_univ : unitMeas univ = 1 := by
 rw [restrict_apply_univ, volume_Ico, sub_zero, ofReal_one]
private noncomputable def eChar (k : ℤ) (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * (k : ℝ) * θ *
 Complex.I)
private abbrev c1_r := ENNReal.ofReal
private abbrev c1_p := Real.pi
private abbrev c1_A := @Eventually.of_forall
private abbrev c1_J := @tendsto_iff_norm_sub_tendsto_zero
private abbrev c1_O := @integral_const_mul
private abbrev c1_R := @indicator_of_mem
private abbrev c1_au := @indicator_of_notMem
private abbrev c1_av := @sq_nonneg
private abbrev c1_aw := @norm_nonneg
private abbrev c1_aj {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
 {ν : Measure β} {f : α → β} (h : MeasurePreserving f μ ν) {p : β → Prop} (hp : ∀ᵐ x ∂ν, p x) :=
 h.quasiMeasurePreserving.ae hp
private abbrev c1_ag := Complex.abs_re_le_norm
private abbrev c1_af := Complex.continuous_ofReal
private abbrev c1_ae := Complex.continuous_re.measurable
private abbrev c1_ab {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}
 {f : α → ENNReal} (h : s ⊆ t) : (∫⁻ x in s, f x ∂μ) ≤ ∫⁻ x in t, f x ∂μ := lintegral_mono_set h
private abbrev c1_aa {α β : Type*} [TopologicalSpace α] [T2Space α] {f : β → α} {l : Filter β}
 {a b : α} [l.NeBot] (x : Tendsto f l (nhds a)) (y : Tendsto f l (nhds b)) :=
 tendsto_nhds_unique x y
private abbrev c1_W {α : Type*} {s t : Set α} : s ∩ t ⊆ s := Set.inter_subset_left
private abbrev c1_L {a b c : ℝ} (h : a ≤ b) (u : 0 ≤ c) := mul_le_mul_of_nonneg_right h u
private abbrev c1_K {a b c : ℝ} (h : b ≤ c) (u : 0 ≤ a) := mul_le_mul_of_nonneg_left h u
private abbrev c1_I {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
 {μ : Measure α} {f g : α → E} (h : f =ᵐ[μ] g) := integral_congr_ae h
private abbrev c1_3 := Complex.norm_real
private abbrev c1_4 := Complex.star_def
private abbrev c1_7 := Complex.reCLM
private abbrev c1_8 (k : ℝ) := measurePreserving_add_right volume k
private abbrev c1_X := Complex.conj_ofReal
private abbrev c1_Y := Complex.normSq_eq_norm_sq
private abbrev c1_Z := Complex.ofRealCLM
private abbrev c1_V := Complex.I
private abbrev c1_T (n : ℕ) := Finset.Icc 1 n
private abbrev c1_N (k : ℕ) := Finset.Icc (-(k : ℤ)) k
private lemma c1_d {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} (h : Continuous g) :
 Integrable g unitMeas :=
 (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
private lemma c1_b {F : Set ℝ} (h : F ⊆ unitIco) : volume F ≠ ⊤ :=
 ne_top_of_le_ne_top (by rw [volume_Ico]; exact ofReal_ne_top) (measure_mono h)
private lemma eChar_continuous (k : ℤ) : Continuous (eChar k) := by
 unfold eChar
 fun_prop
private abbrev c1_6 := eChar_continuous
private lemma eChar_norm (k : ℤ) (θ : ℝ) : ‖eChar k θ‖ = 1 := by
 unfold eChar
 exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * c1_p * (k : ℝ) * θ)
private lemma exp_mul_I_re (x : ℝ) : (Complex.exp (x * Complex.I)).re = cos x := by
 simp [Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re]
private lemma exp_mul_I_im (x : ℝ) : (Complex.exp (x * Complex.I)).im = sin x := by
 simp [Complex.exp_ofReal_mul_I, Complex.sin_ofReal_re]
private lemma eChar_add (j k : ℤ) (θ : ℝ) : eChar (j + k) θ = eChar j θ * eChar k θ := by
 rw [eChar, eChar, eChar, ← Complex.exp_add]; congr 1; push_cast; ring
private lemma eChar_neg (k : ℤ) (θ : ℝ) : eChar (-k) θ = star (eChar k θ) := by
 rw [eChar, eChar, c1_4, ← Complex.exp_conj]; congr 1; simp [map_ofNat]
private lemma eChar_one_sub (k : ℤ) (θ : ℝ) : eChar k (1 - θ) = eChar (-k) θ := by
 rw [eChar, eChar, show (2 : ℂ) * c1_p * (k : ℝ) * ↑(1 - θ) * c1_V =
  k * (2 * c1_p * c1_V) + 2 * c1_p * ((-k : ℤ) : ℝ) * θ * c1_V by push_cast; ring,
  Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
private lemma eChar_integral (k : ℤ) : (∫ t, eChar k t ∂unitMeas) = if k = 0 then 1 else 0 := by
 by_cases hk : k = 0
 · simp [hk, eChar, measureReal_def]
 · simp only [hk, ↓reduceIte]
   rw [show (∫ t, eChar k t ∂unitMeas) = ∫ t in (0 : ℝ)..1, eChar k t by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
     integral_Ico_eq_integral_Ioo]]
   set c : ℂ := 2 * c1_p * k * c1_V
   have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, hk, Complex.I_ne_zero]
   have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
     HasDerivAt (fun x : ℝ => Complex.exp (c * x) / c) (eChar k t) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
     simpa [mul_one] using (c1_Z.hasDerivAt (x := t)).const_mul c
    have h2 := h1.cexp.div_const c; rw [mul_div_cancel_right₀ _ hc] at h2
    rwa [show Complex.exp (c * t) = eChar k t by
     simp only [eChar, c]; congr 1; push_cast; ring] at h2
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
     ((c1_6 k).intervalIntegrable 0 1),
    show c * ((1 : ℝ) : ℂ) = k * (2 * c1_p * c1_V) by simp only [c]; push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]; simp
private lemma shiftL2_ae (k : ℤ) (f : RealL2) :
  (shiftL2 k f : ℝ → ℝ) =ᵐ[volume] fun x => f (x + k) :=
 Lp.coeFn_compMeasurePreserving f (c1_8 (k : ℝ))
private lemma shiftL2_norm (k : ℤ) (f : RealL2) : ‖shiftL2 k f‖ = ‖f‖ :=
 Lp.norm_compMeasurePreserving f (c1_8 (k : ℝ))
private lemma shiftL2_zero (f : RealL2) : shiftL2 0 f = f := by
 apply Lp.ext
 filter_upwards [shiftL2_ae 0 f] with x hx
 simpa using hx
private lemma shiftL2_add_apply (k : ℤ) (f g : RealL2) :
  shiftL2 k (f + g) = shiftL2 k f + shiftL2 k g :=
 map_add _ f g
private lemma shiftL2_smul (k : ℤ) (c : ℝ) (f : RealL2) : shiftL2 k (c • f) = c • shiftL2 k f :=
 (Lp.compMeasurePreservingₗ ℝ (· + (k : ℝ))
  (c1_8 (k : ℝ))).map_smul c f
private lemma partialSum_eq_left_add_right (a : ℕ → ℝ) (N : ℕ) (f : RealL2) :
  partialSum a N f = leftPartialSum a N f + rightPartialSum a N f := by
 simp only [partialSum, leftPartialSum, rightPartialSum, smul_add, sum_add_distrib]
private lemma c1_h {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
 (h : Tendsto (fun n => u n ^ 2) atTop (nhds 0)) : Tendsto u atTop (nhds 0) := by
 simpa using (continuous_sqrt.continuousAt.tendsto.comp h).congr fun n => sqrt_sq (hu n)
private lemma c1_e {α : Type*} [MeasurableSpace α] {μ : Measure α} (H : Lp ℂ 2 μ) :
 ‖H‖ ^ 2 = ∫ p, ‖H p‖ ^ 2 ∂μ := by
 have h : RCLike.re (inner ℂ H H) = ‖H‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
 rw [← h, L2.inner_def]
 have hi : Integrable (fun p => inner ℂ (H p) (H p)) μ := L2.integrable_inner H H
 exact (c1_7.integral_comp_comm hi).symm.trans (c1_I (c1_A fun p => by
  dsimp only [Complex.reCLM_apply]; rw [inner_self_eq_norm_sq_to_K]; norm_cast))
private lemma c1_i {ι : Type*} (S : Finset ι) (c : ι → ℂ) (e : ι → ℤ) (he : InjOn e S) :
 (∫ t, ‖∑ k ∈ S, c k * eChar (e k) t‖ ^ 2 ∂unitMeas) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
 classical
 have hi : ∀ j k, Integrable (fun t => c j * star (c k) * (eChar (e j) t * star (eChar (e k) t)))
   unitMeas := fun _ _ => c1_d (((c1_6 _).mul (c1_6 _).star).const_mul _)
 have hp : ∀ t, ‖∑ k ∈ S, c k * eChar (e k) t‖ ^ 2 = c1_7 (∑ j ∈ S, ∑ k ∈ S,
   c j * star (c k) * (eChar (e j) t * star (eChar (e k) t))) := fun t => by
  rw [← c1_Y, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, ← c1_4, star_sum, sum_mul]
  exact congrArg Complex.re (sum_congr rfl fun j _ => by
   rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [star_mul']; ring)
 simp_rw [hp]
 rw [c1_7.integral_comp_comm (integrable_finsetSum S fun j _ =>
   integrable_finsetSum S fun k _ => hi j k),
  integral_finsetSum S fun j _ => integrable_finsetSum S fun k _ => hi j k, _root_.map_sum c1_7]
 refine sum_congr rfl fun j hj => ?_
 have h2 : ∀ k ∈ S, (∫ t, c j * star (c k) * (eChar (e j) t * star (eChar (e k) t)) ∂unitMeas) =
   if k = j then c j * star (c j) else 0 := fun k hk => by
  rw [c1_O]; simp_rw [← eChar_neg, ← eChar_add, ← sub_eq_add_neg, eChar_integral,
   sub_eq_zero]; by_cases h : k = j
  · simp [h]
  · simp [h, show e j ≠ e k from fun q => h (he hk hj q.symm)]
 rw [integral_finsetSum S fun k _ => hi j k, sum_congr rfl h2, sum_ite_eq' S j, if_pos hj]
 change (c j * (starRingEnd ℂ) (c j)).re = _
 rw [Complex.mul_conj, c1_Y, Complex.ofReal_re]
private lemma boxL2_norm_sq (H : BoxL2) : ‖H‖ ^ 2 = ∫ p, ‖H p‖ ^ 2 ∂boxMeas := c1_e H
private abbrev c1_5 := boxL2_norm_sq
private lemma memLp_bdd_mul_box {m g : ℝ × ℝ → ℂ} (hm : AEStronglyMeasurable m boxMeas)
 (hg : MemLp g 2 boxMeas) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ᵐ p ∂boxMeas, ‖m p‖ ≤ C) :
 MemLp (fun p => m p * g p) 2 boxMeas :=
 lt_of_le_of_lt (eLpNorm_mono_ae (hm.mul hg.aestronglyMeasurable) (hC.mono fun _ h => by
  rw [norm_mul, norm_of_nonneg (mul_nonneg hC0 (c1_aw _))]
  exact c1_L h (c1_aw _))) (hg.norm.const_mul C).eLpNorm_lt_top
private lemma iUnion_int_Ico : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = univ := by
 ext x
 simp only [mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
 exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
private lemma pairwise_disjoint_int_Ico :
 Pairwise fun j k : ℤ => Disjoint (Set.Ico (j : ℝ) (j + 1)) (Set.Ico (k : ℝ) (k + 1)) :=
 fun j k h => Set.disjoint_left.mpr fun _ a b => (lt_or_gt_of_ne h).elim
  (fun l => by linarith [a.2, b.1, (by exact_mod_cast Int.add_one_le_iff.mpr l : (j : ℝ) + 1 ≤ k)])
  (fun l => by linarith [b.2, a.1, (by exact_mod_cast Int.add_one_le_iff.mpr l : (k : ℝ) + 1 ≤ j)])
private lemma c1_w (f : RealL2) (k : ℤ) : MemLp (fun u : ℝ => f (u + k)) 2 unitMeas :=
 ((Lp.memLp (shiftL2 k f)).ae_eq (shiftL2_ae k f)).restrict unitIco
private lemma hasSum_slice_sq (f : RealL2) :
 HasSum (fun k : ℤ => ∫ u, f (u + k) ^ 2 ∂unitMeas) (‖f‖ ^ 2) := by
 have hs := hasSum_integral_iUnion (fun _ : ℤ => measurableSet_Ico) pairwise_disjoint_int_Ico
  (Lp.memLp f).integrable_sq.integrableOn
 rw [iUnion_int_Ico, setIntegral_univ, ← show ‖f‖ ^ 2 = ∫ x, f x ^ 2 by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]; simp [sq]] at hs
 refine hs.congr_fun fun k => ?_
 have hp : (· + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) (k + 1) = unitIco := by
  ext u; simp only [Set.mem_preimage, Set.mem_Ico]
  exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
 change (∫ u in unitIco, f (u + k) ^ 2) = _; rw [← hp]
 exact (c1_8 (k : ℝ)).setIntegral_preimage_emb
  (measurableEmbedding_addRight _) (fun x => f x ^ 2) _
private lemma c1_m : MeasurePreserving Prod.fst boxMeas unitMeas := by
 rw [c1_0]; exact ⟨measurable_fst, by simp⟩
private lemma memLp_zakFin (S : Finset ℤ) (f : RealL2) :
 MemLp (fun p : ℝ × ℝ => ∑ k ∈ S, (f (p.1 + k) : ℂ) * eChar (-k) p.2) 2 boxMeas := by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
  exact (((memLp_bdd_mul_box ((c1_6 _).comp continuous_snd).aestronglyMeasurable
   ((c1_Z.comp_memLp' (c1_w f a)).comp_measurePreserving c1_m) 1 zero_le_one
   (c1_A fun p => (eChar_norm _ p.2).le)).ae_eq (c1_A fun _ => mul_comm _ _)).add ih).ae_eq
   (c1_A fun _ => (sum_insert ha).symm)
private noncomputable def zakFin (S : Finset ℤ) (f : RealL2) : BoxL2 := (memLp_zakFin S f).toLp _
private lemma zakFin_ae (S : Finset ℤ) (f : RealL2) : (zakFin S f : ℝ × ℝ → ℂ) =ᵐ[boxMeas]
   fun p : ℝ × ℝ => ∑ k ∈ S, (f (p.1 + k) : ℂ) * eChar (-k) p.2 :=
 (memLp_zakFin S f).coeFn_toLp
private lemma zakFin_norm_sq (S : Finset ℤ) (f : RealL2) :
 ‖zakFin S f‖ ^ 2 = ∑ k ∈ S, ∫ u, f (u + k) ^ 2 ∂unitMeas := by
 have hi : Integrable (fun p : ℝ × ℝ => ‖∑ k ∈ S, (f (p.1 + k) : ℂ) * eChar (-k) p.2‖ ^ 2)
   (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact (memLp_zakFin S f).norm.integrable_sq
 have hc : (∫ p, ‖zakFin S f p‖ ^ 2 ∂boxMeas) =
   ∫ p, ‖∑ k ∈ S, (f (p.1 + k) : ℂ) * eChar (-k) p.2‖ ^ 2 ∂unitMeas.prod unitMeas := by
  rw [← c1_0]; exact c1_I ((zakFin_ae S f).mono fun p h => by
   dsimp only; rw [h])
 rw [c1_5, hc, integral_prod _ hi, ← integral_finsetSum S fun k _ => (c1_w f k).integrable_sq]
 exact c1_I (c1_A fun u => by
  simpa [c1_3, sq_abs] using c1_i S (fun k => (f (u + k) : ℂ)) (-·)
   fun _ _ _ _ h => neg_injective h)
private lemma c1_x {T S : Finset ℤ} (TS : T ⊆ S) (f : RealL2) :
  zakFin S f - zakFin T f = zakFin (S \ T) f := by
 classical
 apply Lp.ext
 filter_upwards [Lp.coeFn_sub (zakFin S f) (zakFin T f),
  zakFin_ae S f, zakFin_ae T f, zakFin_ae (S \ T) f] with p h1 h2 h3 h4
 rw [h1, Pi.sub_apply, h2, h3, h4]
 have hs := sum_sdiff TS (f := fun k : ℤ => (f (p.1 + k) : ℂ) * eChar (-k) p.2)
 rw [← hs, add_sub_cancel_right]
private noncomputable def zakTrunc (K : ℕ) (f : RealL2) : BoxL2 := zakFin (Finset.Icc (-(K : ℤ)) (K
 : ℤ)) f
private lemma c1_j : Tendsto (fun K : ℕ => (c1_N K)) atTop atTop :=
 tendsto_atTop_atTop.mpr fun T => ⟨T.sup Int.natAbs, fun K hK k hk => Finset.mem_Icc.mpr
  (abs_le.mp (Int.abs_eq_natAbs k ▸ by exact_mod_cast (le_sup hk).trans hK))⟩
private lemma cauchySeq_zakTrunc (f : RealL2) : CauchySeq (fun K => zakTrunc K f) := by
 rw [Metric.cauchySeq_iff]; intro e he
 have hs := hasSum_slice_sq f
 have hn : ∀ k : ℤ, 0 ≤ ∫ u, f (u + k) ^ 2 ∂unitMeas := fun _ => integral_nonneg fun _ => c1_av
  _
 rcases Metric.tendsto_atTop.mp (hs.comp c1_j) (e ^ 2 / 4) (by positivity) with ⟨N, hN⟩
 have ht : ∀ k, N ≤ k → ‖zakTrunc k f - zakTrunc N f‖ < e / 2 := fun k hk => by
  have hu : (c1_N N) ⊆ (c1_N k) := Finset.Icc_subset_Icc (by omega) (by omega)
  have hq : ‖zakTrunc k f - zakTrunc N f‖ ^ 2 + ∑ j ∈ (c1_N N),
    ∫ u, f (u + j) ^ 2 ∂unitMeas = ∑ j ∈ (c1_N k), ∫ u, f (u + j) ^ 2 ∂unitMeas := by
   rw [zakTrunc, zakTrunc, c1_x hu, zakFin_norm_sq, sum_sdiff hu]
  have h1 := hs.summable.sum_le_tsum (c1_N k) fun j _ => hn j
  have h2 := hs.summable.sum_le_tsum (c1_N N) fun j _ => hn j
  rw [hs.tsum_eq] at h1 h2
  have hd := hN N le_rfl; dsimp only [Function.comp_def] at hd
  rw [dist_eq, abs_of_nonpos (sub_nonpos.mpr h2)] at hd
  nlinarith [c1_aw (zakTrunc k f - zakTrunc N f)]
 refine ⟨N, fun m hm n hn' => (dist_triangle _ (zakTrunc N f) _).trans_lt ?_⟩
 rw [dist_eq_norm, dist_comm (zakTrunc N f), dist_eq_norm]; linarith [ht m hm, ht n hn']
private lemma exists_tendsto_zakTrunc (f : RealL2) :
  ∃ H : BoxL2, Tendsto (fun K => zakTrunc K f) atTop (nhds H) :=
 cauchySeq_tendsto_of_complete (cauchySeq_zakTrunc f)
private noncomputable def zak (f : RealL2) : BoxL2 := (exists_tendsto_zakTrunc f).choose
private lemma tendsto_zak (f : RealL2) : Tendsto (fun K => zakTrunc K f) atTop (nhds (zak f)) :=
 (exists_tendsto_zakTrunc f).choose_spec
private lemma zak_norm (f : RealL2) : ‖zak f‖ = ‖f‖ := by
 have h : ‖zak f‖ ^ 2 = ‖f‖ ^ 2 := c1_aa ((tendsto_zak f).norm.pow 2)
  (by simp_rw [zakTrunc, zakFin_norm_sq]; exact (hasSum_slice_sq f).comp c1_j)
 nlinarith [c1_aw (zak f), c1_aw f]
private lemma zak_zero : zak 0 = 0 := by
 rw [← norm_eq_zero, zak_norm, norm_zero]
private lemma c1_f : QuasiMeasurePreserving Prod.fst boxMeas unitMeas := c1_m.quasiMeasurePreserving
private lemma qmp_snd_box : QuasiMeasurePreserving Prod.snd boxMeas unitMeas := by
 rw [c1_0]
 exact quasiMeasurePreserving_snd
private abbrev c1_ak := qmp_snd_box
private lemma zak_add (f g : RealL2) : zak (f + g) = zak f + zak g :=
 c1_aa (tendsto_zak _) (((tendsto_zak f).add (tendsto_zak g)).congr fun K =>
  Lp.ext_iff.mpr (by
   let S := (c1_N K)
   filter_upwards [Lp.coeFn_add (zakFin S f) (zakFin S g), zakFin_ae S f, zakFin_ae S g,
    zakFin_ae S (f + g), (eventually_all_finset S).mpr fun k _ => c1_f.ae
     ((c1_aj (c1_8 (k : ℝ))
      (Lp.coeFn_add f g)).filter_mono ae_restrict_le)] with p b c d a e
   change (zakFin S f + zakFin S g : BoxL2) p = zakFin S (f + g) p
   rw [a, b, Pi.add_apply, c, d, ← sum_add_distrib]
   exact sum_congr rfl fun k hk => by rw [e k hk, Pi.add_apply]; push_cast; ring))
private lemma c1_n (c : ℝ) (f : RealL2) : zak (c • f) = (c : ℂ) • zak f :=
 c1_aa (tendsto_zak _) (((tendsto_zak f).const_smul (c : ℂ)).congr fun K =>
  Lp.ext_iff.mpr (by
   let S := (c1_N K)
   filter_upwards [Lp.coeFn_smul (c : ℂ) (zakFin S f), zakFin_ae S f, zakFin_ae S (c • f),
    (eventually_all_finset S).mpr fun k _ => c1_f.ae
     ((c1_aj (c1_8 (k : ℝ))
      (Lp.coeFn_smul c f)).filter_mono ae_restrict_le)] with p b d a e
   change ((c : ℂ) • zakFin S f : BoxL2) p = zakFin S (c • f) p
   rw [a, b, Pi.smul_apply, d, smul_eq_mul, mul_sum]
   exact sum_congr rfl fun k hk => by rw [e k hk, Pi.smul_apply, smul_eq_mul]; push_cast; ring))
private lemma zak_sub (f g : RealL2) : zak (f - g) = zak f - zak g := by
 rw [sub_eq_add_neg, zak_add, show -g = (-1 : ℝ) • g by simp, c1_n]
 simp [sub_eq_add_neg]
private lemma c1_y (m : ℤ) (f : RealL2) :
 (zak (shiftL2 m f) : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => eChar m p.2 * zak f p := by
 have gM : MemLp (fun p : ℝ × ℝ => eChar m p.2 * zak f p) 2 boxMeas :=
  memLp_bdd_mul_box ((c1_6 m).comp continuous_snd).aestronglyMeasurable
   (Lp.memLp (zak f)) 1 zero_le_one (c1_A fun p => (eChar_norm m p.2).le)
 suffices zak (shiftL2 m f) = gM.toLp _ by rw [this]; exact gM.coeFn_toLp
 let Sm : ℕ → Finset ℤ := fun K => (c1_N K).map (addRightEmbedding m)
 have sF : ∀ K, ‖zakTrunc K (shiftL2 m f) - gM.toLp _‖ = ‖zakFin (Sm K) f - zak f‖ := fun K => by
  have hq : ‖zakTrunc K (shiftL2 m f) - gM.toLp _‖ ^ 2 = ‖zakFin (Sm K) f - zak f‖ ^ 2 := by
   rw [c1_5, c1_5]; refine c1_I ?_
   filter_upwards [Lp.coeFn_sub (zakTrunc K (shiftL2 m f)) (gM.toLp _), gM.coeFn_toLp,
    Lp.coeFn_sub (zakFin (Sm K) f) (zak f), zakFin_ae _ (shiftL2 m f), zakFin_ae (Sm K) f,
    (eventually_all_finset (c1_N K)).mpr fun k _ => c1_f.ae
     ((c1_aj (c1_8 (k : ℝ))
      (shiftL2_ae m f)).filter_mono ae_restrict_le)] with p a b c d e h
   dsimp only [zakTrunc, addRightEmbedding_apply] at a c h ⊢
   rw [a, c, Pi.sub_apply, Pi.sub_apply, b, d, e, sum_map,
    show (∑ k ∈ (c1_N K), (shiftL2 m f (p.1 + k) : ℂ) * eChar (-k) p.2) =
     eChar m p.2 * ∑ k ∈ (c1_N K),
      (f (p.1 + ((k + m : ℤ) : ℝ)) : ℂ) * eChar (-(k + m)) p.2 by
     rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
     rw [h k hk, Int.cast_add, ← add_assoc, mul_left_comm, ← eChar_add]; congr 2; omega,
    ← mul_sub, norm_mul, eChar_norm, one_mul]; rfl
  nlinarith only [hq, c1_aw (zakTrunc K (shiftL2 m f) - gM.toLp _),
   c1_aw (zakFin (Sm K) f - zak f)]
 have hs := hasSum_slice_sq f
 have hn : ∀ k : ℤ, 0 ≤ ∫ u, f (u + k) ^ 2 ∂unitMeas := fun _ => integral_nonneg fun _ => c1_av
  _
 refine c1_aa (tendsto_zak _) (Metric.tendsto_atTop.mpr fun e he => ?_)
 rcases Metric.tendsto_atTop.mp (hs.comp c1_j) ((e / 2) ^ 2) (by positivity) with ⟨R₁, h1⟩
 rcases Metric.tendsto_atTop.mp (tendsto_zak f) (e / 2) (half_pos he) with ⟨R₂, h2⟩
 set R := max R₁ R₂; refine ⟨R + m.natAbs, fun K hK => ?_⟩
 have hu : (c1_N R) ⊆ Sm K := fun j hj => mem_map.mpr ⟨j - m, Finset.mem_Icc.mpr
  (by have := Finset.mem_Icc.mp hj; cases m.natAbs_eq <;> omega), sub_add_cancel j m⟩
 have h0 : ‖zakFin (Sm K) f - zakFin (c1_N R) f‖ ^ 2 < (e / 2) ^ 2 := by
  rw [c1_x hu, zakFin_norm_sq]
  have a1 := hs.summable.sum_le_tsum (Sm K) fun k _ => hn k
  have a2 := hs.summable.sum_le_tsum (c1_N R) fun k _ => hn k
  rw [hs.tsum_eq] at a1 a2
  have hd := h1 R (le_max_left _ _); dsimp only [Function.comp_def] at hd
  rw [dist_eq, abs_of_nonpos (sub_nonpos.mpr a2)] at hd
  linarith [sum_sdiff hu (f := fun k : ℤ => ∫ u, f (u + k) ^ 2 ∂unitMeas)]
 rw [dist_eq_norm, sF K, ← dist_eq_norm]
 refine (dist_triangle _ (zakTrunc R f) _).trans_lt ((add_lt_add ?_ (h2 R (le_max_right _
  _))).trans_eq
  (add_halves e))
 rw [dist_eq_norm]; change ‖zakFin (Sm K) f - zakFin _ f‖ < e / 2
 nlinarith [c1_aw (zakFin (Sm K) f - zakFin (c1_N R) f)]
private lemma expPartialSum_eq_sum_eChar (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
  expPartialSum a N θ = ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) * eChar (n : ℤ) θ := by
 simp [expPartialSum, eChar]
private abbrev c1_2 := expPartialSum_eq_sum_eChar
private lemma c1_o (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
 (cosinePartialSum a N t : ℂ) = expPartialSum a N t + star (expPartialSum a N t) := by
 simp only [cosinePartialSum, c1_2, star_sum, ← sum_add_distrib,
  Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, mul_sum]
 refine sum_congr rfl fun n _ => ?_
 rw [star_mul', c1_4, c1_X, ← c1_4, ← eChar_neg,
  Complex.ofReal_cos, Complex.cos, eChar, eChar]; push_cast
 rw [show -(2 * (c1_p : ℂ) * n * t) * c1_V = 2 * c1_p * -(n : ℂ) * t * c1_V by ring]
 ring
private lemma cosinePartialSum_re_exp (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
  cosinePartialSum a N θ = 2 * (expPartialSum a N θ).re := by
 have h := congrArg Complex.re (c1_o a N θ)
 simp only [Complex.ofReal_re, Complex.add_re, c1_4, Complex.conj_re] at h
 linarith
private lemma zak_leftPartialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) :
 (zak (leftPartialSum a N f) : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => expPartialSum a N p.2 * zak f p := by
 unfold leftPartialSum; induction N with
 | zero =>
  simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, sum_empty, zak_zero, expPartialSum, zero_mul]
  exact Lp.coeFn_zero ℂ 2 boxMeas
 | succ k ih =>
  rw [sum_Icc_succ_top (Nat.le_add_left 1 k), zak_add, c1_n]
  filter_upwards [Lp.coeFn_add (zak (∑ n ∈ c1_T k, a n • shiftL2 n f))
    ((a (k + 1) : ℂ) • zak (shiftL2 (k + 1 : ℕ) f)),
   Lp.coeFn_smul (a (k + 1) : ℂ) (zak (shiftL2 (k + 1 : ℕ) f)),
   c1_y (k + 1 : ℕ) f, ih] with p h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4,
   c1_2 a (k + 1), sum_Icc_succ_top (Nat.le_add_left 1 k), ← c1_2 a k, add_mul, mul_assoc]
private lemma zak_rightPartialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) :
 (zak (rightPartialSum a N f) : ℝ × ℝ → ℂ) =ᵐ[boxMeas]
  fun p => star (expPartialSum a N p.2) * zak f p := by
 unfold rightPartialSum; induction N with
 | zero =>
  simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, sum_empty, zak_zero, expPartialSum,
   star_zero, zero_mul]
  exact Lp.coeFn_zero ℂ 2 boxMeas
 | succ k ih =>
  rw [sum_Icc_succ_top (Nat.le_add_left 1 k), zak_add, c1_n]
  filter_upwards [Lp.coeFn_add (zak (∑ n ∈ c1_T k, a n • shiftL2 (-n) f))
    ((a (k + 1) : ℂ) • zak (shiftL2 (-((k + 1 : ℕ) : ℤ)) f)),
   Lp.coeFn_smul (a (k + 1) : ℂ) (zak (shiftL2 (-((k + 1 : ℕ) : ℤ)) f)),
   c1_y (-((k + 1 : ℕ) : ℤ)) f, ih] with p h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, eChar_neg,
   c1_2 a (k + 1), sum_Icc_succ_top (Nat.le_add_left 1 k),
   ← c1_2 a k, star_add, star_mul', add_mul, mul_assoc, c1_4, c1_X]
private lemma zak_partialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) :
  (zak (partialSum a N f) : ℝ × ℝ → ℂ) =ᵐ[boxMeas]
   fun p => (cosinePartialSum a N p.2 : ℂ) * zak f p := by
 rw [partialSum_eq_left_add_right, zak_add]
 filter_upwards [Lp.coeFn_add (zak (leftPartialSum a N f)) (zak (rightPartialSum a N f)),
  zak_leftPartialSum a N f, zak_rightPartialSum a N f] with p h1 h2 h3
 rw [h1, Pi.add_apply, h2, h3, c1_o, add_mul]
private lemma mp_neg : MeasurePreserving (fun x : ℝ => -x) volume volume := ⟨measurable_neg, by
 rw [show (fun x : ℝ => -x) = ((-1 : ℝ) * ·) by ext; ring, map_volume_mul_left (by norm_num)]
 simp⟩
private lemma c1_U : MeasurePreserving (fun θ : ℝ => 1 - θ) volume volume := by
 have eQ : (fun θ : ℝ => 1 - θ) = (fun t : ℝ => (1 : ℝ) + t) ∘ (fun t : ℝ => -t) := by
  funext θ; simp [sub_eq_add_neg]
 rw [eQ]
 exact (measurePreserving_add_left volume (1 : ℝ)).comp mp_neg
private lemma c1_q : MeasurableEmbedding (fun θ : ℝ => 1 - θ) :=
 (Homeomorph.subLeft (1 : ℝ)).isClosedEmbedding.measurableEmbedding
private lemma isClosed_of_seq {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {S : Set X}
  (h : ∀ (x : X) (u : ℕ → X), (∀ n, u n ∈ S) → Tendsto u atTop (nhds x) → x ∈ S) :
  IsClosed S :=
 isSeqClosed_iff_isClosed.mp fun {_ _} hu hx => h _ _ hu hx
private lemma lintegral_biUnion_range_le {μ : Measure ℝ} (A : ℕ → Set ℝ) (g : ℝ → ENNReal)
 (m : ℕ) : (∫⁻ θ in ⋃ j ∈ Finset.range m, A j, g θ ∂μ) ≤ ∑ j ∈ Finset.range m, ∫⁻ θ in A j, g θ ∂μ
  := by
 induction m with
 | zero => simp
 | succ r ih =>
  rw [Finset.range_add_one, show (⋃ j ∈ insert r (Finset.range r), A j) =
   A r ∪ ⋃ j ∈ Finset.range r, A j by simp, sum_insert notMem_range_self]
  exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
private lemma bdd_integrableOn {α : Type*} [MeasurableSpace α]
  {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤) (C : ℝ) :
  IntegrableOn (fun _ : α => C) s μ :=
 integrableOn_const hs
private lemma ennreal_squeeze {f g : ℕ → ENNReal} (hle : ∀ N, f N ≤ g N)
  (hg : Tendsto g atTop (nhds 0)) :
  Tendsto f atTop (nhds 0) :=
 tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le) hle
private abbrev c1_ad {f g : ℕ → ENNReal} (h : ∀ n, f n ≤ g n) (t : Tendsto g atTop (nhds 0)) :=
 ennreal_squeeze h t
private lemma flipUnit_mp : MeasurePreserving (fun θ : ℝ => 1 - θ) unitMeas unitMeas :=
 ⟨by fun_prop, Measure.ext fun s hs => by
  rw [map_apply (by fun_prop) hs, Measure.restrict_apply (hs.preimage (by fun_prop)),
    Measure.restrict_apply hs,
   measure_congr (show ((fun θ : ℝ => 1 - θ) ⁻¹' s ∩ unitIco : Set ℝ) =ᵐ[volume] (fun θ : ℝ => 1 - θ) ⁻¹' s ∩ Set.Ioc 0 1 from (Ico_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)).mono fun θ (h : (θ ∈ unitIco) = (θ ∈ Set.Ioc (0 : ℝ) 1)) => congrArg ((1 - θ ∈ s) ∧ ·) h),
   show (1 - ·) ⁻¹' s ∩ Set.Ioc (0 : ℝ) 1 = (1 - ·) ⁻¹' (s ∩ unitIco) by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, by linarith, by linarith⟩,
     fun ⟨a, b, c⟩ => ⟨a, by linarith, by linarith⟩⟩]
  exact c1_U.measure_preimage (hs.inter
   c1_1).nullMeasurableSet⟩
private abbrev c1_al := flipUnit_mp
private lemma c1_s : MeasurePreserving (fun p : ℝ × ℝ => (p.1, 1 - p.2)) boxMeas boxMeas := by
 rw [c1_0]
 exact (MeasurePreserving.id unitMeas).prod c1_al
private def IsConjSym (H : BoxL2) : Prop := ∀ᵐ p ∂boxMeas, (H : ℝ × ℝ → ℂ) (p.1, 1 - p.2) = star ((H
 : ℝ × ℝ → ℂ) p)
private lemma c1_k {α : Type*} [MeasurableSpace α] {μ : Measure α}
 {Φ : ℕ → α → ℂ} {w : α → ℂ} (hi : ∀ N, Integrable (fun x => ‖Φ N x - w x‖ ^ 2) μ)
 (ht : Tendsto (fun N => ∫ x, ‖Φ N x - w x‖ ^ 2 ∂μ) atTop (nhds 0)) :
 Tendsto (fun N => ∫⁻ x, c1_r (‖Φ N x - w x‖ ^ 2) ∂μ) atTop (nhds 0) := by
 have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht; rw [ofReal_zero] at h
 exact h.congr fun N => ofReal_integral_eq_lintegral_ofReal (hi N) (c1_A fun _ => c1_av _)
private lemma c1_c {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℂ}
 {g : α → ℂ} (hF : ∀ n, AEMeasurable (F n) μ) (hg : AEMeasurable g μ)
 (ht : Tendsto (fun n => ∫⁻ x, c1_r (‖F n x - g x‖ ^ 2) ∂μ) atTop (nhds 0)) :
 ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k => F (φ k) x) atTop (nhds (g x)) := by
 have hm : TendstoInMeasure μ F atTop g := by
  rw [tendstoInMeasure_iff_norm]; intro e he
  have hc : c1_r (e ^ 2) ≠ 0 := (ofReal_pos.mpr (sq_pos_of_pos he)).ne'
  refine c1_ad (g := fun n => (c1_r (e ^ 2))⁻¹ * ∫⁻ x, c1_r (‖F n x - g x‖ ^ 2) ∂μ)
   (fun n => by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (measure_mono fun x (hx : e ≤ ‖F n x - g x‖) => show c1_r (e ^ 2) ≤
     c1_r (‖F n x - g x‖ ^ 2) from ofReal_le_ofReal (sq_le_sq' (by linarith) hx)).trans
     (meas_ge_le_lintegral_div (((hF n).sub hg).norm.pow_const 2).ennreal_ofReal hc ofReal_ne_top))
   (by simpa using ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.inv_ne_top.mpr hc)))
 exact hm.exists_seq_tendsto_ae
private lemma c1_v0 (v : ℕ → BoxL2) (H : BoxL2) (ht : Tendsto v atTop (nhds H)) :
 ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ p ∂boxMeas, Tendsto (fun k => v (φ k) p) atTop (nhds (H p)) := by
 have h0 : Tendsto (fun n => ‖v n - H‖ ^ 2) atTop (nhds 0) := by
  have h := (c1_J.mp ht).pow 2; rwa [zero_pow two_ne_zero] at h
 have he : ∀ n, ‖v n - H‖ ^ 2 = ∫ p, ‖v n p - H p‖ ^ 2 ∂boxMeas := fun n =>
  (c1_5 _).trans (c1_I ((Lp.coeFn_sub (v n) H).mono fun _ h => by dsimp only; rw [h, Pi.sub_apply]))
 have hl : Tendsto (fun n => ∫⁻ p, c1_r (‖v n p - H p‖ ^ 2) ∂boxMeas) atTop (nhds 0) :=
  c1_k (Φ := fun n p => v n p) (w := fun p => H p)
   (fun n => ((Lp.memLp (v n)).sub (Lp.memLp H)).norm.integrable_sq) (h0.congr he)
 exact c1_c (F := fun n p => v n p) (g := fun p => H p)
  (fun n => (c1_ac (v n)).aemeasurable) (c1_ac H).aemeasurable hl
private lemma zak_conjSym (f : RealL2) : IsConjSym (zak f) := by
 rcases c1_v0 (fun K => zakTrunc K f) (zak f) (tendsto_zak f) with ⟨φ, _, f1⟩
 have FK : ∀ k, ∀ᵐ p ∂boxMeas, zakTrunc (φ k) f (p.1, 1 - p.2) = star (zakTrunc (φ k) f p) :=
  fun k => by
   let S := Finset.Icc (-(φ k : ℤ)) (φ k)
   exact ((c1_aj c1_s (zakFin_ae S f)).and (zakFin_ae S f)).mono
    fun p ⟨a, b⟩ => by
     change zakFin S f (p.1, 1 - p.2) = star (zakFin S f p); rw [a, b, star_sum]
     exact sum_congr rfl fun j _ => by
      rw [eChar_one_sub, neg_neg, star_mul', ← eChar_neg, neg_neg, c1_4, c1_X]
 filter_upwards [f1, c1_aj c1_s f1, ae_all_iff.mpr FK] with p a b c
 exact c1_aa b (a.star.congr fun k => (c k).symm)
private lemma zak_inner (f g : RealL2) :
 (∫ x, f x * g x) = (∫ p, zak f p * star (zak g p) ∂boxMeas).re := by
 have h1 := norm_add_sq_real f g; have h2 := norm_sub_sq_real f g
 have h3 := norm_add_sq (𝕜 := ℂ) (zak f) (zak g)
 have h4 := norm_sub_sq (𝕜 := ℂ) (zak f) (zak g)
 rw [← zak_add, zak_norm, zak_norm, zak_norm] at h3
 rw [← zak_sub, zak_norm, zak_norm, zak_norm] at h4
 have hi : inner ℝ f g = RCLike.re (inner ℂ (zak f) (zak g)) := by linarith
 rw [L2.inner_def, L2.inner_def] at hi
 have ha : Integrable (fun p => inner ℂ (zak f p) (zak g p)) boxMeas :=
  L2.integrable_inner (zak f) (zak g)
 refine (c1_I (c1_A fun x => mul_comm (f x) (g x))).trans
  (hi.trans ((c1_7.integral_comp_comm ha).symm.trans ((c1_I (c1_A fun p => by
    change (inner ℂ (zak f p) (zak g p)).re = (zak f p * star (zak g p)).re
    simp [Complex.mul_re, mul_comm])).trans
   (c1_7.integral_comp_comm ((Lp.memLp (zak f)).integrable_mul (Lp.memLp (zak g)).star)))))
private lemma unit_cauchy_schwarz_sq {u v : ℝ → ℝ}
 (hu2 : Integrable (fun t => u t ^ 2) unitMeas) (hv2 : Integrable (fun t => v t ^ 2) unitMeas)
 (huv : Integrable (fun t => u t * v t) unitMeas) :
 (∫ t, u t * v t ∂unitMeas) ^ 2 ≤ (∫ t, u t ^ 2 ∂unitMeas) * ∫ t, v t ^ 2 ∂unitMeas := by
 have hq : ∀ x : ℝ, 0 ≤ (∫ t, u t ^ 2 ∂unitMeas) * (x * x) +
   (-2 * ∫ t, u t * v t ∂unitMeas) * x + ∫ t, v t ^ 2 ∂unitMeas := fun x => by
  have h : 0 ≤ ∫ t, (x ^ 2 * u t ^ 2 - 2 * x * (u t * v t) + v t ^ 2) ∂unitMeas :=
   integral_nonneg fun t => show 0 ≤ _ by linarith only [c1_av (x * u t - v t)]
  rw [integral_add (f := fun t => x ^ 2 * u t ^ 2 - 2 * x * (u t * v t))
    ((hu2.const_mul _).sub (huv.const_mul _)) hv2,
   integral_sub (f := fun t => x ^ 2 * u t ^ 2) (hu2.const_mul _) (huv.const_mul _),
   c1_O, c1_O] at h
  linarith
 have hd := discrim_le_zero hq; rw [discrim] at hd; nlinarith
private noncomputable def fourierSliceC (k : ℤ) (H : BoxL2) (u : ℝ) : ℂ := ∫ θ : ℝ, (H : ℝ × ℝ → ℂ)
 (u, θ) * eChar k θ ∂unitMeas
private def c1_t (k : ℤ) (H : BoxL2) (u : ℝ) : ℝ := (fourierSliceC k H u).re
private lemma fourierSliceC_norm_sq_le (k : ℤ) (H : BoxL2) :
 ∀ᵐ u ∂unitMeas, ‖fourierSliceC k H u‖ ^ 2 ≤ ∫ t, ‖H (u, t)‖ ^ 2 ∂unitMeas := by
 have h1 : Integrable (fun p : ℝ × ℝ => ‖H p‖) (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact ((Lp.memLp H).integrable one_le_two).norm
 have h2 : Integrable (fun p : ℝ × ℝ => ‖H p‖ ^ 2) (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact c1_M H
 filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with u hu hu2
 have hl : ‖fourierSliceC k H u‖ ≤ ∫ t, ‖H (u, t)‖ ∂unitMeas :=
  (norm_integral_le_integral_norm _).trans_eq (c1_I (c1_A fun t => by
   dsimp only; rw [norm_mul, eChar_norm, mul_one]))
 have hc := unit_cauchy_schwarz_sq (u := fun _ => 1) (by simp) hu2 (by
  simpa only [one_mul] using hu)
 simp only [one_pow, one_mul, integral_const, measureReal_def, unitMeas_univ, toReal_one,
  one_smul] at hc
 exact (sq_le_sq' (by linarith [c1_aw (fourierSliceC k H u)]) hl).trans hc
private lemma memLp_fourierSliceC (k : ℤ) (H : BoxL2) : MemLp (fourierSliceC k H) 2 unitMeas := by
 have ha : AEStronglyMeasurable (fourierSliceC k H) unitMeas :=
  (show AEStronglyMeasurable (fun p : ℝ × ℝ => H p * eChar k p.2) (unitMeas.prod unitMeas) by
   rw [← c1_0]; exact (c1_ac H).mul
    ((c1_6 k).comp continuous_snd).aestronglyMeasurable).integral_prod_right'
 have hi : Integrable (fun p : ℝ × ℝ => ‖H p‖ ^ 2) (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact c1_M H
 exact (memLp_two_iff_integrable_sq_norm ha).mpr (hi.integral_prod_left.mono' (ha.norm.pow 2)
  ((fourierSliceC_norm_sq_le k H).mono fun _ h => (norm_of_nonneg (c1_av _)).symm ▸ h))
private abbrev c1_am := memLp_fourierSliceC
private lemma c1_u (k : ℤ) (H : BoxL2) : MemLp (c1_t k H) 2 unitMeas :=
 c1_7.comp_memLp' (c1_am k H)
private lemma c1_z (H : BoxL2) : ∀ᵐ u ∂unitMeas, HasSum (fun k : ℤ => ‖fourierSliceC k H u‖ ^ 2)
  (∫ t, ‖H (u, t)‖ ^ 2 ∂unitMeas) := by
 have ha := c1_ac H
 have mK : ∀ᵐ p ∂unitMeas.prod unitMeas, H p = ha.mk H p := by
  rw [← c1_0]; exact ha.ae_eq_mk
 have hi : Integrable (fun p : ℝ × ℝ => ‖H p‖ ^ 2) (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact c1_M H
 have hm : volume.restrict (Set.Ioc (0 : ℝ) 1) = unitMeas := restrict_congr_set Ico_ae_eq_Ioc.symm
 have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
 filter_upwards [ae_ae_of_ae_prod mK, hi.prod_right_ae] with u hq hu
 have lP : MemLp (fun t => H (u, t)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  rw [hm]; exact (memLp_two_iff_integrable_sq_norm ((ha.stronglyMeasurable_mk.measurable.comp
   measurable_prodMk_left).aestronglyMeasurable.congr (hq.mono fun _ e => e.symm))).mpr hu
 have hs := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) lP
 rw [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one, hm] at hs
 refine ((Equiv.neg ℤ).hasSum_iff.mpr hs).congr_fun fun k => ?_
 change ‖fourierSliceC k H u‖ ^ 2 = ‖fourierCoeffOn zero_lt_one _ (-k)‖ ^ 2; congr 2
 rw [fourierCoeffOn_eq_integral, fourierSliceC]
 simp only [sub_zero, div_one, one_smul, neg_neg, smul_eq_mul,
  intervalIntegral.integral_of_le zero_le_one, hm]
 refine c1_I (c1_A fun t => ?_); dsimp only
 rw [fourier_coe_apply, eChar, mul_comm]
 congr 2; simp only [sub_zero, Complex.ofReal_one, div_one]; push_cast; ring
private lemma c1_B (k : ℤ) {c : ℝ → ℝ} (hc : MemLp c 2 unitMeas) :
 MemLp (fun x : ℝ => (Set.Ico (k : ℝ) (k + 1)).indicator (fun y => c (y - k)) x) 2 volume :=
 (memLp_indicator_iff_restrict measurableSet_Ico).mpr (hc.comp_measurePreserving ⟨by fun_prop,
  Measure.ext fun s hs => by
   rw [map_apply (by fun_prop) hs, Measure.restrict_apply (hs.preimage (by fun_prop)),
    Measure.restrict_apply hs,
    show (· - (k : ℝ)) ⁻¹' s ∩ Set.Ico (k : ℝ) (k + 1) = (· - (k : ℝ)) ⁻¹' (s ∩ unitIco) by
     ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
     exact ⟨fun ⟨a, b, d⟩ => ⟨a, by linarith, by linarith⟩,
      fun ⟨a, b, d⟩ => ⟨a, by linarith, by linarith⟩⟩]
   exact (measurePreserving_sub_right volume (k : ℝ)).measure_preimage
    (hs.inter c1_1).nullMeasurableSet⟩)
private def c1_l (k : ℤ) (c : ℝ → ℝ) (hc : MemLp c 2 unitMeas) : RealL2 := (c1_B k hc).toLp _
private lemma c1_P (k : ℤ) (c : ℝ → ℝ) (hc : MemLp c 2 unitMeas) :
 (zak (c1_l k c hc) : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => (c p.1 : ℂ) * eChar (-k) p.2 := by
 set g := c1_l k c hc
 have hm : MemLp (fun p : ℝ × ℝ => (c p.1 : ℂ) * eChar (-k) p.2) 2 boxMeas :=
  (memLp_bdd_mul_box ((c1_6 _).comp continuous_snd).aestronglyMeasurable
   ((c1_Z.comp_memLp' hc).comp_measurePreserving c1_m) 1 zero_le_one
   (c1_A fun p => (eChar_norm _ p.2).le)).ae_eq (c1_A fun _ => mul_comm _ _)
 rw [c1_aa (tendsto_zak g) (tendsto_atTop_of_eventually_const
  fun K (hK : k.natAbs ≤ K) => Lp.ext_iff.mpr (by
   set S := (c1_N K)
   have hk : k ∈ S := Finset.mem_Icc.mpr (abs_le.mp (Int.abs_eq_natAbs k ▸ by exact_mod_cast hK))
   filter_upwards [zakFin_ae S g, hm.coeFn_toLp, ae_restrict_mem c1_9,
    (eventually_all_finset S).mpr fun j _ => c1_f.ae
     ((c1_aj (c1_8 (j : ℝ))
      (c1_B k hc).coeFn_toLp).filter_mono ae_restrict_le)] with p h1 h2 hb h3
   change zakFin S g p = hm.toLp _ p
   have he : (∑ j ∈ S, (g (p.1 + j) : ℂ) * eChar (-j) p.2) =
     ∑ j ∈ S, if j = k then (c p.1 : ℂ) * eChar (-k) p.2 else 0 := sum_congr rfl fun j hj => by
    rw [show g (p.1 + j) = _ from h3 j hj]
    by_cases e : j = k
    · subst e; simp [show p.1 + j ∈ Set.Ico (j : ℝ) (j + 1) from
       ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩]
    · have hn : p.1 + j ∉ Set.Ico (k : ℝ) (k + 1) := fun m => (lt_or_gt_of_ne e).elim
       (fun l => by
        linarith [m.1, hb.1.2, (by exact_mod_cast Int.add_one_le_iff.mpr l : (j : ℝ) + 1 ≤ k)])
       (fun l => by
        linarith [m.2, hb.1.1, (by exact_mod_cast Int.add_one_le_iff.mpr l : (k : ℝ) + 1 ≤ j)])
      simp [e, hn]
   rw [h1, h2, he, sum_ite_eq' S k, if_pos hk]))]
 exact hm.coeFn_toLp
private def c1_a (S : Finset ℤ) (H : BoxL2) : RealL2 := ∑ k ∈ S, c1_l k (c1_t k H) (c1_u k H)
private lemma c1_C (S : Finset ℤ) {H : BoxL2} (hH : IsConjSym H) :
 (zak (c1_a S H) : ℝ × ℝ → ℂ) =ᵐ[boxMeas]
  fun p => ∑ k ∈ S, fourierSliceC k H p.1 * eChar (-k) p.2 := by
 classical
 induction S using Finset.induction_on with
 | empty => simp only [c1_a, sum_empty, zak_zero]; exact Lp.coeFn_zero ℂ 2 boxMeas
 | @insert k s hk ih =>
  rw [show c1_a (insert k s) H = c1_l k _ (c1_u k H) + c1_a s H by simp [c1_a, sum_insert hk],
   zak_add]
  have h' : ∀ᵐ p ∂unitMeas.prod unitMeas, H (p.1, 1 - p.2) = star (H p) := by rwa [← c1_0]
  filter_upwards [Lp.coeFn_add (zak (c1_l k _ (c1_u k H))) (zak (c1_a s H)), c1_P k _ (c1_u k H),
   c1_f.ae ((ae_ae_of_ae_prod h').mono fun u hu => by
    have hs : (starRingEnd ℂ) (fourierSliceC k H u) = fourierSliceC k H u :=
     (integral_conj.symm.trans (c1_I (hu.mono fun t e => by
      dsimp only; rw [map_mul, ← c1_4, ← e, ← eChar_neg, ← eChar_one_sub]))).trans
      (c1_al.integral_comp c1_q fun t => H (u, t) * eChar k t)
    exact show (c1_t k H u : ℂ) = fourierSliceC k H u from
     Complex.ext rfl (by have := congrArg Complex.im hs; simp at this ⊢; linarith)),
   ih] with p a b c d
  rw [a, Pi.add_apply, b, c, d, sum_insert hk]
private lemma c1_Q (S : Finset ℤ) {H : BoxL2} (hH : IsConjSym H) :
 ‖H - zak (c1_a S H)‖ ^ 2 = ‖H‖ ^ 2 - ∑ k ∈ S, ∫ u, ‖fourierSliceC k H u‖ ^ 2 ∂unitMeas := by
 have hi : Integrable (fun p : ℝ × ℝ => ‖H p‖ ^ 2) (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact c1_M H
 have hd : Integrable (fun p : ℝ × ℝ => ‖H p - ∑ k ∈ S, fourierSliceC k H p.1 * eChar (-k) p.2‖ ^ 2)
   (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact ((Lp.memLp H).sub
   ((Lp.memLp (zak (c1_a S H))).ae_eq (c1_C S hH))).norm.integrable_sq
 have hf : ∀ k, Integrable (fun u => ‖fourierSliceC k H u‖ ^ 2) unitMeas := fun k =>
  (c1_am k H).norm.integrable_sq
 have hc : (∫ p, ‖(H - zak (c1_a S H) : BoxL2) p‖ ^ 2 ∂boxMeas) =
   ∫ p, ‖H p - ∑ k ∈ S, fourierSliceC k H p.1 * eChar (-k) p.2‖ ^ 2 ∂unitMeas.prod unitMeas := by
  rw [← c1_0]; exact c1_I (((Lp.coeFn_sub H (zak (c1_a S H))).and
   (c1_C S hH)).mono fun p ⟨a, b⟩ => by dsimp only; rw [a, Pi.sub_apply, b])
 have hc2 : (∫ p, ‖H p‖ ^ 2 ∂boxMeas) = ∫ p, ‖H p‖ ^ 2 ∂unitMeas.prod unitMeas := by
  rw [← c1_0]
 rw [c1_5, c1_5, hc, hc2, integral_prod _ hd, integral_prod _ hi,
  ← integral_finsetSum S fun k _ => hf k,
  ← integral_sub hi.integral_prod_left (integrable_finsetSum S fun k _ => hf k)]
 have ha := c1_ac H
 have mK : ∀ᵐ p ∂unitMeas.prod unitMeas, H p = ha.mk H p := by
  rw [← c1_0]; exact ha.ae_eq_mk
 refine c1_I (((ae_ae_of_ae_prod mK).and hi.prod_right_ae).mono fun u ⟨hq, hu2⟩ => ?_)
 have huA : AEStronglyMeasurable (fun t => H (u, t)) unitMeas :=
  (ha.stronglyMeasurable_mk.measurable.comp measurable_prodMk_left).aestronglyMeasurable.congr
   (hq.mono fun _ h => h.symm)
 set P : ℝ → ℂ := fun t => ∑ k ∈ S, fourierSliceC k H u * eChar (-k) t
 have cK : ∀ k, Integrable (fun t => star (fourierSliceC k H u) * (H (u, t) * eChar k t))
   unitMeas := fun k => ((((memLp_two_iff_integrable_sq_norm huA).mpr hu2).integrable
  one_le_two).norm.const_mul ‖fourierSliceC k H u‖).mono'
   ((huA.mul (c1_6 k).aestronglyMeasurable).const_mul _)
   (c1_A fun t => by rw [norm_mul, norm_star, norm_mul, eChar_norm, mul_one])
 have cR : (fun t => H (u, t) * star (P t)) = fun t => ∑ k ∈ S,
   star (fourierSliceC k H u) * (H (u, t) * eChar k t) := by
  ext t; simp only [P, star_sum, mul_sum]; refine sum_congr rfl fun k _ => ?_
  rw [star_mul', ← eChar_neg, neg_neg]; ring
 have ci : Integrable (fun t => H (u, t) * star (P t)) unitMeas :=
  cR ▸ integrable_finsetSum S fun k _ => cK k
 have P2 : Integrable (fun t => ‖P t‖ ^ 2) unitMeas :=
  c1_d ((continuous_finsetSum S fun k _ => continuous_const.mul (c1_6 _)).norm.pow 2)
 have cV : (∫ t, (H (u, t) * star (P t)).re ∂unitMeas) = ∑ k ∈ S, ‖fourierSliceC k H u‖ ^ 2 := by
  rw [show (∫ t, (H (u, t) * star (P t)).re ∂unitMeas) =
    (∫ t, H (u, t) * star (P t) ∂unitMeas).re from c1_7.integral_comp_comm ci,
   cR, integral_finsetSum S fun k _ => cK k, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [c1_O]; change (star (fourierSliceC k H u) * fourierSliceC k H u).re = _
  rw [mul_comm, c1_4, Complex.mul_conj, c1_Y, Complex.ofReal_re]
 have pV := c1_i S (fun k => fourierSliceC k H u) (-·) fun _ _ _ _ h => neg_injective h
 have ri : Integrable (fun t => (H (u, t) * star (P t)).re) unitMeas := c1_7.integrable_comp ci
 change (∫ t, ‖H (u, t) - P t‖ ^ 2 ∂unitMeas) = _
 rw [c1_I (c1_A fun t => show ‖H (u, t) - P t‖ ^ 2 =
   ‖H (u, t)‖ ^ 2 - 2 * (H (u, t) * star (P t)).re + ‖P t‖ ^ 2 by
   simp only [← c1_Y, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, c1_4, Complex.conj_re, Complex.conj_im]; ring),
  integral_add (f := fun t => ‖H (u, t)‖ ^ 2 - 2 * (H (u, t) * star (P t)).re)
   (hu2.sub (ri.const_mul 2)) P2,
  integral_sub (f := fun t => ‖H (u, t)‖ ^ 2) hu2 (ri.const_mul 2),
  c1_O, cV, show (∫ t, ‖P t‖ ^ 2 ∂unitMeas) = _ from pV]; ring
private lemma exists_zak_of_memLp (G : ℝ × ℝ → ℂ) (hG : MemLp G 2 boxMeas)
  (sy : ∀ᵐ p ∂boxMeas, G (p.1, 1 - p.2) = star (G p)) :
  ∃ f : RealL2, (zak f : ℝ × ℝ → ℂ) =ᵐ[boxMeas] G := by
 set H : BoxL2 := hG.toLp G
 have hH : IsConjSym H := ((hG.coeFn_toLp.and (c1_aj c1_s hG.coeFn_toLp)).and sy).mono
  fun _ ⟨⟨a, b⟩, c⟩ => by rw [b, a, c]
 set s : ℕ → RealL2 := fun K => c1_a (c1_N K) H
 have hi : Integrable (fun p : ℝ × ℝ => ‖H p‖ ^ 2) (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact c1_M H
 have he : ‖H‖ ^ 2 = ∫ u, (∫ t, ‖H (u, t)‖ ^ 2 ∂unitMeas) ∂unitMeas := by
  rw [c1_5, ← integral_prod _ hi, ← c1_0]
 have hF : Tendsto (fun K : ℕ => ∫ u, (∑ k ∈ c1_N K, ‖fourierSliceC k H u‖ ^ 2) ∂unitMeas)
   atTop (nhds (‖H‖ ^ 2)) := by
  rw [he]; refine tendsto_integral_of_dominated_convergence _ (fun K => aestronglyMeasurable_fun_sum
   _ fun k _ => (c1_am k H).aestronglyMeasurable.norm.pow 2) hi.integral_prod_left
   (fun K => (c1_z H).mono fun u hu => ?_) ((c1_z H).mono fun _ hu => hu.comp c1_j)
  rw [norm_of_nonneg (sum_nonneg fun _ _ => c1_av _)]
  exact hu.tsum_eq ▸ hu.summable.sum_le_tsum _ fun _ _ => c1_av _
 have h0 : Tendsto (fun K => ‖H‖ ^ 2 - ∫ u, (∑ k ∈ c1_N K, ‖fourierSliceC k H u‖ ^ 2) ∂unitMeas)
   atTop (nhds 0) := by
  have h := (tendsto_const_nhds (x := ‖H‖ ^ 2)).sub hF; rwa [sub_self] at h
 have hc : Tendsto (fun K => zak (s K)) atTop (nhds H) :=
  c1_J.mpr (c1_h (fun _ => c1_aw _) (h0.congr fun K => by
   rw [norm_sub_rev, c1_Q _ hH, integral_finsetSum (c1_N K)
    fun k _ => (c1_am k H).norm.integrable_sq]))
 rcases cauchySeq_tendsto_of_complete (show CauchySeq s from Metric.cauchySeq_iff.mpr fun e he =>
  let ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq e he
  ⟨K, fun m hm n hn => by
   simpa only [dist_eq_norm, ← zak_norm, zak_sub] using hK m hm n hn⟩) with ⟨f, hf⟩
 have eH : zak f = H := c1_aa (c1_J.mpr (by
  simpa only [← zak_sub, zak_norm] using c1_J.mp hf)) hc
 exact ⟨f, eH ▸ hG.coeFn_toLp⟩
private lemma exists_zak_real_fiber (h : ℝ → ℝ) (hm : MemLp h 2 unitMeas)
 (sy : ∀ᵐ θ ∂unitMeas, h (1 - θ) = h θ) :
 ∃ f : RealL2, ((zak f : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => (h p.2 : ℂ)) ∧
  ‖f‖ ^ 2 = ∫ θ, h θ ^ 2 ∂unitMeas := by
 have mP : MeasurePreserving Prod.snd boxMeas unitMeas := by
  rw [c1_0]; exact ⟨measurable_snd, by simp⟩
 rcases exists_zak_of_memLp _ ((c1_Z.comp_memLp' hm).comp_measurePreserving mP)
  ((c1_ak.ae sy).mono fun p e => by
   change (h (1 - p.2) : ℂ) = star (h p.2 : ℂ); rw [e, c1_4, c1_X]) with ⟨f, hf⟩
 refine ⟨f, hf, ?_⟩
 rw [← zak_norm, c1_5, c1_I (hf.mono fun p e =>
   show ‖zak f p‖ ^ 2 = (1 : ℝ) * h p.2 ^ 2 by simp [e, sq_abs]),
  c1_0, integral_prod_mul (fun _ : ℝ => (1 : ℝ)) fun t => h t ^ 2]
 simp [measureReal_def]
private lemma graph_tendsto_iff_zak (Φ : ℕ → ℝ → ℂ) {T : ℕ → RealL2 → RealL2}
 (hT : ∀ N f, (zak (T N f) : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => Φ N p.2 * zak f p) (f g : RealL2) :
 Tendsto (fun N => T N f) atTop (nhds g) ↔
  Tendsto (fun N => ∫ p, ‖Φ N p.2 * zak f p - zak g p‖ ^ 2 ∂boxMeas) atTop (nhds 0) := by
 have he : ∀ N, ‖T N f - g‖ ^ 2 = ∫ p, ‖Φ N p.2 * zak f p - zak g p‖ ^ 2 ∂boxMeas := fun N => by
  rw [← zak_norm, zak_sub, c1_5]
  exact c1_I (((Lp.coeFn_sub (zak (T N f)) (zak g)).and (hT N f)).mono
   fun p ⟨a, b⟩ => by dsimp only; rw [a, Pi.sub_apply, b])
 simp_rw [← he]; rw [c1_J]
 exact ⟨fun h => by simpa using h.pow 2, c1_h fun _ => c1_aw _⟩
private def IsGenL2Set (Φ : ℕ → ℝ → ℂ) (E : Set ℝ) : Prop := MeasurableSet E ∧ E ⊆ unitIco ∧ ∃ w : ℝ
 → ℂ, Measurable w ∧ Filter.Tendsto (fun N => ∫⁻ θ in E, ENNReal.ofReal (‖Φ N θ - w θ‖ ^ 2))
 Filter.atTop (nhds 0)
private def HasMaxGenL2 (Φ : ℕ → ℝ → ℂ) (Ω : Set ℝ) (w : ℝ → ℂ) : Prop := MeasurableSet Ω ∧ Ω ⊆
 unitIco ∧ Measurable w ∧ (∃ E : ℕ → Set ℝ, (∀ k : ℕ, MeasurableSet (E k) ∧ E k ⊆ Ω ∧ Filter.Tendsto
 (fun N => ∫⁻ θ in E k, ENNReal.ofReal (‖Φ N θ - w θ‖ ^ 2)) Filter.atTop (nhds 0)) ∧ Ω = ⋃ k : ℕ, E
 k) ∧ ∀ F : Set ℝ, IsGenL2Set Φ F → MeasureTheory.volume (F \ Ω) = 0
private lemma c1_D {E : Set ℝ} {Φ : ℕ → ℝ → ℂ} (F1 : ∀ N, Measurable (Φ N))
 {w₁ w₂ : ℝ → ℂ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
 (ht₁ : Tendsto (fun N => ∫⁻ t in E, c1_r (‖Φ N t - w₁ t‖ ^ 2)) atTop (nhds 0))
 (ht₂ : Tendsto (fun N => ∫⁻ t in E, c1_r (‖Φ N t - w₂ t‖ ^ 2)) atTop (nhds 0)) :
 ∀ᵐ t ∂volume.restrict E, w₁ t = w₂ t := by
 rcases c1_c (fun n => (F1 n).aemeasurable) hw₁.aemeasurable ht₁ with ⟨φ, f1, h1⟩
 rcases c1_c (fun k => (F1 (φ k)).aemeasurable) hw₂.aemeasurable
  (ht₂.comp f1.tendsto_atTop) with ⟨ψ, p1, h2⟩
 filter_upwards [h1, h2] with t a b using c1_aa (a.comp p1.tendsto_atTop) b
private lemma c1_S {Φ : ℕ → ℝ → ℂ} {A B : Set ℝ}
 (hA : IsGenL2Set Φ A) (hB : IsGenL2Set Φ B) : IsGenL2Set Φ (A ∪ B) := by
 rcases hA with ⟨mA, uA, u, hu, tA⟩; rcases hB with ⟨mB, uB, v, hv, tB⟩
 set w : ℝ → ℂ := fun t => A.indicator u t + (B \ A).indicator v t
 have ht : Tendsto (fun N => (∫⁻ t in A, c1_r (‖Φ N t - u t‖ ^ 2)) +
   ∫⁻ t in B \ A, c1_r (‖Φ N t - v t‖ ^ 2)) atTop (nhds 0) := by
  simpa using tA.add (c1_ad (fun _ => c1_ab Set.sdiff_subset) tB)
 refine ⟨mA.union mB, Set.union_subset uA uB, w, (hu.indicator mA).add (hv.indicator (mB.diff mA)),
  ht.congr fun N => ?_⟩
 rw [← Set.union_sdiff_self, lintegral_union (mB.diff mA) disjoint_sdiff_self_right]; congr 1
 · exact (setLIntegral_congr_fun mA fun t h => by
    simp [w, h, show t ∉ B \ A from fun q => q.2 h]).symm
 · exact (setLIntegral_congr_fun (mB.diff mA) fun t h => by simp [w, h, h.2]).symm
private lemma exists_hasMaxGenL2 {Φ : ℕ → ℝ → ℂ} : ∃ Ω w, HasMaxGenL2 Φ Ω w := by
 set S : Set ENNReal := {x | ∃ F, IsGenL2Set Φ F ∧ x = volume F}; set α := sSup S
 have hα : α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (sSup_le fun _ ⟨F, h, e⟩ =>
  e ▸ (measure_mono h.2.1).trans_eq (by rw [volume_Ico, sub_zero, ofReal_one]))
 have hx : ∀ k : ℕ, ∃ F, IsGenL2Set Φ F ∧ α ≤ volume F + ((k : ENNReal) + 1)⁻¹ := fun k => by
  by_cases h0 : α = 0
  · exact ⟨∅, ⟨.empty, Set.empty_subset _, 0, measurable_const, by simp⟩, by simp [h0]⟩
  · rcases lt_sSup_iff.mp (ENNReal.sub_lt_self hα h0 (ENNReal.inv_ne_zero.mpr
     (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)))
     with ⟨_, ⟨F, h, rfl⟩, l⟩
    exact ⟨F, h, tsub_le_iff_right.mp l.le⟩
 choose F hF hv using hx; choose w hw ht using fun k => (hF k).2.2
 set D := disjointed F; have Dm : ∀ k, MeasurableSet (D k) := .disjointed fun k => (hF k).1
 have dj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed F
 set Ω := ⋃ k, F k; have Oe : Ω = ⋃ k, D k := (iUnion_disjointed (f := F)).symm
 have hΩm : MeasurableSet Ω := .iUnion fun k => (hF k).1
 set W : ℝ → ℂ := fun t => ∑' k, (D k).indicator (w k) t
 have Wa : ∀ k, ∀ t ∈ D k, W t = w k t := fun k t m =>
  (tsum_eq_single k fun j h => c1_au (Set.disjoint_left.mp (dj h.symm) m) _).trans
   (c1_R m _)
 refine ⟨Ω, W, hΩm, iUnion_subset fun k => (hF k).2.1, measurable_of_tendsto_metrizable
  (fun M => measurable_sum _ fun k _ => (hw k).indicator (Dm k)) (tendsto_pi_nhds.mpr fun t => by
   by_cases h : ∃ k, t ∈ D k
   · rcases h with ⟨k, m⟩
     exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun M (hM : k + 1 ≤ M) =>
      (sum_eq_single k (fun j _ n => c1_au (Set.disjoint_left.mp (dj n.symm) m) _)
       fun n => (n (Finset.mem_range.mpr (Nat.lt_of_lt_of_le k.lt_succ_self hM))).elim).trans
       ((c1_R m _).trans (Wa k t m).symm)
   · have hn : ∀ k, t ∉ D k := fun k m => h ⟨k, m⟩
     simp [W, hn]),
  ⟨D, fun k => ⟨Dm k, Oe ▸ subset_iUnion D k,
   (c1_ad (fun _ => c1_ab (disjointed_subset F k)) (ht k)).congr fun N =>
    setLIntegral_congr_fun (Dm k) fun t m => by rw [Wa k t m]⟩, Oe⟩,
  fun G hG => ?_⟩
 have t0 : Tendsto (fun k : ℕ => ((k : ENNReal) + 1)⁻¹) atTop (nhds 0) := by
  simpa only [ENNReal.inv_top] using tendsto_inv_iff.mpr
   ((ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)).congr fun _ => by simp)
 refine le_antisymm (ge_of_tendsto t0 (c1_A fun k => ?_)) bot_le
 have hd : IsGenL2Set Φ (G \ Ω) := let ⟨_, u, v, m, t⟩ := hG
  ⟨hG.1.diff hΩm, Set.sdiff_subset.trans u, v, m,
   c1_ad (fun _ => c1_ab Set.sdiff_subset) t⟩
 have h1 : volume (F k) + volume (G \ Ω) ≤ α := by
  rw [← measure_union (Set.disjoint_left.mpr fun _ a b => b.2 (mem_iUnion.mpr ⟨k, a⟩)) hd.1]
  exact le_sSup ⟨_, c1_S (hF k) hd, rfl⟩
 exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top hα (le_sSup ⟨_, hF k, rfl⟩))).mp
  (h1.trans (hv k))
private lemma hasMaxGenL2_unique {Φ : ℕ → ℝ → ℂ} (F1 : ∀ N, Measurable (Φ N))
 {Ω₁ Ω₂ : Set ℝ} {w₁ w₂ : ℝ → ℂ} (h₁ : HasMaxGenL2 Φ Ω₁ w₁) (h₂ : HasMaxGenL2 Φ Ω₂ w₂) :
 volume (Ω₁ \ Ω₂) = 0 ∧ volume (Ω₂ \ Ω₁) = 0 ∧ ∀ᵐ θ ∂volume.restrict Ω₁, w₁ θ = w₂ θ := by
 rcases h₁ with ⟨hm₁, hu₁, hw₁, ⟨E₁, hE₁, he₁⟩, hx₁⟩
 rcases h₂ with ⟨_, hu₂, hw₂, ⟨E₂, hE₂, he₂⟩, hx₂⟩
 have h12 : volume (Ω₁ \ Ω₂) = 0 := he₁ ▸ iUnion_sdiff _ _ ▸ measure_iUnion_null fun k =>
  hx₂ _ ⟨(hE₁ k).1, (hE₁ k).2.1.trans hu₁, w₁, hw₁, (hE₁ k).2.2⟩
 refine ⟨h12, he₂ ▸ iUnion_sdiff _ _ ▸ measure_iUnion_null fun k =>
  hx₁ _ ⟨(hE₂ k).1, (hE₂ k).2.1.trans hu₂, w₂, hw₂, (hE₂ k).2.2⟩, (ae_restrict_iff' hm₁).mpr ?_⟩
 filter_upwards [compl_mem_ae_iff.mpr h12, ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
  (ae_restrict_iff' ((hE₁ j).1.inter (hE₂ k).1)).mp (c1_D F1 hw₁ hw₂
   (c1_ad (fun _ => c1_ab c1_W) (hE₁ j).2.2)
   (c1_ad (fun _ => c1_ab Set.inter_subset_right) (hE₂ k).2.2))]
  with t hn hp m₁
 rcases mem_iUnion.mp (he₁ ▸ m₁) with ⟨j, hj⟩
 rcases mem_iUnion.mp (he₂ ▸ by_contra fun m₂ => hn ⟨m₁, m₂⟩) with ⟨k, hk⟩
 exact hp j k ⟨hj, hk⟩
private lemma hasMaxGenL2_conjSym {Φ : ℕ → ℝ → ℂ} (F1 : ∀ N, Measurable (Φ N))
 (sy : ∀ N θ, Φ N (1 - θ) = star (Φ N θ)) {Ω : Set ℝ} {w : ℝ → ℂ} (hO : HasMaxGenL2 Φ Ω w) :
 ∃ Os, MeasurableSet Os ∧ Os ⊆ Ω ∩ Set.Ioo (0 : ℝ) 1 ∧ volume (Ω \ Os) = 0 ∧
  (∀ θ, θ ∈ Os → 1 - θ ∈ Os) ∧ ∀ θ ∈ Os, w (1 - θ) = star (w θ) := by
 rcases hO with ⟨hΩm, Ou, hw, ⟨E, hE, Oe⟩, mx⟩
 let fl : ℝ → ℝ := (1 - ·); have fM : Measurable fl := measurable_const.sub measurable_id
 let F : ℕ → Set ℝ := fun k => fl ⁻¹' (E k ∩ Set.Ioo 0 1)
 have Fm : ∀ k, MeasurableSet (F k) := fun k => ((hE k).1.inter measurableSet_Ioo).preimage fM
 have Ft : ∀ k, Tendsto (fun N => ∫⁻ t in F k, c1_r (‖Φ N t - star (w (1 - t))‖ ^ 2))
   atTop (nhds 0) := fun k =>
  (c1_ad (fun _ => c1_ab c1_W) (hE k).2.2).congr fun N => by
   rw [← c1_U.setLIntegral_comp_preimage_emb c1_q _ (E k ∩ Set.Ioo 0 1)]
   exact setLIntegral_congr_fun (Fm k) fun t _ => by
    rw [sy N t, ← star_star (w (1 - t)), ← star_sub, norm_star, star_star]
 have wM : Measurable fun t => star (w (1 - t)) := continuous_star.measurable.comp (hw.comp fM)
 have fN : ∀ k, volume (F k \ Ω) = 0 := fun k => mx _ ⟨Fm k, fun t h =>
  ⟨by linarith [h.2.2], by linarith [h.2.1]⟩, _, wM, Ft k⟩
 set Q := {t ∈ Ω ∩ Set.Ioo (0 : ℝ) 1 | 1 - t ∈ Ω ∧ w (1 - t) = star (w t)}
 have zM : MeasurableSet Q := (hΩm.inter measurableSet_Ioo).inter ((hΩm.preimage fM).inter
   (measurableSet_eq_fun (hw.comp fM) (continuous_star.measurable.comp hw)))
 have zN : ∀ᵐ t, t ∉ Ω \ Q := by
  filter_upwards [compl_mem_ae_iff.mpr (volume_singleton (a := (0 : ℝ))),
   ae_all_iff.mpr fun k => compl_mem_ae_iff.mpr ((c1_U.measure_preimage
    ((Fm k).diff hΩm).nullMeasurableSet).trans (fN k)),
   ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => (ae_restrict_iff' ((hE j).1.inter (Fm k))).mp
    (c1_D F1 hw wM (c1_ad (fun _ => c1_ab c1_W) (hE j).2.2)
     (c1_ad (fun _ => c1_ab Set.inter_subset_right) (Ft k)))]
   with t h0 hf he ⟨mΩ, mn⟩
  have hI : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (Ou mΩ).1 (Ne.symm fun q => h0 q), (Ou mΩ).2⟩
  rcases mem_iUnion.mp (Oe ▸ mΩ) with ⟨j, hj⟩
  have m1 : 1 - t ∈ Ω := by_contra fun n =>
   hf j ⟨by simpa [F, fl] using And.intro hj ⟨hI.2, hI.1⟩, n⟩
  rcases mem_iUnion.mp (Oe ▸ m1) with ⟨k, hk⟩
  have hw' := congrArg star (he j k ⟨hj, hk, by linarith [hI.2], by linarith [hI.1]⟩).symm
  exact mn ⟨⟨mΩ, hI⟩, m1, by simpa using hw'⟩
 have zN : volume (Ω \ Q) = 0 :=
  measure_mono_null (show Ω \ Q ⊆ {a | ¬a ∉ Ω \ Q} from fun _ m n => n m) (ae_iff.mp zN)
 exact ⟨Q ∩ fl ⁻¹' Q, zM.inter (zM.preimage fM),
  c1_W.trans c1_W,
  measure_mono_null (fun t ⟨m, n⟩ => by
   by_cases h : t ∈ Q
   · exact Or.inr ⟨h.2.1, fun q => n ⟨h, q⟩⟩
   · exact Or.inl ⟨m, h⟩) (measure_union_null zN
    ((c1_U.measure_preimage (hΩm.diff
     zM).nullMeasurableSet).trans zN)),
  fun t ⟨a, b⟩ => ⟨b, by simpa [fl] using a⟩, fun _ h => h.1.2.2⟩
private lemma c1_E (a : ℕ → ℝ) (E : Set ℝ) :
 IsLocalL2Set a E ↔ IsGenL2Set (fun N t => (cosinePartialSum a N t : ℂ)) E :=
 ⟨fun ⟨m, u, s, hs, ht⟩ => ⟨m, u, fun t => s t, c1_af.measurable.comp hs, by
   simpa only [← Complex.ofReal_sub, c1_3, norm_eq_abs, sq_abs] using ht⟩,
  fun ⟨m, u, w, hw, ht⟩ => ⟨m, u, fun t => (w t).re, c1_ae.comp hw,
   c1_ad (fun N => lintegral_mono fun t => ofReal_le_ofReal (by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
     (by simpa using c1_ag ((cosinePartialSum a N t : ℂ) - w t)) 2)) ht⟩⟩
private lemma hasLocalL2Symbol_iff_gen (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ) :
 HasLocalL2Symbol a Ω s ↔
  HasMaxGenL2 (fun N θ => (cosinePartialSum a N θ : ℂ)) Ω (fun θ => (s θ : ℂ)) := by
 have hn : ∀ N t, ‖(cosinePartialSum a N t : ℂ) - s t‖ ^ 2 = (cosinePartialSum a N t - s t) ^ 2 :=
  fun _ _ => by rw [← Complex.ofReal_sub, c1_3, norm_eq_abs, sq_abs]
 have hm : Measurable s ↔ Measurable fun t => (s t : ℂ) :=
  ⟨c1_af.measurable.comp, c1_ae.comp⟩
 simp only [HasLocalL2Symbol, HasMaxGenL2, hn, hm, c1_E]
private lemma continuous_cosinePartialSum (a : ℕ → ℝ) (N : ℕ) :
  Continuous (cosinePartialSum a N) := by
 unfold cosinePartialSum; fun_prop
private lemma continuous_expPartialSum (a : ℕ → ℝ) (N : ℕ) : Continuous (expPartialSum a N) := by
 unfold expPartialSum; fun_prop
private lemma cosinePartialSum_one_sub (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
 cosinePartialSum a N (1 - θ) = cosinePartialSum a N θ := by
 simp only [cosinePartialSum]; congr 1; refine sum_congr rfl fun n _ => ?_; congr 1
 rw [show 2 * c1_p * n * (1 - θ) = -(2 * c1_p * n * θ) + (n : ℤ) * (2 * c1_p) by push_cast; ring,
  cos_add_int_mul_two_pi, cos_neg]
private lemma expPartialSum_one_sub (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
 expPartialSum a N (1 - θ) = star (expPartialSum a N θ) := by
 simp [c1_2, eChar_one_sub, eChar_neg]
private lemma exists_hasLocalL2Symbol (a : ℕ → ℝ) : ∃ Ω s, HasLocalL2Symbol a Ω s := by
 rcases exists_hasMaxGenL2 (Φ := fun N t => (cosinePartialSum a N t : ℂ))
  with ⟨Ω, w, m, u, hw, ⟨E, hE, e⟩, hx⟩
 exact ⟨Ω, fun t => (w t).re, m, u, c1_ae.comp hw,
  ⟨E, fun k => ⟨(hE k).1, (hE k).2.1, c1_ad (fun N => lintegral_mono fun t =>
   ofReal_le_ofReal (sq_abs (cosinePartialSum a N t - (w t).re) ▸ pow_le_pow_left₀ (abs_nonneg _)
    (by simpa using c1_ag ((cosinePartialSum a N t : ℂ) - w t)) 2))
   (hE k).2.2⟩, e⟩, fun F hF => hx F ((c1_E a F).mp hF)⟩
private lemma exists_hasSepLocalL2Symbol (a : ℕ → ℝ) : ∃ Ω e, HasSepLocalL2Symbol a Ω e :=
 exists_hasMaxGenL2
private lemma genL2_integral_tendsto {Φ : ℕ → ℝ → ℂ} (Fc : ∀ N, Continuous (Φ N))
 {E : Set ℝ} {w : ℝ → ℂ} (hw : Measurable w)
 (ht : Tendsto (fun N => ∫⁻ θ in E, ENNReal.ofReal (‖Φ N θ - w θ‖ ^ 2)) atTop (nhds 0)) :
 Tendsto (fun N => ∫ θ in E, ‖Φ N θ - w θ‖ ^ 2) atTop (nhds 0) := by
 have h0 : Tendsto (fun N => (∫⁻ θ in E, c1_r (‖Φ N θ - w θ‖ ^ 2)).toReal) atTop (nhds 0) := by
  simpa only [Function.comp_def, toReal_zero] using
   (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
 exact h0.congr' ((ht.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun N _ =>
  (integral_eq_lintegral_of_nonneg_ae (c1_A fun _ => c1_av _)
   (show Measurable fun θ => ‖Φ N θ - w θ‖ ^ 2 from
    (((Fc N).measurable.sub hw).norm.pow_const 2)).aestronglyMeasurable).symm)
private lemma genL2_fiber_sq {f h : ℝ → ℂ} {z : ℂ} {d : ℝ} (hd : 0 < d)
 (hA : d ≤ ∫ u, ‖f u‖ ^ 2 ∂unitMeas) (uF : Integrable (fun u => ‖f u‖ ^ 2) unitMeas)
 (uD : Integrable (fun u => ‖z * f u - h u‖ ^ 2) unitMeas)
 (uP : Integrable (fun u => ‖f u‖ * ‖z * f u - h u‖) unitMeas)
 (uG : Integrable (fun u => star (f u) * h u) unitMeas) :
 c1_r (‖z - (∫ u, star (f u) * h u ∂unitMeas) / (∫ u, ‖f u‖ ^ 2 ∂unitMeas)‖ ^ 2) ≤
  c1_r d⁻¹ * c1_r (∫ u, ‖z * f u - h u‖ ^ 2 ∂unitMeas) := by
 set rv : ℝ := ∫ u, ‖f u‖ ^ 2 ∂unitMeas
 set sv : ℂ := ∫ u, star (f u) * h u ∂unitMeas
 have hr : 0 < rv := hd.trans_le hA
 rw [← ofReal_mul (inv_nonneg.mpr hd.le)]; refine ofReal_le_ofReal ?_
 rw [← div_eq_inv_mul, le_div_iff₀' hd]
 have he : (z - sv / rv) * rv = ∫ u, star (f u) * (z * f u - h u) ∂unitMeas := by
  rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),
   show (rv : ℂ) = ∫ u, ((‖f u‖ ^ 2 : ℝ) : ℂ) ∂unitMeas by
    simpa only [Complex.ofRealCLM_apply] using (c1_Z.integral_comp_comm uF).symm, ← c1_O]
  exact (integral_sub (f := fun u => z * ((‖f u‖ ^ 2 : ℝ) : ℂ)) (uF.ofReal.const_mul z)
   uG).symm.trans (c1_I (c1_A fun u => by
   dsimp only; rw [mul_sub, ← mul_assoc, mul_comm (star _) z, mul_assoc,
    show star (f u) * f u = ((‖f u‖ ^ 2 : ℝ) : ℂ) by
     rw [mul_comm, c1_4, Complex.mul_conj, c1_Y]]))
 have hn : ‖z - sv / rv‖ * rv ≤ ∫ u, ‖f u‖ * ‖z * f u - h u‖ ∂unitMeas := by
  rw [show ‖z - sv / rv‖ * rv = ‖(z - sv / rv) * rv‖ by
   rw [norm_mul, c1_3, norm_of_nonneg hr.le], he]
  exact (norm_integral_le_integral_norm _).trans_eq
   (c1_I (c1_A fun u => by dsimp only; rw [norm_mul, norm_star]))
 have hq := sq_le_sq' (by linarith only [hn, mul_nonneg (c1_aw (z - sv / rv)) hr.le]) hn
 have cs : _ ≤ rv * _ := unit_cauchy_schwarz_sq uF uD uP
 rw [mul_pow] at hq
 have h2 : ‖z - sv / rv‖ ^ 2 * rv ≤ ∫ u, ‖z * f u - h u‖ ^ 2 ∂unitMeas :=
  le_of_mul_le_mul_right (by nlinarith only [hq, cs]) hr
 rw [mul_comm]; exact (c1_K hA (c1_av _)).trans h2
private lemma genL2_limit_mem {Φ : ℕ → ℝ → ℂ} (Fc : ∀ N, Continuous (Φ N))
 {Ω : Set ℝ} {w : ℝ → ℂ} (hO : HasMaxGenL2 Φ Ω w) (f : RealL2) (G : BoxL2)
 (ht : Tendsto (fun N => ∫ p, ‖Φ N p.2 * zak f p - G p‖ ^ 2 ∂boxMeas) atTop (nhds 0)) :
 (∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak f p = 0) ∧ (∀ᵐ p ∂boxMeas, G p = w p.2 * zak f p) := by
 rcases hO with ⟨hΩm, _, hw, ⟨E, hE, Oe⟩, mx⟩
 have Fa := c1_ac (zak f); have Ga := c1_ac G
 set F := Fa.mk (zak f); set H := Ga.mk G
 have Fm : Measurable F := Fa.stronglyMeasurable_mk.measurable
 have Gm : Measurable H := Ga.stronglyMeasurable_mk.measurable
 have Fp : MemLp F 2 boxMeas := (Lp.memLp (zak f)).ae_eq Fa.ae_eq_mk
 have Gp : MemLp H 2 boxMeas := (Lp.memLp G).ae_eq Ga.ae_eq_mk
 have Df : ∀ N, MemLp (fun p : ℝ × ℝ => Φ N p.2 * F p - H p) 2 boxMeas := fun N => by
  rcases isCompact_Icc.exists_bound_of_continuousOn (Fc N).continuousOn with ⟨B, hB⟩
  exact (memLp_bdd_mul_box ((Fc N).comp continuous_snd).aestronglyMeasurable Fp (max B 0)
   (le_max_right _ _) (c1_ak.ae ((ae_restrict_mem c1_1).mono fun t h =>
    (hB t (Ico_subset_Icc_self h)).trans (le_max_left _ _)))).sub Gp
 have t0 : Tendsto (fun N => ∫⁻ p, c1_r (‖Φ N p.2 * F p - H p‖ ^ 2) ∂boxMeas) atTop (nhds 0) :=
  c1_k (fun N => (Df N).norm.integrable_sq) (ht.congr fun N =>
   c1_I ((Fa.ae_eq_mk.and Ga.ae_eq_mk).mono fun p ⟨a, b⟩ => by dsimp only; rw [a, b]))
 set r : ℝ → ℝ := fun t => ∫ u, ‖F (u, t)‖ ^ 2 ∂unitMeas
 set s : ℝ → ℂ := fun t => ∫ u, star (F (u, t)) * H (u, t) ∂unitMeas
 have rM : Measurable r := (Fm.norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable
 have wM : Measurable (fun t => s t / r t) :=
  ((continuous_star.measurable.comp Fm).mul
   Gm).stronglyMeasurable.integral_prod_left.measurable.div (c1_af.measurable.comp rM)
 have Fi : Integrable (fun p : ℝ × ℝ => ‖F p‖ ^ 2) (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact Fp.norm.integrable_sq
 have FG : Integrable (fun p : ℝ × ℝ => star (F p) * H p) (unitMeas.prod unitMeas) := by
  rw [← c1_0]; exact Fp.star.integrable_mul Gp
 have St : ∀ m : ℕ, IsGenL2Set Φ {t ∈ unitIco | 1 / ((m : ℝ) + 1) ≤ r t} := fun m => by
  set d : ℝ := 1 / ((m : ℝ) + 1); have hd : 0 < d := one_div_pos.mpr (Nat.cast_add_one_pos m)
  set A := {t ∈ unitIco | d ≤ r t}
  have Am : MeasurableSet A := c1_1.inter (measurableSet_le measurable_const rM)
  have tD : Tendsto (fun N => c1_r d⁻¹ * ∫⁻ p, c1_r (‖Φ N p.2 * F p - H p‖ ^ 2) ∂boxMeas)
    atTop (nhds 0) := by simpa using ENNReal.Tendsto.const_mul t0 (Or.inr (@ofReal_ne_top d⁻¹))
  refine ⟨Am, c1_W, _, wM, c1_ad (fun N => ?_) tD⟩
  have Di : Integrable (fun p : ℝ × ℝ => ‖Φ N p.2 * F p - H p‖ ^ 2) (unitMeas.prod unitMeas) := by
   rw [← c1_0]; exact (Df N).norm.integrable_sq
  have PI : Integrable (fun p : ℝ × ℝ => ‖F p‖ * ‖Φ N p.2 * F p - H p‖)
    (unitMeas.prod unitMeas) := by rw [← c1_0]; exact Fp.norm.integrable_mul (Df N).norm
  have sB : ∀ᵐ t ∂unitMeas, t ∈ A → c1_r (‖Φ N t - s t / r t‖ ^ 2) ≤
    c1_r d⁻¹ * c1_r (∫ u, ‖Φ N t * F (u, t) - H (u, t)‖ ^ 2 ∂unitMeas) := by
   filter_upwards [Fi.swap.prod_right_ae, Di.swap.prod_right_ae, PI.swap.prod_right_ae,
    FG.swap.prod_right_ae] with t uF uD uP uG hA
   exact genL2_fiber_sq hd hA.2 uF uD uP uG
  have Ds : Integrable (fun t => ∫ u, ‖Φ N t * F (u, t) - H (u, t)‖ ^ 2 ∂unitMeas) unitMeas :=
   Di.swap.integral_prod_left
  calc (∫⁻ t in A, c1_r (‖Φ N t - s t / r t‖ ^ 2))
   ≤ ∫⁻ t in A, c1_r d⁻¹ * c1_r (∫ u, ‖Φ N t * F (u, t) - H (u, t)‖ ^ 2 ∂unitMeas) :=
    lintegral_mono_ae (((ae_restrict_of_ae_restrict_of_subset c1_W sB).and
     (ae_restrict_mem Am)).mono fun t ⟨a, b⟩ => a b)
   _ ≤ c1_r d⁻¹ * ∫⁻ t, c1_r (∫ u, ‖Φ N t * F (u, t) - H (u, t)‖ ^ 2 ∂unitMeas) ∂unitMeas := by
    rw [← lintegral_const_mul'' _ Ds.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    exact c1_ab c1_W
   _ = c1_r d⁻¹ * ∫⁻ p, c1_r (‖Φ N p.2 * F p - H p‖ ^ 2) ∂boxMeas := by
    rw [← ofReal_integral_eq_lintegral_ofReal Ds (c1_A fun _ => integral_nonneg fun _ => c1_av _),
     ← integral_prod_symm _ Di, ← c1_0,
     ofReal_integral_eq_lintegral_ofReal (Df N).norm.integrable_sq (c1_A fun _ => c1_av _)]
 have ho : ∀ᵐ p ∂boxMeas, p.2 ∉ Ω → F p = 0 := by
  have hz : ∀ᵐ t ∂volume.restrict (unitIco \ Ω), r t = 0 := by
   rw [ae_restrict_iff' (c1_1.diff hΩm)]
   filter_upwards [ae_all_iff.mpr fun m => compl_mem_ae_iff.mpr (mx _ (St m))] with t h m
   refine le_antisymm (not_lt.mp fun hp => ?_) (integral_nonneg fun _ => c1_av _)
   rcases exists_nat_one_div_lt hp with ⟨k, hk⟩; exact h k ⟨⟨m.1, hk.le⟩, m.2⟩
  have iO : Integrable (fun p : ℝ × ℝ => ‖F p‖ ^ 2)
    (unitMeas.prod (volume.restrict (unitIco \ Ω))) :=
   Fi.mono_measure (prod_mono le_rfl (restrict_mono Set.sdiff_subset le_rfl))
  have rP : volume.restrict (unitIco ×ˢ (unitIco \ Ω)) =
    unitMeas.prod (volume.restrict (unitIco \ Ω)) := (prod_restrict _ _).symm
  have h0 : (∫ p in unitIco ×ˢ (unitIco \ Ω), ‖F p‖ ^ 2) = 0 := by
   rw [rP, integral_prod_symm _ iO]; exact integral_eq_zero_of_ae hz
  have ha := (integral_eq_zero_iff_of_nonneg_ae (c1_A fun _ => c1_av _)
   (show IntegrableOn _ _ volume by rwa [IntegrableOn, rP])).mp h0
  rw [ae_restrict_iff' c1_9]
  filter_upwards [(ae_restrict_iff' (c1_1.prod (c1_1.diff hΩm))).mp
   (show ∀ᵐ p ∂volume.restrict _,
    ‖F p‖ ^ 2 = 0 from ha)] with p hp hb n using norm_eq_zero.mp (sq_eq_zero_iff.mp (hp ⟨hb.1,
     hb.2, n⟩))
 rcases c1_c (fun N => (((Fc N).comp continuous_snd).measurable.mul Fm).aemeasurable)
  Gm.aemeasurable t0 with ⟨φ, f1, fT⟩
 have Ek : ∀ k, ∀ᵐ p ∂boxMeas, p.2 ∈ E k → H p = w p.2 * F p := fun k => by
  rcases c1_c (fun j => (Fc (φ j)).measurable.aemeasurable) hw.aemeasurable
   ((hE k).2.2.comp f1.tendsto_atTop) with ⟨ψ, p1, gT⟩
  filter_upwards [fT, c1_ak.ae (ae_restrict_of_ae ((ae_restrict_iff' (hE k).1).mp gT))]
   with p hp ht' m using c1_aa (hp.comp p1.tendsto_atTop) ((ht' m).mul_const (F p))
 refine ⟨(Fa.ae_eq_mk.and ho).mono fun p ⟨e, h⟩ n => e.trans (h n), ?_⟩
 filter_upwards [Fa.ae_eq_mk, Ga.ae_eq_mk, ho, fT, ae_all_iff.mpr Ek] with p e1 e2 o hp hk
 rw [e1, e2]; change H p = w p.2 * F p; by_cases h : p.2 ∈ Ω
 · rcases mem_iUnion.mp (Oe ▸ h) with ⟨k, m⟩; exact hk k m
 · rw [o h, mul_zero]; exact c1_aa hp (by simp [o h])
private lemma c1_g {S : Set ℝ} (h : volume S = 0) : ∀ᵐ p ∂boxMeas, p.2 ∉ S :=
 c1_ak.ae (ae_restrict_of_ae (compl_mem_ae_iff.mpr h))
private lemma c1_v {u : ℕ → RealL2} {f : RealL2} (ht : Tendsto u atTop (nhds f)) :
 ∃ φ : ℕ → ℕ, StrictMono φ ∧
  ∀ᵐ p ∂boxMeas, Tendsto (fun k => zak (u (φ k)) p) atTop (nhds (zak f p)) := by
 refine c1_v0 (fun n => zak (u n)) (zak f) (c1_J.mpr ?_)
 simpa only [← zak_sub, zak_norm] using c1_J.mp ht
private lemma c1_F {A : Set ℝ} (Am : MeasurableSet A) (Au : A ⊆ unitIco) {g : ℝ → ℝ}
 (hg : IntegrableOn g A) :
 Integrable (fun p : ℝ × ℝ => A.indicator g p.2) boxMeas ∧
  (∫ p, A.indicator g p.2 ∂boxMeas) = ∫ t in A, g t := by
 have hi : Integrable (A.indicator g) unitMeas := (integrable_indicator_iff Am).mpr
  (by simpa [IntegrableOn, restrict_restrict_of_subset Au] using hg)
 have h1 : (fun p : ℝ × ℝ => A.indicator g p.2) = fun p => (1 : ℝ) * A.indicator g p.2 := by
  ext p; simp
 rw [c1_0, h1]; refine ⟨(integrable_const 1).mul_prod hi, ?_⟩
 rw [integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (A.indicator g)]
 simp [measureReal_def, integral_indicator Am, restrict_restrict_of_subset Au]
private lemma c1_G {Φ w : ℝ → ℂ} (F1 : Continuous Φ) (hw : Measurable w) {A : Set ℝ}
 (Am : MeasurableSet A) (Au : A ⊆ unitIco) {K : ℝ} (hK : ∀ t ∈ A, ‖w t‖ ≤ K) :
 IntegrableOn (fun t => ‖Φ t - w t‖ ^ 2) A := by
 rcases isCompact_Icc.exists_bound_of_continuousOn F1.continuousOn with ⟨B, hB⟩
 refine (bdd_integrableOn (c1_b Au) ((max B 0 + max K 0) ^ 2)).mono'
  ((F1.measurable.sub hw).norm.pow_const 2).aestronglyMeasurable
  ((ae_restrict_mem Am).mono fun t h => ?_)
 rw [norm_of_nonneg (c1_av _)]
 exact pow_le_pow_left₀ (c1_aw _) ((norm_sub_le _ _).trans (add_le_add
  ((hB t (Ico_subset_Icc_self (Au h))).trans (le_max_left _ _))
  ((hK t h).trans (le_max_left _ _)))) 2
private lemma zakMulSet_of_seq (Ω : Set ℝ) (_ : MeasurableSet Ω) (w : ℝ → ℂ) (_ : Measurable w)
 (q : RealL2 × RealL2) (u : ℕ → RealL2 × RealL2)
 (hu : ∀ n, (∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak (u n).1 p = 0) ∧
  (∀ᵐ p ∂boxMeas, zak (u n).2 p = w p.2 * zak (u n).1 p))
 (hut : Tendsto u atTop (nhds q)) :
 (∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak q.1 p = 0) ∧ (∀ᵐ p ∂boxMeas, zak q.2 p = w p.2 * zak q.1 p) := by
 rcases c1_v ((continuous_fst.tendsto q).comp hut) with ⟨φ, f1, h1⟩
 rcases c1_v (((continuous_snd.tendsto q).comp hut).comp f1.tendsto_atTop) with ⟨ψ, p1, h2⟩
 refine ⟨?_, ?_⟩
 · filter_upwards [h1, ae_all_iff.mpr fun k => (hu (φ k)).1] with p hp h0 n
   exact c1_aa hp (tendsto_const_nhds.congr fun k => (h0 k n).symm)
 · filter_upwards [h1, h2, ae_all_iff.mpr fun k => (hu (φ (ψ k))).2] with p a b m
   exact c1_aa b
    (((a.comp p1.tendsto_atTop).const_mul (w p.2)).congr fun k => (m k).symm)
private lemma genL2_sym_exhaustion {Φ : ℕ → ℝ → ℂ} (Fc : ∀ N, Continuous (Φ N))
 (sy : ∀ N θ, Φ N (1 - θ) = star (Φ N θ)) {Ω : Set ℝ} {w : ℝ → ℂ} (hO : HasMaxGenL2 Φ Ω w) :
 ∃ A : ℕ → Set ℝ, (∀ k, MeasurableSet (A k) ∧ A k ⊆ Ω ∩ Set.Ioo (0 : ℝ) 1 ∧
   (∀ θ, θ ∈ A k → 1 - θ ∈ A k) ∧ (∀ θ ∈ A k, w (1 - θ) = star (w θ)) ∧ (∀ θ ∈ A k, ‖w θ‖ ≤ k) ∧
   Tendsto (fun N => ∫ θ in A k, ‖Φ N θ - w θ‖ ^ 2) atTop (nhds 0)) ∧
  Monotone A ∧ volume (Ω \ ⋃ k, A k) = 0 := by
 rcases hasMaxGenL2_conjSym (fun N => (Fc N).measurable) sy hO with ⟨Q, qm, qs, qn, qf, qw⟩
 rcases hO with ⟨_, _, hw, ⟨E, hE, Oe⟩, _⟩
 set U : ℕ → Set ℝ := fun k => ⋃ j ∈ Finset.range (k + 1), E j ∩ Q
 set A : ℕ → Set ℝ := fun k => {t ∈ U k ∩ (1 - ·) ⁻¹' U k | ‖w t‖ ≤ k}
 have hUm : ∀ k, MeasurableSet (U k) := fun k =>
  .biUnion (countable_toSet _) fun j _ => (hE j).1.inter qm
 have hUs : ∀ k, U k ⊆ Q := fun _ => iUnion₂_subset fun _ _ => Set.inter_subset_right
 refine ⟨A, fun k => ⟨((hUm k).inter ((hUm k).preimage (measurable_const.sub measurable_id))).inter
   (measurableSet_le hw.norm measurable_const), fun _ h => qs (hUs k h.1.1),
  fun t ⟨⟨a, b⟩, c⟩ => ⟨⟨b, by simpa using a⟩, by rwa [qw t (hUs k a), norm_star]⟩,
  fun t h => qw t (hUs k h.1.1), fun _ h => h.2, genL2_integral_tendsto Fc hw
   (c1_ad (fun _ => (c1_ab fun _ h => h.1.1).trans
    (lintegral_biUnion_range_le (fun j => E j ∩ Q) _ _))
    (by simpa using tendsto_finsetSum (Finset.range (k + 1)) fun j _ =>
     c1_ad (fun _ => c1_ab c1_W) (hE j).2.2))⟩,
  fun i j hij _ ⟨⟨a, b⟩, c⟩ => by
   have hm : U i ⊆ U j :=
    biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hij 1))
   exact ⟨⟨hm a, hm b⟩, c.trans (by exact_mod_cast hij)⟩,
  measure_mono_null (show Ω \ ⋃ k, A k ⊆ Ω \ Q from fun t ⟨m, n⟩ => ⟨m, fun ms => n (by
   rcases mem_iUnion.mp (Oe ▸ m) with ⟨i, hi⟩
   rcases mem_iUnion.mp (Oe ▸ (qs (qf t ms)).1) with ⟨j, hj⟩
   rcases exists_nat_ge ‖w t‖ with ⟨B, hB⟩
   exact mem_iUnion.mpr ⟨max (max i j) B, ⟨mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hi, ms⟩,
     mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hj, qf t ms⟩⟩,
    hB.trans (by exact_mod_cast le_max_right _ _)⟩)⟩) qn⟩
private lemma genL2_cut_approx {Φ : ℕ → ℝ → ℂ} (Fc : ∀ N, Continuous (Φ N))
 {Ω : Set ℝ} {w : ℝ → ℂ} (hO : HasMaxGenL2 Φ Ω w) {T : ℕ → RealL2 → RealL2}
 (hT : ∀ N f, (zak (T N f) : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => Φ N p.2 * zak f p) (A : ℕ → Set ℝ)
 (hA : ∀ k, MeasurableSet (A k) ∧ A k ⊆ Ω ∩ Set.Ioo (0 : ℝ) 1 ∧ (∀ θ, θ ∈ A k → 1 - θ ∈ A k) ∧
  (∀ θ ∈ A k, w (1 - θ) = star (w θ)) ∧ (∀ θ ∈ A k, ‖w θ‖ ≤ k) ∧
  Tendsto (fun N => ∫ θ in A k, ‖Φ N θ - w θ‖ ^ 2) atTop (nhds 0)) (f : RealL2) (k : ℕ) :
 ∃ fk gk : RealL2,
  ((zak fk : ℝ × ℝ → ℂ) =ᵐ[boxMeas] {p : ℝ × ℝ | p.2 ∈ A k ∧ ‖zak f p‖ ≤ k}.indicator (zak f)) ∧
  ((zak gk : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => w p.2 * zak fk p) ∧
  Tendsto (fun N => T N fk) atTop (nhds gk) := by
 rcases hA k with ⟨Am, As, Af, Aw, hAb, At⟩
 set S : Set (ℝ × ℝ) := {p | p.2 ∈ A k ∧ ‖zak f p‖ ≤ k}
 set Fk := S.indicator (zak f : ℝ × ℝ → ℂ)
 have Fm : MemLp Fk 2 boxMeas := lt_of_le_of_lt (eLpNorm_mono ((c1_ac (zak f)).indicator₀
  ((Am.preimage measurable_snd).nullMeasurableSet.inter
   (nullMeasurableSet_le (c1_ac (zak f)).aemeasurable.norm aemeasurable_const)))
  fun p => by by_cases h : p ∈ S <;> simp [Fk, h]) (Lp.memLp (zak f)).eLpNorm_lt_top
 have Fs : ∀ᵐ p ∂boxMeas, Fk (p.1, 1 - p.2) = star (Fk p) := (zak_conjSym f).mono fun p hp => by
  have hi : (p.1, 1 - p.2) ∈ S ↔ p ∈ S := by
   change 1 - p.2 ∈ A k ∧ ‖zak f (p.1, 1 - p.2)‖ ≤ k ↔ p.2 ∈ A k ∧ ‖zak f p‖ ≤ k
   rw [hp, norm_star]
   exact ⟨fun ⟨a, b⟩ => ⟨by simpa using Af _ a, b⟩, fun ⟨a, b⟩ => ⟨Af _ a, b⟩⟩
  by_cases h : p ∈ S <;> simp [Fk, h, hi, hp]
 rcases exists_zak_of_memLp Fk Fm Fs with ⟨fk, fK⟩
 set Gk : ℝ × ℝ → ℂ := fun p => (A k).indicator w p.2 * Fk p
 rcases exists_zak_of_memLp Gk (memLp_bdd_mul_box
  ((hO.2.2.1.indicator Am).comp measurable_snd).aestronglyMeasurable Fm k k.cast_nonneg
  (c1_A fun p => by by_cases h : p.2 ∈ A k <;> simp [h, hAb p.2]))
  (Fs.mono fun p hp => by
   have hn : 1 - p.2 ∈ A k ↔ p.2 ∈ A k := ⟨fun h => by simpa using Af _ h, Af _⟩
   by_cases h : p.2 ∈ A k <;> simp [Gk, hp, star_mul', h, hn, Aw]) with ⟨gk, gK⟩
 have gK' : (zak gk : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => w p.2 * zak fk p :=
  (gK.and fK).mono fun p ⟨a, b⟩ => by
   dsimp only; rw [a, b]; by_cases h : p ∈ S
   · simp [Gk, Fk, h, h.1]
   · simp [Gk, Fk, h]
 have tk : Tendsto (fun N => (k : ℝ) ^ 2 * ∫ t in A k, ‖Φ N t - w t‖ ^ 2) atTop (nhds 0) := by
  simpa using At.const_mul ((k : ℝ) ^ 2)
 refine ⟨fk, gk, fK, gK', (graph_tendsto_iff_zak Φ hT fk gk).mpr
  (squeeze_zero (fun _ => integral_nonneg fun _ => c1_av _) (fun N => ?_) tk)⟩
 have Au : A k ⊆ unitIco := As.trans (Set.inter_subset_right.trans Ioo_subset_Ico_self)
 rcases c1_F Am Au (c1_G (Fc N) hO.2.2.1 Am Au hAb) with ⟨pI, pV⟩
 have bD : ∀ᵐ p ∂boxMeas, ‖Φ N p.2 * zak fk p - zak gk p‖ ^ 2 ≤
   (k : ℝ) ^ 2 * (A k).indicator (fun t => ‖Φ N t - w t‖ ^ 2) p.2 :=
  (fK.and gK').mono fun p ⟨a, b⟩ => by
   rw [b, ← sub_mul, norm_mul, mul_pow, a]; by_cases h : p ∈ S
   · simp only [Fk, c1_R h, c1_R h.1]; rw [mul_comm]
     exact c1_L (sq_le_sq' (by linarith [c1_aw (zak f p)]) h.2)
      (c1_av _)
   · simp [Fk, h, mul_nonneg (c1_av (k : ℝ)) (indicator_nonneg (fun _ _ => c1_av _) _)]
 rw [← pV, ← c1_O]
 exact integral_mono_ae ((pI.const_mul _).mono'
  (((((Fc N).comp continuous_snd).aestronglyMeasurable.mul
   (c1_ac (zak fk))).sub (c1_ac (zak gk))).norm.pow 2)
  (bD.mono fun p h => by rwa [norm_of_nonneg (c1_av _)])) (pI.const_mul _) bD
private lemma cut_seq_tendsto_l2 {Ω : Set ℝ} {B : ℕ → Set ℝ} (hBm : ∀ k, MeasurableSet (B k))
 (hBo : Monotone B) (hBn : volume (Ω \ ⋃ k, B k) = 0) (f : RealL2)
 (_ : ∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak f p = 0) (h : RealL2)
 (hh : ∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak h p = 0) (u : ℕ → RealL2)
 (hu : ∀ k, (zak (u k) : ℝ × ℝ → ℂ) =ᵐ[boxMeas]
  {p : ℝ × ℝ | p.2 ∈ B k ∧ ‖zak f p‖ ≤ k}.indicator (zak h)) :
 Tendsto u atTop (nhds h) := by
 rw [c1_J]; refine c1_h (fun _ => c1_aw _) ?_
 let S : ℕ → Set (ℝ × ℝ) := fun k => {p | p.2 ∈ B k ∧ ‖zak f p‖ ≤ k}
 have Tm : ∀ k, NullMeasurableSet (S k) boxMeas := fun k =>
  ((hBm k).preimage measurable_snd).nullMeasurableSet.inter
   (nullMeasurableSet_le (c1_ac (zak f)).aemeasurable.norm aemeasurable_const)
 have he : ∀ k, ‖u k - h‖ ^ 2 = ∫ p, (S k)ᶜ.indicator (fun q => ‖zak h q‖ ^ 2) p ∂boxMeas :=
  fun k => by
   rw [← zak_norm, zak_sub, c1_5]
   exact c1_I (((Lp.coeFn_sub (zak (u k)) (zak h)).and (hu k)).mono fun p ⟨a, b⟩ => by
    dsimp only; rw [a, Pi.sub_apply, b]; by_cases c : p ∈ S k
    · simp [c, show p ∈ {q : ℝ × ℝ | q.2 ∈ B k ∧ ‖zak f q‖ ≤ k} from c]
    · simp [c, show p ∉ {q : ℝ × ℝ | q.2 ∈ B k ∧ ‖zak f q‖ ≤ k} from c])
 simp_rw [he]; simpa only [integral_zero] using
  tendsto_integral_of_dominated_convergence (F := fun k p => (S k)ᶜ.indicator
   (fun q => ‖zak h q‖ ^ 2) p) (f := fun _ => 0) (fun p => ‖zak h p‖ ^ 2)
  (fun k => (show AEStronglyMeasurable (fun q => ‖zak h q‖ ^ 2) boxMeas from
   (c1_ac (zak h)).norm.pow 2).indicator₀ (Tm k).compl)
  (c1_M (zak h))
  (fun k => c1_A fun p => by by_cases c : p ∈ S k <;> simp [c])
  ((hh.and (c1_g hBn)).mono fun p ⟨ho, hb⟩ => by
   by_cases m : p.2 ∈ Ω
   · rcases mem_iUnion.mp (by_contra fun n => hb ⟨m, n⟩) with ⟨i, hi⟩
     rcases exists_nat_ge ‖zak f p‖ with ⟨j, hj⟩
     exact tendsto_const_nhds.congr' ((eventually_ge_atTop (max i j)).mono fun k hk =>
      (c1_au (show p ∉ (S k)ᶜ from fun c => c ⟨hBo ((le_max_left _ _).trans hk) hi,
        hj.trans (by exact_mod_cast (le_max_right _ _).trans hk)⟩) _).symm)
   · exact tendsto_const_nhds.congr fun k => by by_cases c : p ∈ S k <;> simp [c, ho m])
private lemma isClosed_zakMulSet (Ω : Set ℝ) (hΩm : MeasurableSet Ω)
  (w : ℝ → ℂ) (hw : Measurable w) :
  IsClosed {q : RealL2 × RealL2 | (∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak q.1 p = 0) ∧
    (∀ᵐ p ∂boxMeas, zak q.2 p = w p.2 * zak q.1 p)} :=
 isClosed_of_seq (zakMulSet_of_seq Ω hΩm w hw)
private lemma genL2_closure_iff {Φ : ℕ → ℝ → ℂ} (Fc : ∀ N, Continuous (Φ N))
 (sy : ∀ N θ, Φ N (1 - θ) = star (Φ N θ)) {Ω : Set ℝ} {w : ℝ → ℂ} (hO : HasMaxGenL2 Φ Ω w)
 {T : ℕ → RealL2 → RealL2}
 (hT : ∀ N f, (zak (T N f) : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => Φ N p.2 * zak f p) (f g : RealL2) :
 (f, g) ∈ closure {q : RealL2 × RealL2 | Tendsto (fun N => T N q.1) atTop (nhds q.2)} ↔
  (∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak f p = 0) ∧ (∀ᵐ p ∂boxMeas, zak g p = w p.2 * zak f p) := by
 refine ⟨fun hc => ?_, fun ⟨ho, hm⟩ => ?_⟩
 · rcases mem_closure_iff_seq_limit.mp hc with ⟨u, hu, ht⟩
   exact zakMulSet_of_seq Ω hO.1 w hO.2.2.1 (f, g) u (fun n =>
    genL2_limit_mem Fc hO _ _ ((graph_tendsto_iff_zak Φ hT _ _).mp (hu n))) ht
 · rcases genL2_sym_exhaustion Fc sy hO with ⟨B, hB, hmo, hbn⟩
   choose u v hu hv huv using fun k => genL2_cut_approx Fc hO hT B hB f k
   exact mem_closure_of_tendsto ((cut_seq_tendsto_l2 (fun k => (hB k).1) hmo hbn f ho f ho u
    hu).prodMk_nhds (cut_seq_tendsto_l2 (fun k => (hB k).1) hmo hbn f ho g
    ((ho.and hm).mono fun p ⟨a, b⟩ n => by simp [b, a n]) v fun k =>
    ((hv k).and ((hu k).and hm)).mono fun p ⟨a, b, c⟩ => by
     rw [a]; dsimp only; rw [b]
     by_cases q : p ∈ {r : ℝ × ℝ | r.2 ∈ B k ∧ ‖zak f r‖ ≤ k} <;> simp [q, c]))
    (c1_A huv)
private lemma genL2_dense_iff {Φ : ℕ → ℝ → ℂ} (Fc : ∀ N, Continuous (Φ N))
 (sy : ∀ N θ, Φ N (1 - θ) = star (Φ N θ)) {Ω : Set ℝ} {w : ℝ → ℂ} (hO : HasMaxGenL2 Φ Ω w)
 {T : ℕ → RealL2 → RealL2}
 (hT : ∀ N f, (zak (T N f) : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => Φ N p.2 * zak f p) :
 Dense {f : RealL2 | ∃ g, Tendsto (fun N => T N f) atTop (nhds g)} ↔
  volume (Set.Ico (0 : ℝ) 1 \ Ω) = 0 := by
 refine ⟨fun hd => ?_, fun hn f => ?_⟩
 · set K := unitIco \ Ω; have Km : MeasurableSet K := c1_1.diff hO.1
   set h : ℝ → ℝ := fun t => K.indicator 1 t + K.indicator 1 (1 - t)
   rcases exists_zak_real_fiber h (((memLp_const (1 : ℝ)).indicator Km).add
    (((memLp_const (1 : ℝ)).indicator Km).comp_measurePreserving c1_al))
    (c1_A fun t => by simp [h, add_comm]) with ⟨f, hf, _⟩
   rcases mem_closure_iff_seq_limit.mp (hd f) with ⟨u, hu, hut⟩
   rcases c1_v hut with ⟨φ, _, f1⟩
   have h1 : ∀ k, ∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak (u (φ k)) p = 0 := fun k => by
    rcases hu (φ k) with ⟨g, hg⟩
    exact (genL2_limit_mem Fc hO _ _ ((graph_tendsto_iff_zak Φ hT _ g).mp hg)).1
   have h0 : ∀ᵐ p ∂boxMeas, p.2 ∉ K := by
    filter_upwards [hf, f1, ae_all_iff.mpr h1] with p e1 e2 e3 hk
    have hz : (h p.2 : ℂ) = 0 := e1 ▸ c1_aa e2
     (tendsto_const_nhds.congr fun k => (e3 k hk.2).symm)
    have hr := congrArg Complex.re hz
    simp only [h, c1_R hk, Pi.one_apply, Complex.ofReal_re, Complex.zero_re] at hr
    have : 0 ≤ K.indicator (1 : ℝ → ℝ) (1 - p.2) := indicator_nonneg (fun _ _ => zero_le_one) _
    linarith
   have hk : boxMeas (Set.univ ×ˢ K) = 0 :=
    measure_mono_null (show Set.univ ×ˢ K ⊆ {p | ¬p.2 ∉ K} from fun _ m h => h m.2) (ae_iff.mp h0)
   rwa [c1_0, prod_prod, unitMeas_univ, one_mul, Measure.restrict_apply Km,
    Set.inter_eq_self_of_subset_left Set.sdiff_subset] at hk
 · rcases genL2_sym_exhaustion Fc sy hO with ⟨B, hB, hmo, hbn⟩
   choose u v hu _ huv using fun k => genL2_cut_approx Fc hO hT B hB f k
   have ho : ∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak f p = 0 :=
    ((c1_g hn).and (ae_restrict_mem c1_9)).mono fun p ⟨a, b⟩ c => (a ⟨b.2, c⟩).elim
   exact mem_closure_of_tendsto (cut_seq_tendsto_l2 (fun k => (hB k).1) hmo hbn f ho f ho u hu)
    (c1_A fun k => ⟨v k, huv k⟩)
private lemma genL2_tendsto_of_dom {Φ : ℕ → ℝ → ℂ} (Fc : ∀ N, Continuous (Φ N))
 (sy : ∀ N θ, Φ N (1 - θ) = star (Φ N θ)) {Ω : Set ℝ} {w : ℝ → ℂ} (hO : HasMaxGenL2 Φ Ω w)
 {Ω₁ : Set ℝ} (O1 : MeasurableSet Ω₁) (hΩs : Ω₁ ⊆ Ω) {C : ℝ} {d : ℝ → ℝ} (hd : Measurable d)
 (mx : ∀ᵐ θ ∂volume.restrict Ω₁, ∀ N, ‖Φ N θ‖ ≤ C * (1 + d θ)) (f : RealL2)
 (of : ∀ᵐ p ∂boxMeas, p.2 ∉ Ω₁ → zak f p = 0)
 (hdI : Integrable (fun p : ℝ × ℝ => d p.2 ^ 2 * ‖zak f p‖ ^ 2) boxMeas) :
 ∃ g : RealL2, ((zak g : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => w p.2 * zak f p) ∧
  Tendsto (fun N => ∫ p, ‖Φ N p.2 * zak f p - zak g p‖ ^ 2 ∂boxMeas) atTop (nhds 0) := by
 have hw := hO.2.2.1; rcases hO.2.2.2.1 with ⟨E, hE, Oe⟩
 have wB : ∀ᵐ t ∂volume, t ∈ Ω₁ → ‖w t‖ ≤ C * (1 + d t) := by
  have hk : ∀ k, ∀ᵐ t ∂volume, t ∈ E k → t ∈ Ω₁ → ‖w t‖ ≤ C * (1 + d t) := fun k => by
   rcases c1_c (fun N => (Fc N).measurable.aemeasurable) hw.aemeasurable (hE k).2.2 with ⟨φ, _, f1⟩
   filter_upwards [(ae_restrict_iff' (hE k).1).mp f1, (ae_restrict_iff' O1).mp mx]
    with t a b m1 m2 using le_of_tendsto (a m1).norm (c1_A fun j => b m2 (φ j))
  filter_upwards [ae_all_iff.mpr hk] with t h m
  rcases mem_iUnion.mp (Oe ▸ hΩs m) with ⟨k, mk⟩; exact h k mk m
 have Di : Integrable (fun p : ℝ × ℝ => (1 + d p.2) ^ 2 * ‖zak f p‖ ^ 2) boxMeas :=
  (((c1_M (zak f)).const_mul 2).add (hdI.const_mul 2)).mono'
   (((measurable_const.add (hd.comp measurable_snd)).pow_const 2).aestronglyMeasurable.mul
    ((c1_ac (zak f)).norm.pow 2)) (c1_A fun p => by
    rw [norm_of_nonneg (by positivity)]
    have : (1 + d p.2) ^ 2 ≤ 2 + 2 * d p.2 ^ 2 := by linarith only [c1_av (1 - d p.2)]
    exact (c1_L this (c1_av _)).trans_eq (by rw [Pi.add_apply]; ring))
 have wD : ∀ᵐ p ∂boxMeas, p.2 ∈ Ω₁ → ‖w p.2‖ ≤ C * (1 + d p.2) :=
  c1_ak.ae (ae_restrict_of_ae wB)
 have hmb : ∀ᵐ p ∂boxMeas, p.2 ∈ Ω₁ → ∀ N, ‖Φ N p.2‖ ≤ C * (1 + d p.2) :=
  c1_ak.ae (ae_restrict_of_ae ((ae_restrict_iff' O1).mp mx))
 rcases hasMaxGenL2_conjSym (fun N => (Fc N).measurable) sy hO with ⟨Q, qm, _, qn, qf, qw⟩
 have oO : ∀ᵐ p ∂boxMeas, p.2 ∉ Ω → zak f p = 0 := of.mono fun p h n => h fun m => n (hΩs m)
 set G : ℝ × ℝ → ℂ := fun p => Q.indicator w p.2 * zak f p
 have Ga : AEStronglyMeasurable G boxMeas :=
  ((hw.indicator qm).comp measurable_snd).aestronglyMeasurable.mul (c1_ac (zak f))
 rcases exists_zak_of_memLp G ((memLp_two_iff_integrable_sq_norm Ga).mpr
  ((Di.const_mul (C ^ 2)).mono' (Ga.norm.pow 2) ((wD.and of).mono fun p ⟨hb, ho⟩ => by
   rw [norm_of_nonneg (c1_av _)]; dsimp only [G]
   by_cases h1 : p.2 ∈ Ω₁
   · by_cases h2 : p.2 ∈ Q
     · rw [c1_R h2, norm_mul, mul_pow, ← mul_assoc]
       refine c1_L ?_ (c1_av _)
       rw [← mul_pow]; exact pow_le_pow_left₀ (c1_aw _) (hb h1) 2
     · rw [c1_au h2, zero_mul, norm_zero, zero_pow two_ne_zero]; positivity
   · simp [ho h1])))
  ((zak_conjSym f).mono fun p hp => by
   have hi : 1 - p.2 ∈ Q ↔ p.2 ∈ Q := ⟨fun h => by simpa using qf _ h, qf _⟩
   by_cases h : p.2 ∈ Q <;> simp [G, hp, star_mul', h, hi, qw]) with ⟨g, hg⟩
 have hg' : (zak g : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => w p.2 * zak f p := by
  filter_upwards [hg, oO, c1_g qn] with p e ho n
  rw [e]; by_cases h : p.2 ∈ Q
  · simp [G, h]
  · simp [G, h, ho fun m => n ⟨m, h⟩]
 refine ⟨g, hg', ?_⟩
 set M : ℝ × ℝ → ℝ := fun p => (2 * C) ^ 2 * ((1 + d p.2) ^ 2 * ‖zak f p‖ ^ 2)
 have Mi : Integrable M boxMeas := Di.const_mul _
 have Mn : ∀ p, 0 ≤ M p := fun _ => by positivity
 have pT : ∀ N, ∀ᵐ p ∂boxMeas, ‖Φ N p.2 * zak f p - zak g p‖ ^ 2 ≤ M p := fun N => by
  filter_upwards [hg', of, wD, hmb] with p e ho hb hm
  rw [e, ← sub_mul, norm_mul, mul_pow]; by_cases h : p.2 ∈ Ω₁
  · dsimp only [M]; rw [← mul_assoc]; refine c1_L ?_ (c1_av _)
    rw [← mul_pow]; exact pow_le_pow_left₀ (c1_aw _)
     (by linarith [norm_sub_le (Φ N p.2) (w p.2), hm h N, hb h]) 2
  · simp [ho h, Mn p]
 rcases genL2_sym_exhaustion Fc sy hO with ⟨B, hB, hBm, hBn⟩
 let S : ℕ → Set (ℝ × ℝ) := fun k => {p | p.2 ∈ B k ∧ ‖zak f p‖ ≤ k}
 have Tm : ∀ k, NullMeasurableSet (S k) boxMeas := fun k =>
  ((hB k).1.preimage measurable_snd).nullMeasurableSet.inter
   (nullMeasurableSet_le (c1_ac (zak f)).aemeasurable.norm aemeasurable_const)
 have tl : Tendsto (fun k => ∫ p, (S k)ᶜ.indicator M p ∂boxMeas) atTop (nhds 0) := by
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (f := fun _ => 0) M
   (fun k => Mi.aestronglyMeasurable.indicator₀ (Tm k).compl) Mi
   (fun k => c1_A fun p => by by_cases c : p ∈ S k <;> simp [c, norm_of_nonneg (Mn p), Mn p])
   ((oO.and (c1_g hBn)).mono fun p ⟨ho, hb⟩ => by
    by_cases m : p.2 ∈ Ω
    · rcases mem_iUnion.mp (by_contra fun n => hb ⟨m, n⟩) with ⟨i, hi⟩
      rcases exists_nat_ge ‖zak f p‖ with ⟨j, hj⟩
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop (max i j)).mono fun k hk =>
       (c1_au (show p ∉ (S k)ᶜ from fun c => c ⟨hBm ((le_max_left _ _).trans hk) hi,
         hj.trans (by exact_mod_cast (le_max_right _ _).trans hk)⟩) _).symm)
    · exact tendsto_const_nhds.congr fun k => by by_cases c : p ∈ S k <;> simp [c, M, ho m])
 refine Metric.tendsto_atTop.mpr fun e he => ?_
 rcases Metric.tendsto_atTop.mp tl (e / 2) (half_pos he) with ⟨k, hk⟩
 have tk := hk k le_rfl
 rw [dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
  indicator_nonneg (fun p _ => Mn p) _)] at tk
 have hbt : Tendsto (fun N => (k : ℝ) ^ 2 * ∫ t in B k, ‖Φ N t - w t‖ ^ 2) atTop (nhds 0) := by
  simpa using ((hB k).2.2.2.2.2).const_mul ((k : ℝ) ^ 2)
 rcases Metric.tendsto_atTop.mp hbt (e / 2) (half_pos he) with ⟨N₀, hN₀⟩
 refine ⟨N₀, fun N hN => ?_⟩
 have hnb := hN₀ N hN
 rw [dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (c1_av _)
  (integral_nonneg fun _ => c1_av _))] at hnb
 rw [dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => c1_av _)]
 have sU : B k ⊆ unitIco := (hB k).2.1.trans (Set.inter_subset_right.trans Ioo_subset_Ico_self)
 rcases c1_F (hB k).1 sU (c1_G (Fc N) hw (hB k).1 sU (hB k).2.2.2.2.1) with ⟨pI, pV⟩
 have ti := Mi.indicator₀ (Tm k).compl
 have li : Integrable (fun p => ‖Φ N p.2 * zak f p - zak g p‖ ^ 2) boxMeas :=
  Mi.mono' (((((Fc N).comp continuous_snd).aestronglyMeasurable.mul
   (c1_ac (zak f))).sub (c1_ac (zak g))).norm.pow 2)
   ((pT N).mono fun p h => by rwa [norm_of_nonneg (c1_av _)])
 have hle : (∫ p, ‖Φ N p.2 * zak f p - zak g p‖ ^ 2 ∂boxMeas) ≤
   ∫ p, (k : ℝ) ^ 2 * (B k).indicator (fun t => ‖Φ N t - w t‖ ^ 2) p.2 +
    (S k)ᶜ.indicator M p ∂boxMeas :=
  integral_mono_ae li ((pI.const_mul ((k : ℝ) ^ 2)).add ti)
   (((pT N).and hg').mono fun p ⟨a, b⟩ => by
   dsimp only; by_cases c : p ∈ S k
   · rw [c1_au (show p ∉ (S k)ᶜ from fun q => q c), add_zero,
      c1_R c.1, b, ← sub_mul, norm_mul, mul_pow, mul_comm]
     exact c1_L (pow_le_pow_left₀ (c1_aw _) c.2 2)
      (c1_av _)
   · rw [c1_R (show p ∈ (S k)ᶜ from c)]
     exact a.trans (le_add_of_nonneg_left
      (mul_nonneg (c1_av _) (indicator_nonneg (fun _ _ => c1_av _) _))))
 rw [integral_add (pI.const_mul _) ti, c1_O, pV] at hle; linarith
private lemma uniform_multiplier_bound {E : Set ℝ} (Em : MeasurableSet E)
 (Eu : E ⊆ Set.Ioo (0 : ℝ) 1) (Es : ∀ θ, θ ∈ E → 1 - θ ∈ E) (ψ : ℕ → ℝ → ℂ)
 (pm : ∀ N, Measurable (ψ N)) (ps : ∀ N, ∀ θ ∈ E, ‖ψ N (1 - θ)‖ = ‖ψ N θ‖)
 (pb : ∀ N, ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ E, ‖ψ N θ‖ ≤ B)
 (pT : ∀ h : ℝ → ℝ, MemLp h 2 unitMeas → (∀ θ, θ ∉ E → h θ = 0) → (∀ θ, h (1 - θ) = h θ) →
  ∃ M : ℝ, ∀ N, ∫ θ, ‖ψ N θ‖ ^ 2 * h θ ^ 2 ∂unitMeas ≤ M) :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂volume.restrict E, ∀ N, ‖ψ N θ‖ ≤ C := by
 let UR := Lp ℝ 2 unitMeas; let UC := Lp ℂ 2 unitMeas
 have us : ∀ v : UR, ‖v‖ ^ 2 = ∫ t, v t ^ 2 ∂unitMeas := fun v => by
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def]; simp [sq]
 let sf : UR → ℝ → ℝ := fun v => E.indicator fun t => (v t + v (1 - t)) / 2
 have fm : ∀ v, MemLp (sf v) 2 unitMeas := fun v =>
  ((((Lp.memLp v).add ((Lp.memLp v).comp_measurePreserving c1_al)).const_mul
   (1 / 2 : ℝ)).indicator Em).ae_eq (c1_A fun t => by
   by_cases h : t ∈ E <;> simp [sf, h, div_eq_inv_mul])
 have iq : ∀ {S : Set ℝ}, (∀ t, t ∈ S → 1 - t ∈ S) → ∀ t, 1 - t ∈ S ↔ t ∈ S :=
  fun hs t => ⟨fun h => by simpa using hs _ h, hs t⟩
 have mm : ∀ N v, MemLp (fun t => E.indicator (ψ N) t * (sf v t : ℂ)) 2 unitMeas := fun N v => by
  rcases pb N with ⟨B, B0, hB⟩
  refine lt_of_le_of_lt (eLpNorm_mono (((pm N).indicator Em).aestronglyMeasurable.mul
   (c1_Z.comp_memLp' (fm v)).aestronglyMeasurable) fun t => ?_)
   ((fm v).norm.const_mul B).eLpNorm_lt_top
  rw [norm_mul, c1_3, norm_mul, norm_of_nonneg B0, norm_norm]
  refine c1_L ?_ (c1_aw _)
  by_cases h : t ∈ E
  · simpa [h] using hB t h
  · simp [h, B0]
 have mo : ∀ N, ∃ L : UR →L[ℝ] UC, ∀ v, L v = (mm N v).toLp _ := fun N => by
  rcases pb N with ⟨B, B0, hB⟩
  refine ⟨LinearMap.mkContinuous
   { toFun := fun v => (mm N v).toLp _
     map_add' := fun u v => Lp.ext_iff.mpr (by
      filter_upwards [(mm N (u + v)).coeFn_toLp, Lp.coeFn_add ((mm N u).toLp _) ((mm N v).toLp _),
       (mm N u).coeFn_toLp, (mm N v).coeFn_toLp, Lp.coeFn_add u v,
       c1_aj c1_al (Lp.coeFn_add u v)] with t h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, h3, h4]; by_cases h : t ∈ E
      · simp only [sf, c1_R h, h5, h6, Pi.add_apply]; push_cast; ring
      · simp [sf, h])
     map_smul' := fun c v => Lp.ext_iff.mpr (by
      filter_upwards [(mm N (c • v)).coeFn_toLp, Lp.coeFn_smul c ((mm N v).toLp _),
       (mm N v).coeFn_toLp, Lp.coeFn_smul c v,
       c1_aj c1_al (Lp.coeFn_smul c v)] with t h1 h2 h3 h4 h5
      change _ = (c • (mm N v).toLp _ : UC) t
      rw [h1, h2, Pi.smul_apply, h3, Complex.real_smul]; by_cases h : t ∈ E
      · simp only [sf, c1_R h, h4, h5, Pi.smul_apply, smul_eq_mul]; push_cast; ring
      · simp [sf, h]) } B fun v => ?_, fun _ => rfl⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg B0 (c1_aw v))
  have hl : ∀ t, ‖E.indicator (ψ N) t‖ ^ 2 ≤ B ^ 2 := fun t =>
   pow_le_pow_left₀ (c1_aw _) (by
    by_cases h : t ∈ E
    · simpa [h] using hB t h
    · simp [h, B0]) 2
  have v1 := (Lp.memLp v).integrable_sq
  have hv2 : Integrable (fun t => v (1 - t) ^ 2) unitMeas :=
   ((Lp.memLp v).comp_measurePreserving c1_al).integrable_sq
  have s2 : (∫ t, sf v t ^ 2 ∂unitMeas) ≤ ∫ t, v t ^ 2 ∂unitMeas :=
   (integral_mono_ae (fm v).integrable_sq ((v1.add hv2).div_const 2) (c1_A fun t => by
    dsimp only [sf, Pi.add_apply]; by_cases h : t ∈ E
    · rw [c1_R h]; linarith only [c1_av (v t - v (1 - t))]
    · rw [c1_au h, zero_pow two_ne_zero]; positivity)).trans_eq (by
    rw [integral_div]; dsimp only [Pi.add_apply]
    rw [integral_add v1 hv2, c1_al.integral_comp c1_q fun t => v t ^ 2]; ring)
  change ‖(mm N v).toLp _‖ ^ 2 ≤ _
  rw [c1_e, mul_pow, us, c1_I ((mm N v).coeFn_toLp.mono fun t h =>
   show ‖(mm N v).toLp _ t‖ ^ 2 = ‖E.indicator (ψ N) t‖ ^ 2 * sf v t ^ 2 by
    rw [h, norm_mul, mul_pow, c1_3, norm_eq_abs, sq_abs])]
  refine (integral_mono_ae (((fm v).integrable_sq.const_mul (B ^ 2)).mono'
   ((((pm N).indicator Em).norm.pow_const 2).aestronglyMeasurable.mul
    ((fm v).aestronglyMeasurable.pow 2)) (c1_A fun t => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_of_nonneg (by positivity)]
    exact c1_L (hl t) (c1_av _)))
   ((fm v).integrable_sq.const_mul (B ^ 2))
   (c1_A fun t => c1_L (hl t) (c1_av _))).trans ?_
  rw [c1_O]; exact c1_K s2 (c1_av B)
 choose L hL using mo
 have sQ : ∀ N v, ‖L N v‖ ^ 2 = ∫ t, ‖ψ N t‖ ^ 2 * sf v t ^ 2 ∂unitMeas := fun N v => by
  rw [hL, c1_e]; exact c1_I ((mm N v).coeFn_toLp.mono fun t h => by
   dsimp only; rw [h, norm_mul, mul_pow, c1_3, norm_eq_abs, sq_abs]
   by_cases m : t ∈ E <;> simp [sf, m])
 have ub : ∀ v, ∃ K, ∀ N, ‖L N v‖ ≤ K := fun v => by
  rcases pT (sf v) (fm v) (fun _ h => c1_au h _) (fun t => by
   by_cases h : t ∈ E <;> simp [sf, h, iq Es, add_comm]) with ⟨M, hM⟩
  exact ⟨sqrt (max M 0), fun N => sqrt_sq (c1_aw (L N v)) ▸
   sqrt_le_sqrt (sQ N v ▸ (hM N).trans (le_max_left _ _))⟩
 rcases banach_steinhaus ub with ⟨c1, c0⟩
 set C := max c1 0; have hC0 : 0 ≤ C := le_max_right _ _
 refine ⟨C, hC0, ae_all_iff.mpr fun N => (ae_restrict_iff' Em).mpr ?_⟩
 have fM : ∀ m : ℕ, volume {t ∈ E | C + 1 / ((m : ℝ) + 1) ≤ ‖ψ N t‖} = 0 := fun m => by
  set d : ℝ := 1 / ((m : ℝ) + 1); have hd : 0 < d := by positivity
  set F := {t ∈ E | C + d ≤ ‖ψ N t‖}
  have Fm : MeasurableSet F := Em.inter (measurableSet_le measurable_const (pm N).norm)
  have Fs : ∀ t, t ∈ F → 1 - t ∈ F := fun t ⟨a, b⟩ => ⟨Es t a, by rwa [ps N t a]⟩
  have Fu : F ⊆ unitIco := c1_W.trans (Eu.trans Ioo_subset_Ico_self)
  have vm : MemLp (F.indicator fun _ => (1 : ℝ)) 2 unitMeas := (memLp_const 1).indicator Fm
  set v : UR := vm.toLp _
  have h1 : ‖L N v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := pow_le_pow_left₀ (c1_aw _)
   (((L N).le_opNorm v).trans (c1_L ((c0 N).trans (le_max_left _ _)) (c1_aw v))) 2
  rw [mul_pow, us, c1_I (vm.coeFn_toLp.mono fun t h =>
    show v t ^ 2 = F.indicator (fun _ => (1 : ℝ)) t by rw [h]; by_cases c : t ∈ F <;> simp [c]),
   sQ, c1_I ((vm.coeFn_toLp.and (c1_aj c1_al vm.coeFn_toLp)).mono fun t ⟨a, b⟩ =>
    show ‖ψ N t‖ ^ 2 * sf v t ^ 2 = F.indicator (fun x => ‖ψ N x‖ ^ 2) t by
     change v t = _ at a; change v (1 - t) = _ at b; dsimp only [sf]; by_cases c : t ∈ F
     · rw [c1_R c, c1_R c.1, a, b, c1_R c,
        c1_R (Fs t c)]; norm_num
     · rw [c1_au c]; by_cases e : t ∈ E
       · rw [c1_R e, a, b, c1_au c,
          c1_au ((iq Fs t).not.mpr c)]; norm_num
       · rw [c1_au e, zero_pow two_ne_zero, mul_zero]),
   integral_indicator Fm, integral_indicator Fm, restrict_restrict_of_subset Fu,
   setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h1
  rcases pb N with ⟨B, _, hB⟩
  have h2 : (C + d) ^ 2 * (volume F).toReal ≤ ∫ t in F, ‖ψ N t‖ ^ 2 := by
   rw [← measureReal_def, mul_comm, ← smul_eq_mul, ← setIntegral_const]
   exact integral_mono_ae (bdd_integrableOn (c1_b Fu) ((C + d) ^ 2))
     ((bdd_integrableOn (c1_b Fu) (B ^ 2)).mono' ((pm N).norm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem Fm).mono fun t c => by
       rw [norm_of_nonneg (c1_av _)]; exact pow_le_pow_left₀ (c1_aw _) (hB t c.1) 2))
     ((ae_restrict_mem Fm).mono fun t c => pow_le_pow_left₀ (add_nonneg hC0 hd.le) c.2 2)
  by_contra hn
  nlinarith only [hd, mul_nonneg hC0 hd.le,
   le_of_mul_le_mul_right (h2.trans h1) (toReal_pos hn (c1_b Fu))]
 filter_upwards [ae_all_iff.mpr fun m => compl_mem_ae_iff.mpr (fM m)] with t h m
 refine not_lt.mp fun l => ?_
 rcases exists_nat_one_div_lt (sub_pos.mpr l) with ⟨k, hk⟩; exact h k ⟨m, by linarith⟩
private lemma c1_ar {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) :
 (∑ k ∈ Finset.Icc 1 N, g k) = ∑ i ∈ Finset.range N, g (i + 1) := by
 induction N with
 | zero => simp
 | succ r ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
private lemma c1_ap (a : ℕ → ℝ) (N : ℕ) : MemLp (expPartialSum a N) 2 unitMeas :=
 (memLp_two_iff_integrable_sq_norm (continuous_expPartialSum a N).aestronglyMeasurable).mpr
  (c1_d ((continuous_expPartialSum a N).norm.pow 2))
private lemma c1_as (a : ℕ → ℝ) {M N : ℕ} (MN : M ≤ N) :
 ‖(c1_ap a N).toLp (expPartialSum a N) - (c1_ap a M).toLp (expPartialSum a M)‖ ^ 2 =
  (∑ i ∈ Finset.range N, a (i + 1) ^ 2) - ∑ i ∈ Finset.range M, a (i + 1) ^ 2 := by
 set u : ℕ → Lp ℂ 2 unitMeas := fun K => (c1_ap a K).toLp (expPartialSum a K)
 have hd : ∀ t, expPartialSum a N t - expPartialSum a M t =
   ∑ i ∈ Finset.Ico M N, (a (i + 1) : ℂ) * eChar ((i + 1 : ℕ) : ℤ) t := fun t => by
  rw [c1_2, c1_2, c1_ar (fun n => (a n : ℂ) * eChar (n : ℤ) t),
   c1_ar (fun n => (a n : ℂ) * eChar (n : ℤ) t),
   ← sum_range_add_sum_Ico (fun i => (a (i + 1) : ℂ) * eChar ((i + 1 : ℕ) : ℤ) t) MN,
   add_sub_cancel_left]
 have hc : (∫ t, ‖(u N - u M : Lp ℂ 2 unitMeas) t‖ ^ 2 ∂unitMeas) =
   ∫ t, ‖∑ i ∈ Finset.Ico M N, (a (i + 1) : ℂ) * eChar ((i + 1 : ℕ) : ℤ) t‖ ^ 2 ∂unitMeas :=
  c1_I (((Lp.coeFn_sub (u N) (u M)).and
   ((c1_ap a N).coeFn_toLp.and (c1_ap a M).coeFn_toLp)).mono fun t ⟨x, y, z⟩ => by
   change ‖(u N - u M : Lp ℂ 2 unitMeas) t‖ ^ 2 = _; rw [x, Pi.sub_apply, y, z, hd])
 rw [c1_e (u N - u M), hc, c1_i (Finset.Ico M N) (fun i => (a (i + 1) : ℂ))
   (fun i => ((i + 1 : ℕ) : ℤ)) (fun _ _ _ _ h => Nat.succ_injective (Int.ofNat.inj h)),
  ← sum_range_add_sum_Ico (fun i => a (i + 1) ^ 2) MN, add_sub_cancel_left]
 exact sum_congr rfl fun _ _ => by rw [c1_3, norm_eq_abs, sq_abs]
private lemma c1_ao {a : ℕ → ℝ} (ha : Summable fun n => a (n + 1) ^ 2) :
 IsSepLocalL2Set a unitIco := by
 set u : ℕ → Lp ℂ 2 unitMeas := fun N => (c1_ap a N).toLp (expPartialSum a N)
 have cy : CauchySeq u := by
  rw [Metric.cauchySeq_iff]; intro r hr
  rcases Metric.cauchySeq_iff.mp ha.hasSum.tendsto_sum_nat.cauchySeq (r ^ 2) (sq_pos_of_pos hr)
   with ⟨K, hK⟩
  have hb : ∀ p q, K ≤ p → p ≤ q → dist (u q) (u p) < r := fun p q hp pQ => by
   have h := hK q (hp.trans pQ) p hp
   rw [dist_eq, abs_of_nonneg (sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono pQ) fun _ _ _ => c1_av _)), ← c1_as a pQ] at h
   rw [dist_eq_norm]; exact lt_of_not_ge fun g => h.not_ge (pow_le_pow_left₀ hr.le g 2)
  refine ⟨K, fun m hm n hn => ?_⟩
  rcases le_total m n with h | h
  · rw [dist_comm]; exact hb m n hm h
  · exact hb n m hn h
 rcases cauchySeq_tendsto_of_complete cy with ⟨g, hg⟩
 have aE := Lp.aestronglyMeasurable g; set e : ℝ → ℂ := aE.mk g
 have h0 : Tendsto (fun N => ‖u N - g‖ ^ 2) atTop (nhds 0) := by
  have h := (c1_J.mp hg).pow 2; rwa [zero_pow two_ne_zero] at h
 have eQ : ∀ N, ‖u N - g‖ ^ 2 = ∫ t, ‖expPartialSum a N t - e t‖ ^ 2 ∂unitMeas := fun N => by
  rw [c1_e (u N - g)]
  exact c1_I (((Lp.coeFn_sub (u N) g).and
   ((c1_ap a N).coeFn_toLp.and aE.ae_eq_mk)).mono fun t ⟨x, y, z⟩ => by
   change ‖(u N - g : Lp ℂ 2 unitMeas) t‖ ^ 2 = _; rw [x, Pi.sub_apply, y, z])
 have mE : MemLp e 2 unitMeas := (Lp.memLp g).ae_eq aE.ae_eq_mk
 exact ⟨c1_1, Set.Subset.rfl, e, aE.stronglyMeasurable_mk.measurable,
  c1_k (μ := unitMeas) (Φ := expPartialSum a) (w := e)
   (fun N => ((c1_ap a N).sub mE).norm.integrable_sq) (h0.congr eQ)⟩
private lemma l2_summable_localL2Set {a : ℕ → ℝ}
 (ha : Summable (fun n : ℕ => a (n + 1) ^ 2)) : IsLocalL2Set a unitIco := by
 rcases c1_ao ha with ⟨m, u, e, eM, ht⟩
 have h4 := ENNReal.Tendsto.const_mul ht (Or.inr (@ofReal_ne_top 4)); rw [mul_zero] at h4
 refine ⟨m, u, fun t => 2 * (e t).re, measurable_const.mul (c1_ae.comp eM),
  c1_ad (fun N => ?_) h4⟩
 have hf : Measurable fun t => c1_r (‖expPartialSum a N t - e t‖ ^ 2) :=
  (((continuous_expPartialSum a N).measurable.sub eM).norm.pow_const 2).ennreal_ofReal
 rw [← lintegral_const_mul _ hf]
 refine lintegral_mono fun t => ?_
 rw [← ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), cosinePartialSum_re_exp]; refine ofReal_le_ofReal ?_
 have h := c1_ag (expPartialSum a N t - e t)
 have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
 rw [sq_abs, Complex.sub_re] at h2; linarith
private lemma cantor_lebesgue_zero_domain {a : ℕ → ℝ}
 (ha : ¬ Tendsto a atTop (nhds 0)) : operatorDomain a = {0} := by
 rw [Metric.tendsto_atTop] at ha
 simp only [not_forall, not_exists, not_lt, dist_eq, sub_zero] at ha
 rcases ha with ⟨e, he, fR⟩
 have hme : volume.restrict (Set.Ioc (0 : ℝ) 1) = unitMeas := restrict_congr_set Ico_ae_eq_Ioc.symm
 have cs : ∀ F, MeasurableSet F → F ⊆ unitIco →
   Tendsto (fun n : ℕ => ∫ t in F, cos (2 * c1_p * n * t) ^ 2) atTop
    (nhds ((1 / 2 : ℝ) * (volume F).toReal)) := fun F Fm Fu => by
  have lP : MemLp (F.indicator fun _ => (1 : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
   rw [hme]; exact (memLp_const 1).indicator Fm
  have hs := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) lP
  have cF : ∀ m : ℤ, (∫ t in F, eChar m t) =
    fourierCoeffOn zero_lt_one (F.indicator fun _ => (1 : ℂ)) (-m) := fun m => by
   have : Fact ((0 : ℝ) < (1 : ℝ) - 0) := ⟨by norm_num⟩
   rw [fourierCoeffOn_eq_integral]; simp_rw [sub_zero]
   simp only [div_one, one_smul, neg_neg, smul_eq_mul,
    intervalIntegral.integral_of_le zero_le_one, hme]
   rw [← restrict_restrict_of_subset Fu, ← integral_indicator Fm]
   exact (c1_I (c1_A fun t => by
    by_cases h : t ∈ F
    · simp only [c1_R h, mul_one, fourier_coe_apply, eChar, sub_zero,
       Complex.ofReal_one, div_one]; congr 1; push_cast; ring
    · simp [h])).symm
  have t2 : Tendsto (fun n : ℕ => ‖∫ t in F, eChar (2 * n) t‖ ^ 2) atTop (nhds 0) := by
   simp_rw [cF]; exact hs.summable.tendsto_cofinite_zero.comp
    ((show Function.Injective fun n : ℕ => -(2 * (n : ℤ)) from fun _ _ h => by
     dsimp only at h; omega).tendsto_cofinite.comp Nat.cofinite_eq_atTop.symm.le)
  have rE : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (volume F).toReal +
    (1 / 2 : ℝ) * (∫ t in F, eChar (2 * n) t).re) atTop
    (nhds ((1 / 2 : ℝ) * (volume F).toReal)) := by
   simpa using tendsto_const_nhds.add ((squeeze_zero_norm
    (fun _ => norm_eq_abs _ ▸ c1_ag _)
    (c1_h (fun _ => c1_aw _) t2)).const_mul (1 / 2 : ℝ))
  refine rE.congr fun n => ?_
  have hi : IntegrableOn (eChar (2 * n)) F :=
   (c1_d (c1_6 _)).mono_measure (restrict_mono Fu le_rfl)
  have ri : IntegrableOn (fun t => (eChar (2 * n) t).re) F := c1_7.integrable_comp hi
  have rv : (∫ t in F, eChar (2 * n) t).re = ∫ t in F, (eChar (2 * n) t).re :=
   (c1_7.integral_comp_comm hi).symm
  rw [rv, ← c1_O,
   show (1 / 2 : ℝ) * (volume F).toReal = ∫ _ in F, (1 / 2 : ℝ) by
    simp [measureReal_def, mul_comm], ← integral_add (bdd_integrableOn (c1_b Fu) _)
    (ri.const_mul _)]
  refine c1_I (c1_A fun t => ?_); dsimp only [eChar]
  rw [show (2 : ℂ) * c1_p * ((2 * (n : ℤ) : ℤ) : ℝ) * t * c1_V =
   ((2 * (2 * c1_p * n * t) : ℝ) : ℂ) * c1_V by push_cast; ring, exp_mul_I_re, cos_two_mul]
  ring
 ext f; refine ⟨fun ⟨g, hg⟩ => ?_, ?_⟩
 · have dF : Tendsto (fun n => ‖partialSum a (n + 1) f - partialSum a n f‖ ^ 2)
     atTop (nhds 0) := by
    simpa using ((hg.comp (tendsto_add_atTop_nat 1)).sub hg).norm.pow 2
   have dE : ∀ n, ‖partialSum a (n + 1) f - partialSum a n f‖ ^ 2 =
     4 * a (n + 1) ^ 2 * ∫ p, cos (2 * c1_p * (n + 1 : ℕ) * p.2) ^ 2 * ‖zak f p‖ ^ 2 ∂boxMeas :=
    fun n => by
     rw [← zak_norm, zak_sub, c1_5, ← c1_O]
     refine c1_I ?_
     filter_upwards [Lp.coeFn_sub (zak (partialSum a (n + 1) f)) (zak (partialSum a n f)),
      zak_partialSum a (n + 1) f, zak_partialSum a n f] with p h1 h2 h3
     rw [h1, Pi.sub_apply, h2, h3, ← sub_mul, norm_mul, mul_pow, ← Complex.ofReal_sub,
      c1_3, norm_eq_abs, sq_abs]
     unfold cosinePartialSum; rw [sum_Icc_succ_top (Nat.le_add_left 1 n)]; ring
   have aE := c1_ac (zak f); set f0 := aE.mk (zak f)
   have Fm : Measurable f0 := aE.stronglyMeasurable_mk.measurable
   set r : ℝ → ℝ := fun t => ∫ u, ‖f0 (u, t)‖ ^ 2 ∂unitMeas
   have rM : Measurable r := (Fm.norm.pow_const
    2).stronglyMeasurable.integral_prod_left.measurable
   have Fi : Integrable (fun p : ℝ × ℝ => ‖f0 p‖ ^ 2) (unitMeas.prod unitMeas) := by
    rw [← c1_0]; exact ((Lp.memLp (zak f)).ae_eq aE.ae_eq_mk).norm.integrable_sq
   have fN : ∀ m : ℕ, volume {t ∈ unitIco | 1 / ((m : ℝ) + 1) ≤ r t} = 0 := fun m => by
    set d : ℝ := 1 / ((m : ℝ) + 1); have hd : 0 < d := by positivity
    set F := {t ∈ unitIco | d ≤ r t}
    have mF : MeasurableSet F := c1_1.inter (measurableSet_le measurable_const rM)
    by_contra hne
    have vp : 0 < (volume F).toReal := toReal_pos hne (c1_b c1_W)
    rcases Metric.tendsto_atTop.mp dF (e ^ 2 * d * (volume F).toReal) (by positivity) with ⟨n1, h1⟩
    rcases Metric.tendsto_atTop.mp ((cs F mF c1_W).comp
     (tendsto_add_atTop_nat 1)) ((volume F).toReal / 4) (by positivity) with ⟨n2, h2⟩
    rcases fR (max n1 n2 + 1) with ⟨k, hk, aK⟩
    set n := k - 1; have nK : n + 1 = k := by omega
    have d1 := h1 n (by omega); rw [dist_eq, sub_zero, abs_of_nonneg (c1_av _), dE n] at d1
    have d2 := h2 n (by omega); dsimp only [Function.comp_def] at d2; rw [dist_eq] at d2
    have cc : Continuous fun t : ℝ => cos (2 * c1_p * (n + 1 : ℕ) * t) ^ 2 := by fun_prop
    have ci : Integrable (fun p : ℝ × ℝ => cos (2 * c1_p * (n + 1 : ℕ) * p.2) ^ 2 * ‖f0 p‖ ^ 2)
      (unitMeas.prod unitMeas) := Fi.mono'
     ((cc.comp continuous_snd).aestronglyMeasurable.mul (Fm.aestronglyMeasurable.norm.pow 2))
     (c1_A fun _ => by
      rw [norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (c1_av _) (cos_sq_le_one _))
    have ri : Integrable (fun t => cos (2 * c1_p * (n + 1 : ℕ) * t) ^ 2 * r t) unitMeas :=
     (show Integrable (fun t => ∫ u, cos (2 * c1_p * (n + 1 : ℕ) * t) ^ 2 * ‖f0 (u, t)‖ ^ 2
       ∂unitMeas) unitMeas from ci.swap.integral_prod_left).congr
      (c1_A fun _ => c1_O _ _)
    have iG : d * (∫ t in F, cos (2 * c1_p * (n + 1 : ℕ) * t) ^ 2) ≤
      ∫ p, cos (2 * c1_p * (n + 1 : ℕ) * p.2) ^ 2 * ‖zak f p‖ ^ 2 ∂boxMeas := by
     have ce : (∫ p, cos (2 * c1_p * (n + 1 : ℕ) * p.2) ^ 2 * ‖zak f p‖ ^ 2 ∂boxMeas) =
       ∫ p, cos (2 * c1_p * (n + 1 : ℕ) * p.2) ^ 2 * ‖f0 p‖ ^ 2 ∂unitMeas.prod unitMeas := by
      rw [← c1_0]
      exact c1_I (aE.ae_eq_mk.mono fun p q => by dsimp only; rw [q])
     rw [ce, integral_prod_symm _ ci, c1_I (c1_A fun t =>
      c1_O (cos (2 * c1_p * (n + 1 : ℕ) * t) ^ 2) _),
      ← c1_O]
     refine (integral_mono_ae ((c1_d (cc.const_mul d)).mono_measure
       (restrict_mono c1_W le_rfl))
      (ri.mono_measure (restrict_mono c1_W le_rfl))
      ((ae_restrict_mem mF).mono fun t m => by
       dsimp only; rw [mul_comm]; exact c1_K m.2 (c1_av _))).trans ?_
     rw [← restrict_restrict_of_subset (c1_W : F ⊆ unitIco)]
     exact setIntegral_le_integral ri
      (c1_A fun _ => mul_nonneg (c1_av _) (integral_nonneg fun _ => c1_av _))
    have aS : e ^ 2 ≤ a (n + 1) ^ 2 := nK.symm ▸ sq_abs (a k) ▸ sq_le_sq' (by linarith) aK
    have hm1 := mul_le_mul aS ((c1_K
     (show (volume F).toReal / 4 ≤ _ by linarith [(abs_lt.mp d2).1]) hd.le).trans iG)
     (by positivity) (c1_av _)
    linarith
   refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
   have ce : (∫ p, ‖zak f p‖ ^ 2 ∂boxMeas) = ∫ p, ‖f0 p‖ ^ 2 ∂unitMeas.prod unitMeas := by
    rw [← c1_0]
    exact c1_I (aE.ae_eq_mk.mono fun p q => by dsimp only; rw [q])
   rw [← zak_norm, c1_5, ce, integral_prod_symm _ Fi]
   refine integral_eq_zero_of_ae ((ae_restrict_iff' c1_1).mpr ?_)
   filter_upwards [ae_all_iff.mpr fun m => compl_mem_ae_iff.mpr (fN m)] with t h u
   refine le_antisymm (not_lt.mp fun hp => ?_) (integral_nonneg fun _ => c1_av _)
   rcases exists_nat_one_div_lt hp with ⟨k, hk⟩; exact h k ⟨u, hk.le⟩
 · rintro rfl; exact ⟨0, tendsto_const_nhds.congr fun _ => by simp [partialSum, shiftL2]⟩
private lemma c1_H (x : ℝ) (hx : 0 < x) (xP : x ≤ c1_p) (a b : ℕ) :
 |∑ k ∈ Finset.Icc a b, sin (k * x)| ≤ c1_p / x := by
 have hs : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (half_pos hx) (by linarith)
 by_cases aB : a ≤ b
 · have hi : ∀ m : ℕ, 2 * sin (x / 2) * ∑ k ∈ Finset.Icc a (a + m), sin (k * x) =
     cos ((a - 1 / 2) * x) - cos (((a + m : ℕ) + 1 / 2) * x) := fun m => by
    induction m with
    | zero =>
     simp only [add_zero, Finset.Icc_self, sum_singleton,
      sub_mul, add_mul, show (1 : ℝ) / 2 * x = x / 2 by ring, cos_sub, cos_add]; ring
    | succ r ih =>
     rw [← add_assoc, sum_Icc_succ_top (by omega), mul_add, ih]
     have h1 : (((a + r : ℕ) : ℝ) + 1 / 2) * x = (a + r + 1 : ℕ) * x - x / 2 := by push_cast; ring
     have h2 : (((a + r + 1 : ℕ) : ℝ) + 1 / 2) * x = (a + r + 1 : ℕ) * x + x / 2 := by
      push_cast; ring
     rw [h1, h2, cos_sub, cos_add]; ring
   have ht := Nat.add_sub_of_le aB ▸ hi (b - a)
   have hb : 2 * sin (x / 2) * |∑ k ∈ Finset.Icc a b, sin (k * x)| ≤ 2 := by
    rw [← abs_of_pos (mul_pos two_pos hs), ← abs_mul, ht]
    exact (abs_sub _ _).trans (by
     linarith [abs_cos_le_one ((a - 1 / 2) * x), abs_cos_le_one ((b + 1 / 2) * x)])
   refine ((le_div_iff₀' hs).mpr (show _ ≤ (1 : ℝ) by linarith)).trans ?_
   have hj := mul_le_sin (half_pos hx).le (show x / 2 ≤ c1_p / 2 by linarith)
   rw [show 2 / c1_p * (x / 2) = x / c1_p by ring] at hj
   simpa [one_div_div] using one_div_le_one_div_of_le (div_pos hx pi_pos) hj
 · simp [Finset.Icc_eq_empty aB, div_nonneg pi_pos.le hx.le]
private lemma abel_sum_Icc (c d : ℕ → ℝ) (a m : ℕ) : (∑ k ∈ Finset.Icc a (a + m), c k * d k) =
  (∑ k ∈ Finset.Ico a (a + m), (c k - c (k + 1)) * ∑ j ∈ Finset.Icc a k, d j) +
   c (a + m) * ∑ j ∈ Finset.Icc a (a + m), d j := by
 induction m with
 | zero => simp
 | succ r ih =>
  rw [← add_assoc, sum_Icc_succ_top (by omega), ih, sum_Ico_succ_top (by omega),
   sum_Icc_succ_top (by omega)]; ring
private lemma inv_diff_telescope (a m : ℕ) :
 (∑ k ∈ Finset.Ico a (a + m), ((1 : ℝ) / k - 1 / ((k + 1 : ℕ) : ℝ))) +
  1 / ((a + m : ℕ) : ℝ) = 1 / a := by
 induction m with
 | zero => simp
 | succ r ih => rw [← add_assoc, sum_Ico_succ_top (by omega)]; push_cast at ih ⊢; linarith
private lemma abs_sum_sin_div_le (N : ℕ) (x : ℝ) :
 |∑ n ∈ Finset.Icc 1 N, sin (n * x) / n| ≤ 1 + Real.pi := by
 have hm : ∀ y, 0 ≤ y → y ≤ c1_p → |∑ n ∈ c1_T N, sin (n * y) / n| ≤ 1 + c1_p :=
  fun y y0 yP => by
   rcases eq_or_lt_of_le y0 with rfl | hy
   · simp only [mul_zero, sin_zero, zero_div, sum_const_zero, abs_zero]; linarith [pi_pos]
   · set M := ⌊1 / y⌋₊; set K := min N M
     have hu : c1_T K ∪ Finset.Icc (K + 1) N = c1_T N := by
      ext; simp only [Finset.mem_union, Finset.mem_Icc]; omega
     rw [← hu, sum_union (Finset.disjoint_left.mpr fun _ a b => by
      simp only [Finset.mem_Icc] at a b; omega)]
     refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
     · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => y) fun n hn => ?_).trans
        (by
         simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
         exact (c1_L (by exact_mod_cast min_le_right N M) hy.le).trans
          ((le_div_iff₀ hy).mp (Nat.floor_le (by positivity)))))
       have hp : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
       rw [abs_div, abs_of_pos hp, div_le_iff₀' hp]
       exact abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
     · by_cases h : M < N
       · set a := M + 1; set m := N - a
         have ha : (0 : ℝ) < a := by exact_mod_cast M.succ_pos
         rw [show K + 1 = a by simp [K, a, h.le], show N = a + m by omega,
          show (∑ n ∈ Finset.Icc a (a + m), sin (n * y) / n) =
           ∑ n ∈ Finset.Icc a (a + m), 1 / n * sin (n * y) from sum_congr rfl fun _ _ => by ring,
          abel_sum_Icc]
         refine ((abs_add_le _ _).trans (add_le_add (d := 1 / (a + m : ℕ) * (c1_p / y))
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum
           (g := fun k => ((1 : ℝ) / k - 1 / (k + 1 : ℕ)) * (c1_p / y)) fun k hk => ?_))
          ?_)).trans ?_
         · have hn : 0 ≤ (1 : ℝ) / k - 1 / (k + 1 : ℕ) := sub_nonneg.mpr (one_div_le_one_div_of_le
            (by exact_mod_cast M.succ_pos.trans_le (Finset.mem_Ico.mp hk).1)
            (by exact_mod_cast k.le_succ))
           rw [abs_mul, abs_of_nonneg hn]
           exact c1_K (c1_H y hy yP a k) hn
         · rw [abs_mul, abs_of_nonneg (by positivity)]
           exact c1_K (c1_H y hy yP a (a + m)) (by positivity)
         · rw [← sum_mul, ← add_mul, inv_diff_telescope]
           exact (c1_L ((one_div_le ha hy).mpr
            (by simpa [a, M] using (Nat.lt_floor_add_one (1 / y)).le))
            (div_nonneg pi_pos.le hy.le)).trans_eq (mul_div_cancel₀ c1_p hy.ne')
       · rw [Finset.Icc_eq_empty (by dsimp only [K]; omega), sum_empty, abs_zero]
         exact pi_pos.le
 set p := 2 * c1_p; have hp : 0 < p := mul_pos two_pos pi_pos
 set q : ℤ := ⌊x / p⌋; set y := x - q * p
 have y0 : 0 ≤ y := sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _))
 have yP : y < p := by
  simp only [y]; linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))]
 rw [show (∑ n ∈ c1_T N, sin (n * x) / n) = ∑ n ∈ c1_T N, sin (n * y) / n from
  sum_congr rfl fun n _ => by
   rw [show (n : ℝ) * x = n * y + ((n * q : ℤ) : ℝ) * (2 * c1_p) by
     dsimp only [y, p]; push_cast; ring,
    sin_add_int_mul_two_pi]]
 by_cases h : y ≤ c1_p
 · exact hm y y0 h
 · rw [show (∑ n ∈ c1_T N, sin (n * y) / n) =
    -∑ n ∈ c1_T N, sin (n * (p - y)) / n by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun n _ => by
     rw [show (n : ℝ) * y = -(n * (p - y)) + (n : ℤ) * (2 * c1_p) by
       dsimp only [p]; push_cast; ring,
      sin_add_int_mul_two_pi, sin_neg, neg_div], abs_neg]
   exact hm (p - y) (by linarith) (by simp only [p] at yP ⊢; linarith)
private lemma boundedNonL1Seq_properties : ¬ Summable (fun n : ℕ => |boundedNonL1Seq (n + 1)|) ∧
  Summable (fun n : ℕ => boundedNonL1Seq (n + 1) ^ 2) ∧
  (∀ N θ, |cosinePartialSum boundedNonL1Seq N θ| ≤ 2 * (1 + Real.pi)) := by
 refine ⟨fun hs => ?_, ?_, fun N t => ?_⟩
 · have hq : Summable (fun n : ℕ => sin (n + 1 : ℕ) ^ 2 / (n + 1 : ℕ)) :=
    .of_nonneg_of_le (fun _ => by positivity) (fun n => by
     simp only [boundedNonL1Seq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, abs_div,
      abs_of_pos (show (0 : ℝ) < (n + 1 : ℕ) by positivity)]
     exact div_le_div_of_nonneg_right (by
      rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
      (by positivity)) hs
   have s1 : 0 < sin 1 := sin_pos_of_pos_of_lt_pi zero_lt_one (by
    have := sin_lt (show 0 < c1_p / 6 by linarith [pi_pos]); rw [sin_pi_div_six] at this; linarith)
   have cs : ∀ b : ℕ, 1 ≤ b → |∑ j ∈ c1_T b, cos (2 * j)| ≤ 1 / sin 1 := fun b hb => by
    have ht : ∀ m : ℕ, 2 * sin 1 * ∑ j ∈ c1_T (1 + m), cos (2 * j) =
      sin (2 * (1 + m : ℕ) + 1) - sin 1 := fun m => by
     induction m with
     | zero =>
      have : sin ((2 : ℝ) + 1) - sin ((2 : ℝ) - 1) = 2 * sin 1 * cos 2 := by
       rw [sin_add, sin_sub]; ring
      norm_num at this ⊢; linarith
     | succ r ih =>
      rw [← add_assoc, sum_Icc_succ_top (by omega), mul_add, ih]
      have : sin (2 * (1 + r + 1 : ℕ) + 1) - sin (2 * (1 + r + 1 : ℕ) - 1) =
        2 * sin 1 * cos (2 * (1 + r + 1 : ℕ)) := by rw [sin_add, sin_sub]; ring
      rw [show (2 : ℝ) * (1 + r : ℕ) + 1 = 2 * (1 + r + 1 : ℕ) - 1 by push_cast; ring]
      linarith
    rw [le_div_iff₀' s1]
    have : |2 * sin 1 * ∑ j ∈ c1_T b, cos (2 * j)| ≤ 2 := by
     rw [show b = 1 + (b - 1) by omega, ht (b - 1)]
     exact (abs_sub _ _).trans
      (by linarith [abs_sin_le_one (2 * (1 + (b - 1) : ℕ) + 1), abs_sin_le_one 1])
    rw [abs_mul, abs_of_pos (mul_pos two_pos s1)] at this; linarith
   have cb : ∀ N : ℕ, |∑ k ∈ c1_T N, cos (2 * k) / k| ≤ 1 / sin 1 := fun N => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [c1_T, Finset.Icc_eq_empty (by omega), sum_empty, abs_zero]; positivity
    · set m := N - 1
      rw [show N = 1 + m by omega, show (∑ k ∈ c1_T (1 + m), cos (2 * k) / k) =
        ∑ k ∈ c1_T (1 + m), 1 / k * cos (2 * k) from sum_congr rfl fun _ _ => by ring,
       abel_sum_Icc]
      refine ((abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
       (sum_le_sum (g := fun k => ((1 : ℝ) / k - 1 / (k + 1 : ℕ)) * (1 / sin 1)) fun k hk => ?_))
       ?_)).trans_eq (by rw [← sum_mul, ← add_mul, inv_diff_telescope 1 m]; simp)
      · have hn : 0 ≤ (1 : ℝ) / k - 1 / (k + 1 : ℕ) := sub_nonneg.mpr (one_div_le_one_div_of_le
         (by exact_mod_cast (Finset.mem_Ico.mp hk).1) (by exact_mod_cast k.le_succ))
        rw [abs_mul, abs_of_nonneg hn]
        exact c1_K (cs k (Finset.mem_Ico.mp hk).1) hn
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact c1_K (cs _ (by omega)) (by positivity)
   refine not_summable_natCast_inv ((summable_nat_add_iff 1).mp (summable_of_sum_range_le
    (c := 2 * (∑' n : ℕ, sin (n + 1 : ℕ) ^ 2 / (n + 1 : ℕ)) + 1 / sin 1)
    (fun _ => by positivity) fun N => ?_))
   have h1 := hq.sum_le_tsum (Finset.range N) fun _ _ => by positivity
   have h2 := (c1_ar (fun k : ℕ => cos (2 * k) / k) N).symm
   have hi : (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ)⁻¹) =
     2 * (∑ n ∈ Finset.range N, sin (n + 1 : ℕ) ^ 2 / (n + 1 : ℕ)) +
      ∑ n ∈ Finset.range N, cos (2 * (n + 1 : ℕ)) / (n + 1 : ℕ) := by
    rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun n _ => ?_
    rw [← mul_div_assoc, ← add_div, inv_eq_one_div, cos_two_mul]
    congr 1; linarith [sin_sq_add_cos_sq (n + 1 : ℕ)]
   rw [hi, h2]; linarith [(abs_le.mp (cb N)).2]
 · exact .of_nonneg_of_le (fun _ => c1_av _) (fun n => by
    simp only [boundedNonL1Seq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, div_pow]
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← one_div]
    exact div_le_div_of_nonneg_right (sin_sq_le_one _) (c1_av _))
    ((summable_nat_add_iff 1).mpr (summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)))
 · rw [show cosinePartialSum boundedNonL1Seq N t =
    (∑ n ∈ c1_T N, sin (n * (1 + 2 * c1_p * t)) / n) +
     ∑ n ∈ c1_T N, sin (n * (1 - 2 * c1_p * t)) / n by
    rw [cosinePartialSum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun n hn => ?_
    simp only [boundedNonL1Seq, show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega, ↓reduceIte,
     mul_add, mul_sub, mul_one, sin_add, sin_sub,
     show (n : ℝ) * (2 * c1_p * t) = 2 * c1_p * n * t by ring]; ring]
   exact (abs_add_le _ _).trans (by
    linarith [abs_sum_sin_div_le N (1 + 2 * c1_p * t), abs_sum_sin_div_le N (1 - 2 * c1_p * t)])
private lemma c1_aq {a : ℕ → ℝ} {C : ℝ}
 (hC : ∀ N, ∀ t ∈ unitIco, |cosinePartialSum a N t| ≤ C) : Summable fun n => a (n + 1) ^ 2 :=
 summable_of_sum_range_le (c := C ^ 2 / 2) (fun _ => c1_av _) fun N => by
  let ep : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), Nat.cast_injective⟩
  let en : ℕ ↪ ℤ := ⟨fun n => -(n : ℤ), fun _ _ q => Int.ofNat.inj (neg_injective q)⟩
  have dj : Disjoint ((c1_T N).map ep) ((c1_T N).map en) :=
   Finset.disjoint_left.mpr fun _ h1 h2 => by
    rcases mem_map.mp h1 with ⟨i, hi, rfl⟩; rcases mem_map.mp h2 with ⟨j, hj, q⟩
    change -(j : ℤ) = (i : ℤ) at q; rw [c1_T, Finset.mem_Icc] at hi hj; omega
  let S := (c1_T N).map ep ∪ (c1_T N).map en
  have he : ∀ t, ‖∑ k ∈ S, (a k.natAbs : ℂ) * eChar (id k) t‖ ^ 2 = cosinePartialSum a N t ^ 2 :=
   fun t => by
    dsimp only [id]; rw [← sq_abs (cosinePartialSum a N t), ← norm_eq_abs, ← c1_3, c1_o,
     sum_union dj, sum_map, sum_map, c1_2, star_sum]
    refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_)
     (sum_congr rfl fun k _ => ?_))
    · change (a (k : ℤ).natAbs : ℂ) * eChar (k : ℤ) t = _; rw [Int.natAbs_natCast]
    · change (a (-(k : ℤ)).natAbs : ℂ) * eChar (-(k : ℤ)) t = _
      rw [Int.natAbs_neg, Int.natAbs_natCast, star_mul', ← eChar_neg, c1_4, c1_X]
  have ho := (c1_I (c1_A he)).symm.trans
   (c1_i S (fun k => (a k.natAbs : ℂ)) id fun _ _ _ _ q => q)
  have hr : (∑ k ∈ S, ‖(a k.natAbs : ℂ)‖ ^ 2) = 2 * ∑ i ∈ Finset.range N, a (i + 1) ^ 2 := by
   rw [sum_union dj, sum_map, sum_map, two_mul, ← c1_ar (fun k => a k ^ 2)]
   exact congrArg₂ (· + ·)
    (sum_congr rfl fun k _ => by
     change ‖(a (k : ℤ).natAbs : ℂ)‖ ^ 2 = _; rw [Int.natAbs_natCast, c1_3, norm_eq_abs, sq_abs])
    (sum_congr rfl fun k _ => by
     change ‖(a (-(k : ℤ)).natAbs : ℂ)‖ ^ 2 = _
     rw [Int.natAbs_neg, Int.natAbs_natCast, c1_3, norm_eq_abs, sq_abs])
  have hl : (∫ t, cosinePartialSum a N t ^ 2 ∂unitMeas) ≤ ∫ _, C ^ 2 ∂unitMeas :=
   integral_mono_ae (c1_d ((continuous_cosinePartialSum a N).pow 2)) (integrable_const (C ^ 2))
    ((ae_restrict_mem c1_1).mono fun t m => by
     dsimp only; rw [← sq_abs (cosinePartialSum a N t)]
     exact pow_le_pow_left₀ (abs_nonneg _) (hC N t m) 2)
  simp only [integral_const, measureReal_def, unitMeas_univ, toReal_one, one_smul] at hl; linarith
private lemma c1_at {a : ℕ → ℝ} {C : ℝ} (hC : ∀ N, ∀ t ∈ unitIco, |cosinePartialSum a N t| ≤ C)
 {Ω : Set ℝ} {s : ℝ → ℝ} (hO : HasLocalL2Symbol a Ω s) (hn : volume (unitIco \ Ω) = 0)
 (f : RealL2) : ∃ g, ((zak g : ℝ × ℝ → ℂ) =ᵐ[boxMeas] fun p => (s p.2 : ℂ) * zak f p) ∧
  (f, g) ∈ operatorGraph a := by
 rcases genL2_tendsto_of_dom (Φ := fun N t => (cosinePartialSum a N t : ℂ))
  (fun N => c1_af.comp (continuous_cosinePartialSum a N))
  (fun N t => by rw [cosinePartialSum_one_sub, c1_4, c1_X])
  ((hasLocalL2Symbol_iff_gen a Ω s).mp hO) hO.1 Set.Subset.rfl (C := C) (d := fun _ => 0)
  measurable_const ((ae_restrict_mem hO.1).mono fun t m N => by
   rw [add_zero, mul_one, c1_3, norm_eq_abs]; exact hC N t (hO.2.1 m)) f
  (((c1_g hn).and (ae_restrict_mem c1_9)).mono fun p ⟨x, y⟩ z => (x ⟨y.2, z⟩).elim)
  (by simpa only [zero_pow two_ne_zero, zero_mul] using integrable_const (0 : ℝ))
  with ⟨g, hg, ht⟩
 exact ⟨g, hg, (graph_tendsto_iff_zak (fun N t => (cosinePartialSum a N t : ℂ))
  (zak_partialSum a) f g).mpr ht⟩
private lemma cosinePartialSum_unif_bdd_imp {a : ℕ → ℝ}
 (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ N, ∀ θ ∈ unitIco, |cosinePartialSum a N θ| ≤ C) :
 Summable (fun n : ℕ => a (n + 1) ^ 2) ∧ IsBoundedEverywhereGraph (operatorGraph a) ∧
  IsClosed (operatorGraph a) := by
 rcases h with ⟨C, hC0, hC⟩; have ha2 := c1_aq hC
 rcases exists_hasLocalL2Symbol a with ⟨Ω, s, hO⟩
 have al := c1_at hC hO (hO.2.2.2.2 unitIco (l2_summable_localL2Set ha2))
 have bN : ∀ N f, ‖partialSum a N f‖ ≤ C * ‖f‖ := fun N f => by
  have hq : ‖partialSum a N f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
   rw [← zak_norm, c1_5, mul_pow, ← zak_norm f, c1_5, ← c1_O]
   exact integral_mono_ae (c1_M (zak (partialSum a N f))) ((c1_M (zak f)).const_mul (C ^ 2))
    (((zak_partialSum a N f).and (ae_restrict_mem c1_9)).mono fun p ⟨e, m⟩ => by
     dsimp only; rw [e, norm_mul, mul_pow, c1_3, norm_eq_abs]
     exact c1_L (pow_le_pow_left₀ (abs_nonneg _) (hC N p.2 m.2) 2) (c1_av _))
  nlinarith only [hq, c1_aw (partialSum a N f), mul_nonneg hC0 (c1_aw f)]
 refine ⟨ha2, ⟨fun f => ⟨(al f).choose, (al f).choose_spec.2⟩, C, hC0, fun f g fG =>
  le_of_tendsto (Tendsto.norm fG) (c1_A fun N => bN N f)⟩, ?_⟩
 have hq : closure (operatorGraph a) = operatorGraph a :=
  Set.Subset.antisymm (fun ⟨f, g⟩ hc => by
   rcases al f with ⟨g', hg', fG'⟩
   have hm := ((genL2_closure_iff (Φ := fun N t => (cosinePartialSum a N t : ℂ))
    (fun N => c1_af.comp (continuous_cosinePartialSum a N))
    (fun N t => by rw [cosinePartialSum_one_sub, c1_4, c1_X])
    ((hasLocalL2Symbol_iff_gen a Ω s).mp hO) (zak_partialSum a) f g).mp hc).2
   have h0 : ‖g - g'‖ ^ 2 = 0 := by
    rw [← zak_norm, zak_sub, c1_5]
    exact integral_eq_zero_of_ae (((Lp.coeFn_sub (zak g) (zak g')).and (hm.and hg')).mono
     fun p ⟨x, y, z⟩ => by
      change ‖(zak g - zak g' : BoxL2) p‖ ^ 2 = 0
      rw [x, Pi.sub_apply, y, z, sub_self, norm_zero, zero_pow two_ne_zero])
   have eg : g = g' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
   rwa [eg]) subset_closure
 rw [← hq]; exact isClosed_closure
private noncomputable def reflectL2 (f : RealL2) : RealL2 := MeasureTheory.Lp.compMeasurePreserving
 Neg.neg mp_neg f
private lemma reflectL2_invol (f : RealL2) : reflectL2 (reflectL2 f) = f := by
 have mP := mp_neg
 apply Lp.ext
 filter_upwards [Lp.coeFn_compMeasurePreserving (reflectL2 f) mP,
  c1_aj mP (Lp.coeFn_compMeasurePreserving f mP)]
  with x h1 h2
 dsimp only [reflectL2, Function.comp_def] at h1 h2 ⊢; rw [h1, h2, neg_neg]
private lemma reflectL2_continuous : Continuous reflectL2 := by
 refine Metric.continuous_iff.mpr fun f e he => ⟨e, he, fun g hg => ?_⟩
 have h : reflectL2 g - reflectL2 f = reflectL2 (g - f) :=
  ((Lp.compMeasurePreservingₗ ℝ Neg.neg mp_neg).map_sub g f).symm
 rwa [dist_eq_norm, h, reflectL2, Lp.norm_compMeasurePreserving, ← dist_eq_norm]
private lemma reflectL2_leftPartialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) :
 reflectL2 (leftPartialSum a N f) = rightPartialSum a N (reflectL2 f) := by
 let L : RealL2 →ₗ[ℝ] RealL2 := Lp.compMeasurePreservingₗ ℝ Neg.neg mp_neg
 change L (∑ n ∈ c1_T N, a n • shiftL2 n f) = ∑ n ∈ c1_T N, a n • shiftL2 (-n) (L f)
 rw [_root_.map_sum]; refine sum_congr rfl fun n _ => ?_
 rw [map_smul]; congr 1; apply Lp.ext
 filter_upwards [Lp.coeFn_compMeasurePreserving (shiftL2 n f) mp_neg,
  c1_aj mp_neg (shiftL2_ae n f), shiftL2_ae (-n) (reflectL2 f),
  (c1_aj (c1_8 (-(n : ℤ) : ℝ)))
   (Lp.coeFn_compMeasurePreserving f mp_neg)] with x h1 h2 h3 h4
 change reflectL2 (shiftL2 n f) x = shiftL2 (-n) (reflectL2 f) x
 dsimp only [reflectL2, Function.comp_def] at h1 h2 h3 h4 ⊢
 rw [h1, h2, h3, Int.cast_neg, h4]; congr 1; push_cast; ring
end

section
open MeasureTheory Filter Set Finset Real
private abbrev c2_U := Ioo (0 : ℝ) 1
private abbrev c2_K := IsConvexNullSeq
private lemma c2_ce (a : ℕ → ℝ) (N : ℕ) (t : ℝ) : |cosinePartialSum a N t| ≤ 2 * ‖expPartialSum a N
 t‖ := by
 rw [cosinePartialSum_re_exp, abs_mul, abs_of_pos two_pos]; linarith [Complex.abs_re_le_norm
  (expPartialSum a N t)]
private lemma c2_ri {p q : ℝ} (h : 0 ≤ q) : ENNReal.ofReal p ≤ ENNReal.ofReal q ↔ p ≤ q :=
 ENNReal.ofReal_le_ofReal_iff h
private lemma c2_ev {α : Type*} {l : Filter α} {p : α → Prop} (h : ∀ x, p x) : ∀ᶠ x in l, p x :=
 Eventually.of_forall h
private abbrev c2_ml {a b c : ℝ} (h : a ≤ b) (c0 : 0 ≤ c) := mul_le_mul_of_nonneg_left h c0
private abbrev c2_mr {a b c : ℝ} (h : a ≤ b) (c0 : 0 ≤ c) := mul_le_mul_of_nonneg_right h c0
private abbrev c2_vl {a b c : ℝ} (a0 : 0 ≤ a) (c0 : 0 < c) (h : c ≤ b) := div_le_div_of_nonneg_left
 a0 c0 h
private abbrev c2_mi {a b k : ℕ} (h : k ∈ Finset.Icc a b) := Finset.mem_Icc.mp h
private abbrev c2_mo {a b k : ℕ} (h : k ∈ Finset.Ico a b) := Finset.mem_Ico.mp h
private abbrev c2_rp {x y z : ℝ} (x0 : 0 < x) (h : x ≤ y) (z0 : z ≤ 0) := rpow_le_rpow_of_nonpos x0
 h z0
private lemma c2_om {f : ℝ → ℝ} (h : Measurable f) : Measurable fun t => (f t : ℂ) :=
 Complex.continuous_ofReal.measurable.comp h
private abbrev c2_lg {a : ℕ → ℝ} {W s} (h : HasLocalL2Symbol a W s) := (hasLocalL2Symbol_iff_gen a W
 s).mp h
private lemma c2_cc (a : ℕ → ℝ) (N : ℕ) : Continuous fun t => (cosinePartialSum a N t : ℂ) :=
 Complex.continuous_ofReal.comp (continuous_cosinePartialSum a N)
private lemma c2_cs (a : ℕ → ℝ) (N : ℕ) (t : ℝ) : (cosinePartialSum a N (1 - t) : ℂ) = star
 (cosinePartialSum a N t : ℂ) := by
 simp [cosinePartialSum_one_sub]
private lemma c2_ze {u v : RealL2} (h : ⇑(zak u) =ᵐ[boxMeas] zak v) : u = v := by
 refine sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
 rw [← zak_norm, zak_sub, boxL2_norm_sq]
 exact integral_eq_zero_of_ae ((Lp.coeFn_sub (zak u) (zak v)).mp (h.mono fun p e s => by
  dsimp only; rw [s, Pi.sub_apply, e, sub_self, norm_zero, zero_pow two_ne_zero]; rfl))
private lemma c2_z0 {u : RealL2} (h : ⇑(zak u) =ᵐ[boxMeas] 0) : u = 0 :=
 c2_ze (by rw [zak_zero]; exact h.trans (Lp.coeFn_zero ℂ 2 boxMeas).symm)
private lemma c2_fp {u : RealL2} {w : ℝ → ℂ} {h : ℝ → ℝ} (he : ⇑(zak u) =ᵐ[boxMeas] fun p => w p.2 *
 h p.2) : ‖u‖ ^ 2 = ∫ t, ‖w t‖ ^ 2 * h t ^ 2 ∂unitMeas := by
 rw [← zak_norm, boxL2_norm_sq, integral_congr_ae (he.mono fun p e => show _ = (1 : ℝ) *
  (‖w p.2‖ ^ 2 * h p.2 ^ 2) by
   rw [e, norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, one_mul]), boxMeas_eq_prod,
  integral_prod_mul (fun _ : ℝ => (1 : ℝ)) fun t => ‖w t‖ ^ 2 * h t ^ 2]
 simp [measureReal_def]
private lemma c2_in : volume (Ico (0 : ℝ) 1 \ Ioo 0 1) = 0 := measure_mono_null (fun _ ⟨h1, h2⟩ =>
 mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun p => h2 ⟨p, h1.2⟩) h1.1)) volume_singleton
private lemma restrict_eq_of_sub_null {A B : Set ℝ} (hsub : B ⊆ A) (hnull : volume (A \ B) = 0) :
 volume.restrict A = volume.restrict B :=
 Measure.restrict_congr_set (ae_eq_set.mpr ⟨hnull, by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩)
private lemma isClosed_zakSupport (S : Set ℝ) (hSm : MeasurableSet S) : IsClosed {f : RealL2 | ∀ᵐ p
 ∂boxMeas, p.2 ∉ S → (zak f : ℝ × ℝ → ℂ) p = 0} := by
 convert (isClosed_zakMulSet S hSm (fun _ => 0) measurable_const).preimage (continuous_id.prodMk
  (continuous_const (y := (0 : RealL2)))) using 1
 ext f; refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
 rw [zak_zero]; exact (Lp.coeFn_zero ℂ 2 boxMeas).mono fun _ e => by rw [zero_mul, e]; rfl
end
/-- Structural properties of translation-averaging operator graphs for every real sequence `a`:
`operatorGraph a` is a real-linear symmetric closable graph containing `sepOperatorGraph a`, the
separate and one-sided graphs are closable, and closedness of `operatorGraph a` (respectively
`sepOperatorGraph a`) implies closedness of `operatorKernel a` (respectively
`sepOperatorKernel a`). -/
theorem operatorGraph_symmetric_and_closable (a : ℕ → ℝ) :
    ((0 : RealL2), (0 : RealL2)) ∈ operatorGraph a ∧
      (∀ (c : ℝ) (p q : RealL2 × RealL2),
        p ∈ operatorGraph a → q ∈ operatorGraph a → c • p + q ∈ operatorGraph a) ∧
      IsSymmetricGraph (operatorGraph a) ∧
      sepOperatorGraph a ⊆ operatorGraph a ∧
      IsClosableGraph (operatorGraph a) ∧
      IsClosableGraph (sepOperatorGraph a) ∧
      IsClosableGraph (leftOperatorGraph a) ∧
      IsClosableGraph (rightOperatorGraph a) ∧
      (IsClosed (operatorGraph a) → IsClosed (operatorKernel a)) ∧
      (IsClosed (sepOperatorGraph a) → IsClosed (sepOperatorKernel a)) := by
 open MeasureTheory Filter Set Finset Real in
 have hl (N : ℕ) (c : ℝ) (u v : RealL2) : partialSum a N (c • u + v) = c • partialSum a N u +
  partialSum a N v := by
  simp only [partialSum, smul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [shiftL2_add_apply, shiftL2_smul]; module
 have hs : sepOperatorGraph a ⊆ operatorGraph a := by
  rintro ⟨f, _⟩ ⟨u, v, h1, h2, rfl⟩
  simpa [operatorGraph, partialSum_eq_left_add_right] using h1.add h2
 have h0z (g : RealL2) (w : ℝ → ℂ) (h : ∀ᵐ p ∂boxMeas, zak g p = w p.2 * zak 0 p) : g = 0 :=
  c2_z0 (by
   rw [zak_zero] at h; filter_upwards [h, Lp.coeFn_zero ℂ 2 boxMeas] with p e z
   rw [e, z, Pi.zero_apply, mul_zero])
 have hcS : IsClosableGraph (operatorGraph a) := fun g hg => by
  rcases exists_hasLocalL2Symbol a with ⟨W, s, hW⟩
  exact h0z g (fun t => s t) ((genL2_closure_iff (c2_cc a) (c2_cs a) (c2_lg hW) (zak_partialSum a)
   0 g).mp hg).2
 have hcL : IsClosableGraph (leftOperatorGraph a) := fun g hg => by
  rcases exists_hasSepLocalL2Symbol a with ⟨W, e, hW⟩
  exact h0z g e ((genL2_closure_iff (continuous_expPartialSum a) (expPartialSum_one_sub a) hW
   (zak_leftPartialSum a) 0 g).mp hg).2
 have hr0 : reflectL2 0 = 0 := by simp [reflectL2]
 have hcR : IsClosableGraph (rightOperatorGraph a) := fun g hg => by
  rcases mem_closure_iff_seq_limit.mp hg with ⟨u, hu, ht⟩
  have h1 := (reflectL2_continuous.tendsto 0).comp ((continuous_fst.tendsto _).comp ht)
  rw [hr0] at h1
  have hm := mem_closure_of_tendsto (s := leftOperatorGraph a) (h1.prodMk_nhds
   ((reflectL2_continuous.tendsto g).comp ((continuous_snd.tendsto _).comp ht))) (c2_ev fun n =>
   ((reflectL2_continuous.tendsto _).comp (hu n)).congr fun N => by
    simpa [reflectL2_invol] using (congrArg reflectL2 (reflectL2_leftPartialSum a N (reflectL2 (u
     n).1))).symm)
  rw [← reflectL2_invol g, hcL _ hm, hr0]
 have hi (u v : RealL2) : (∫ x, u x * v x) = inner ℝ u v := by
  rw [L2.inner_def]; simp [mul_comm]
 refine ⟨by simp [operatorGraph, partialSum, shiftL2], fun c p q hp hq => by
  simpa [operatorGraph, hl] using (hp.const_smul c).add hq, fun u x v y h1 h2 => ?_, hs, hcS,
  fun g h => hcS g (closure_mono hs h), hcL, hcR,
  fun h => h.preimage (continuous_id.prodMk continuous_const),
  fun h => h.preimage (continuous_id.prodMk continuous_const)⟩
 have t1 := (((continuous_const (y := u)).inner (𝕜 := ℝ) continuous_id').tendsto y).comp h2
 have t2 := ((continuous_id'.inner (𝕜 := ℝ) (continuous_const (y := v))).tendsto x).comp h1
 rw [hi, hi]; refine tendsto_nhds_unique t1 (t2.congr fun N => ?_); dsimp only [Function.comp_def]
 rw [← hi, ← hi, zak_inner, zak_inner]; congr 1; refine integral_congr_ae ?_
 filter_upwards [zak_partialSum a N u, zak_partialSum a N v] with p p1 p2
 rw [p1, p2, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
/-- Existence, essential uniqueness, pointwise-convergence and `l^2` inclusion, dense-domain
equivalence, and Cantor-Lebesgue zero-domain dichotomy for the maximal local-`L^2` cosine symbol
of every real sequence `a`. -/
theorem localL2Symbol_and_density (a : ℕ → ℝ) :
    (∃ Ω s, HasLocalL2Symbol a Ω s) ∧
      (∀ Ω₁ s₁ Ω₂ s₂, HasLocalL2Symbol a Ω₁ s₁ → HasLocalL2Symbol a Ω₂ s₂ →
        MeasureTheory.volume (Ω₁ \ Ω₂) = 0 ∧ MeasureTheory.volume (Ω₂ \ Ω₁) = 0 ∧
          ∀ᵐ θ ∂MeasureTheory.volume.restrict Ω₁, s₁ θ = s₂ θ) ∧
      (∀ Ω s, HasLocalL2Symbol a Ω s →
        MeasureTheory.volume (pointwiseConvSet a \ Ω) = 0 ∧
          (Summable (fun n : ℕ => a (n + 1) ^ 2) →
            MeasureTheory.volume (Set.Ico (0 : ℝ) 1 \ Ω) = 0) ∧
          (Dense (operatorDomain a) ↔ MeasureTheory.volume (Set.Ico (0 : ℝ) 1 \ Ω) = 0)) ∧
      (¬ Filter.Tendsto a Filter.atTop (nhds 0) →
        operatorDomain a = {0} ∧ sepOperatorDomain a = {0} ∧
          IsClosed (operatorGraph a) ∧ IsClosed (sepOperatorGraph a)) := by
 open MeasureTheory Filter Set Finset Real in
 refine ⟨exists_hasLocalL2Symbol a, fun W1 s1 W2 s2 h1 h2 => ?_, fun W s hW => ?_, fun hn => ?_⟩
 · rcases hasMaxGenL2_unique (fun N => (c2_cc a N).measurable) (c2_lg h1) (c2_lg h2) with ⟨u, v, w⟩
   exact ⟨u, v, w.mono fun _ h => Complex.ofReal_injective h⟩
 · refine ⟨?_, fun h => hW.2.2.2.2 unitIco (l2_summable_localL2Set h), genL2_dense_iff (c2_cc a)
    (c2_cs a) (c2_lg hW) (zak_partialSum a)⟩
   let P (M : ℕ) := {t ∈ unitIco | (∀ N, |cosinePartialSum a N t| ≤ M) ∧ CauchySeq fun N =>
    cosinePartialSum a N t}
   have hcm (N : ℕ) := (continuous_cosinePartialSum a N).measurable
   have hPm (M : ℕ) : MeasurableSet (P M) := measurableSet_unitIco.inter
    (((Set.ofPred_forall _).symm ▸ MeasurableSet.iInter fun N =>
     measurableSet_le (hcm N).norm measurable_const).inter
    (show MeasurableSet {t | CauchySeq _} by
     rw [show {t | CauchySeq fun N => cosinePartialSum a N t} = ⋂ k : ℕ, ⋃ K, ⋂ m ≥ K, ⋂ n ≥ K,
         {t | |cosinePartialSum a m t - cosinePartialSum a n t| ≤ 1 / ((k : ℝ) + 1)} by
         ext t; simp only [Metric.cauchySeq_iff, dist_eq, mem_iInter, mem_iUnion]
         exact ⟨fun c k => let ⟨K, hK⟩ := c _ (by positivity);
          ⟨K, fun m hm n hn => (hK m hm n hn).le⟩, fun c e he =>
          let ⟨k, hk⟩ := exists_nat_one_div_lt he; let ⟨K, hK⟩ := c k;
          ⟨K, fun m hm n hn => (hK m hm n hn).trans_lt hk⟩⟩]
     exact .iInter fun _ => .iUnion fun _ => .iInter fun m => .iInter fun _ =>
      .iInter fun n => .iInter fun _ =>
      measurableSet_le ((hcm m).sub (hcm n)).norm measurable_const))
   have hPL (M : ℕ) : IsLocalL2Set a (P M) := by
    have hx (t : ℝ) : ∃ y, t ∈ P M → Tendsto (fun N => cosinePartialSum a N t) atTop (nhds y) := by
     by_cases h : t ∈ P M
     · exact let ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h.2.2; ⟨y, fun _ => hy⟩
     · exact ⟨0, fun p => (h p).elim⟩
    choose y hy using hx; let g := (P M).indicator y
    have hgm : Measurable g := measurable_of_tendsto_metrizable (fun N => (hcm N).indicator (hPm M))
     (tendsto_pi_nhds.mpr fun t => by
      by_cases h : t ∈ P M
      · simpa [g, h] using hy t h
      · simp [g, h])
    have hf : volume (P M) ≠ ⊤ := ne_top_of_le_ne_top (by simp [unitIco]) (measure_mono
     inter_subset_left)
    refine ⟨hPm M, inter_subset_left, g, hgm, ?_⟩
    simpa using tendsto_lintegral_of_dominated_convergence (F := fun N t => ENNReal.ofReal
     ((cosinePartialSum a N t - g t)
     ^ 2)) (f := fun _ => 0) (fun _ => ENNReal.ofReal ((2 * (M : ℝ)) ^ 2)) (fun N =>
     ENNReal.measurable_ofReal.comp (((hcm N).sub hgm).pow_const 2)) (fun N => (ae_restrict_mem (hPm
     M)).mono fun t ht => ENNReal.ofReal_le_ofReal (by
       have hb : |g t| ≤ M := le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        (by simpa [g, ht] using hy t ht)) (c2_ev ht.2.1)
       rw [← sq_abs (cosinePartialSum a N t - g t)]
       exact sq_le_sq' (by linarith [abs_nonneg (cosinePartialSum a N t - g t)])
        (by linarith [abs_sub (cosinePartialSum a N t) (g t), ht.2.1 N])))
     (by rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
     ((ae_restrict_mem (hPm M)).mono fun t ht => by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
       (by simpa [g, ht] using ((hy t ht).sub_const (y t)).pow 2))
   refine measure_mono_null (fun t ⟨⟨hu, _, hy⟩, hn⟩ => ?_) (measure_iUnion_null fun M => hW.2.2.2.2
    (P M) (hPL M))
   rcases (Metric.isBounded_range_of_tendsto _ hy).exists_norm_le with ⟨R, hR⟩
   rcases exists_nat_ge R with ⟨M, hM⟩
   exact mem_iUnion.mpr ⟨M, ⟨hu, fun N => (hR _ ⟨N, rfl⟩).trans hM, hy.cauchySeq⟩, hn⟩
 · have hd := cantor_lebesgue_zero_domain hn
   rcases operatorGraph_symmetric_and_closable a with ⟨h0, _, _, hs, _⟩
   have h0s : ((0 : RealL2), (0 : RealL2)) ∈ sepOperatorGraph a :=
    ⟨0, 0, by simp [leftPartialSum, shiftL2], by simp [rightPartialSum, shiftL2], by simp⟩
   have hg1 : operatorGraph a = {(0, 0)} := Set.ext fun ⟨f, g⟩ =>
    ⟨fun h => by obtain rfl : f = 0 := mem_singleton_iff.mp (hd ▸ ⟨g, h⟩)
                 exact Prod.ext rfl (tendsto_nhds_unique h h0),
     fun h => (Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ h0⟩
   have hg2 : sepOperatorGraph a = {(0, 0)} := Set.ext fun p => ⟨fun h => hg1 ▸ hs h, fun h =>
    h.symm ▸ h0s⟩
   exact ⟨hd, Set.ext fun f => ⟨fun ⟨g, h⟩ => hd ▸ ⟨g, hs h⟩, fun h => h.symm ▸ ⟨0, h0s⟩⟩, hg1 ▸
    isClosed_singleton, hg2 ▸ isClosed_singleton⟩
section
open MeasureTheory Filter Set Finset Real
private lemma c2_du {a : ℕ → ℝ} (hu : operatorDomain a = Set.univ) :
 ∃ C ≥ 0, ∀ N, ∀ t ∈ unitIco, |cosinePartialSum a N t| ≤ C := by
 rcases uniform_multiplier_bound (E := Ioo 0 1) measurableSet_Ioo Subset.rfl (fun _ h => ⟨by
  linarith [h.2], by linarith [h.1]⟩) (fun N t => (cosinePartialSum a N t : ℂ)) (fun N => (c2_cc a
  N).measurable) (fun N t _ => by simp [cosinePartialSum_one_sub]) (fun N => by
   rcases isCompact_Icc.exists_bound_of_continuousOn (continuous_cosinePartialSum a N).continuousOn
    with ⟨B, hB⟩
   exact ⟨max B 0, le_max_right _ _, fun t ht => by
    rw [Complex.norm_real]; exact (hB t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)⟩)
  (fun h hm _ hs => by
   rcases exists_zak_real_fiber h hm (c2_ev hs) with ⟨f, hf, _⟩
   rcases (show f ∈ operatorDomain a from hu ▸ Set.mem_univ f) with ⟨g, hg⟩
   rcases (Metric.isBounded_range_of_tendsto _ hg.norm).exists_norm_le with ⟨R, hR⟩
   refine ⟨max R 0 ^ 2, fun N => ?_⟩
   rw [← c2_fp (w := fun t => (cosinePartialSum a N t : ℂ)) (h := h)
    (by filter_upwards [zak_partialSum a N f, hf] with _ p1 p2; rw [p1, p2])]
   exact sq_le_sq' (by linarith [norm_nonneg (partialSum a N f), le_max_right R 0]) ((le_abs_self
    _).trans ((hR _ ⟨N, rfl⟩).trans (le_max_left _ _)))) with ⟨C, hC0, ha⟩
 refine ⟨C, hC0, fun N t ht => by_contra fun hg => ?_⟩
 rcases Metric.continuousAt_iff.mp (continuous_cosinePartialSum a N).norm.continuousAt _ (half_pos
  (sub_pos.mpr (lt_of_not_ge hg))) with ⟨d, hd, hb⟩
 have hp : 0 < volume (Ioo (max t 0) (min (t + d / 2) 1)) := by
  rw [volume_Ioo, ENNReal.ofReal_pos, sub_pos, lt_min_iff]
  exact ⟨max_lt (by linarith) (by linarith [ht.1]), max_lt ht.2 zero_lt_one⟩
 have hz := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp
  (ha.mono fun x h => by simpa [Complex.norm_real] using h N))
 refine hp.ne' (measure_mono_null (fun x hx => show ¬(x ∈ c2_U → _) from fun hc => ?_) hz)
 have hv := hb (show dist x t < d by
  rw [dist_eq, abs_lt]; exact
  ⟨by linarith [le_max_left t 0, hx.1], by linarith [min_le_left (t + d / 2) 1, hx.2]⟩)
 rw [dist_eq, norm_eq_abs, norm_eq_abs] at hv; linarith [(abs_lt.mp hv).1, hc ⟨(le_max_right _
  _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩]
private lemma c2_b1 {a : ℕ → ℝ} (h : IsBoundedEverywhereGraph (closure (operatorGraph a)))
 (W : Set ℝ) (s : ℝ → ℝ) (hW : HasLocalL2Symbol a W s) :
 volume (Set.Ico (0 : ℝ) 1 \ W) = 0 ∧ ∃ C ≥ 0, ∀ᵐ θ ∂volume.restrict (Set.Ico 0 1), |s θ| ≤ C := by
 rcases h with ⟨ha, C, hC0, hb⟩
 have hWg := (c2_lg hW); have hcl := genL2_closure_iff (c2_cc a) (c2_cs a) hWg (zak_partialSum a)
 rcases exists_zak_real_fiber (fun _ => 1) (memLp_const _) (c2_ev fun _ => rfl) with ⟨u, hu, _⟩
 rcases ha u with ⟨v, hv⟩; rcases (hcl u v).mp hv with ⟨ho, hm⟩
 have h0 : volume (unitIco \ W) = 0 := by
  have hz := measure_mono_null (s := unitIco ×ˢ (unitIco \ W)) (fun p hp h => hp.2.2 h)
   (ae_iff.mp (by filter_upwards [hu, ho] with p h1 h2; by_contra n; simpa [h1] using h2 n))
  rwa [Measure.restrict_apply (measurableSet_unitIco.prod (measurableSet_unitIco.diff hW.1)),
   inter_eq_self_of_subset_left (prod_mono_right Set.sdiff_subset), show (volume : Measure (ℝ ×
   ℝ)) = volume.prod volume from rfl, Measure.prod_prod, volume_Ico, sub_zero, ENNReal.ofReal_one,
   one_mul] at hz
 have hsi : Integrable (fun t => s t ^ 2) unitMeas :=
  ((boxMeas_eq_prod ▸ (Lp.memLp (zak v)).norm.integrable_sq.congr
   (by filter_upwards [hm, hu] with p h1 h2; simp [h1, h2]) :
   Integrable (fun p : ℝ × ℝ => s p.2 ^ 2) _).swap.integral_prod_left).congr
   (c2_ev fun _ => by simp [Prod.swap, measureReal_def])
 rcases hasMaxGenL2_conjSym (fun N => (c2_cc a N).measurable) (c2_cs a) hWg with ⟨S, hSm, hSs,
  hSn, hSf, hSw⟩
 let B := {t ∈ S | C < |s t|}
 have hBm : MeasurableSet B := hSm.inter (measurableSet_lt measurable_const hW.2.2.1.norm)
 have hBf t (h : t ∈ B) : 1 - t ∈ B :=
  ⟨hSf t h.1, (Complex.ofReal_injective (by simpa using hSw t h.1)).symm ▸ h.2⟩
 have hBu : B ⊆ unitIco := inter_subset_left.trans (hSs.trans (inter_subset_left.trans hW.2.1))
 have hB0 : volume B = 0 := by_contra fun hne => by
  rcases exists_zak_real_fiber (B.indicator fun _ => 1) ((memLp_const 1).indicator hBm) (c2_ev fun
   t => by
    by_cases h : t ∈ B
    · simp [h, hBf t h]
    · simp [h, show 1 - t ∉ B from fun p => h (by simpa using hBf _ p)]) with ⟨fb, hfb, hfq⟩
  rcases ha fb with ⟨gb, hgb⟩
  have hfv : ‖fb‖ ^ 2 = (volume B).toReal := by
   rw [hfq, show (fun t => _) = B.indicator fun _ => (1 : ℝ) from funext fun t => by
    by_cases h : t ∈ B <;> simp [h], integral_indicator hBm,
    Measure.restrict_restrict_of_subset hBu]; simp [measureReal_def]
  have hgv : ‖gb‖ ^ 2 = ∫ t in B, s t ^ 2 := by
   rw [c2_fp (w := fun t => (s t : ℂ)) (h := B.indicator fun _ => 1)
    (by filter_upwards [((hcl fb gb).mp hgb).2, hfb] with _ h1 h2; rw [h1, h2]),
    show (fun t => _) = B.indicator fun t => s t ^ 2 from funext fun t => by
     by_cases h : t ∈ B <;> simp [h], integral_indicator hBm,
    Measure.restrict_restrict_of_subset hBu]
  have hiB := hsi.mono_measure (Measure.restrict_mono hBu le_rfl)
  have hcB := bdd_integrableOn (ne_top_of_le_ne_top (by
   rw [volume_Ico]; exact ENNReal.ofReal_ne_top)
   (measure_mono hBu))
   (C ^ 2)
  have hp : 0 < ∫ t in B, (s t ^ 2 - C ^ 2) := by
   rw [integral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem hBm).mono fun t h => show 0 ≤ s t ^
    2 - C ^ 2 by nlinarith only [h.2, hC0, sq_abs (s t)]) (hiB.sub hcB),
     Measure.restrict_apply' hBm,
    inter_eq_self_of_subset_right fun t (h : t ∈ B) => Function.mem_support.mpr (ne_of_gt (by
    nlinarith only [h.2, hC0, sq_abs (s t)]))]
   exact pos_iff_ne_zero.mpr hne
  rw [integral_sub hiB hcB, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm, ← hfv, ←
   hgv] at hp
  nlinarith only [hp, hb fb gb hgb, norm_nonneg gb, mul_nonneg hC0 (norm_nonneg fb)]
 refine ⟨h0, C, hC0, (ae_restrict_iff' measurableSet_unitIco).mpr (ae_iff.mpr (measure_mono_null
  (fun t h => ?_) (measure_union_null (measure_union_null h0 hSn) hB0)))⟩
 by_cases h1 : t ∈ W
 · by_cases h2 : t ∈ S
   · exact .inr ⟨h2, not_le.mp fun l => h fun _ => l⟩
   · exact .inl (.inr ⟨h1, h2⟩)
 · exact .inl (.inl ⟨by_contra fun n => h fun u => (n u).elim, h1⟩)
end

/-- Sharp characterization of everywhere-defined boundedness of `A_a` versus everywhere-defined
boundedness of its closure `closure (operatorGraph a)`, together with genuine unboundedness of
every densely defined closed `A_a` for `a not in l^2` and the oscillatory `l^2 \ l^1` bounded
witness
`boundedNonL1Seq` (`a_n = sin(n) / n`). -/
theorem bounded_everywhere_and_closure_iff (a : ℕ → ℝ) :
    (operatorDomain a = Set.univ ↔ IsBoundedEverywhereGraph (operatorGraph a)) ∧
      (IsBoundedEverywhereGraph (operatorGraph a) ↔
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ θ ∈ Set.Ico (0 : ℝ) 1, |cosinePartialSum a N θ| ≤ C) ∧
      (IsBoundedEverywhereGraph (closure (operatorGraph a)) ↔
        ∀ Ω s, HasLocalL2Symbol a Ω s →
          MeasureTheory.volume (Set.Ico (0 : ℝ) 1 \ Ω) = 0 ∧
            ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1),
              |s θ| ≤ C) ∧
      (¬ Summable (fun n : ℕ => a (n + 1) ^ 2) →
        ¬ IsBoundedEverywhereGraph (operatorGraph a) ∧
          (Dense (operatorDomain a) → IsClosed (operatorGraph a) →
            ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : RealL2, (f, g) ∈ operatorGraph a → ‖g‖ ≤ C * ‖f‖)) ∧
      (¬ Summable (fun n : ℕ => |boundedNonL1Seq (n + 1)|) ∧
        Summable (fun n : ℕ => boundedNonL1Seq (n + 1) ^ 2) ∧
        IsBoundedEverywhereGraph (operatorGraph boundedNonL1Seq) ∧
        IsClosed (operatorGraph boundedNonL1Seq)) := by
 open MeasureTheory Filter Set Finset Real in
 have hi1 : operatorDomain a = Set.univ ↔ IsBoundedEverywhereGraph (operatorGraph a) := ⟨fun h =>
  (cosinePartialSum_unif_bdd_imp (c2_du h)).2.1, fun h => eq_univ_of_forall h.1⟩
 have hi2 : IsBoundedEverywhereGraph (operatorGraph a) ↔ ∃ C ≥ 0, ∀ N, ∀ t ∈ unitIco,
  |cosinePartialSum a N t| ≤
  C := ⟨fun h => c2_du (hi1.mpr h), fun h => (cosinePartialSum_unif_bdd_imp h).2.1⟩
 refine ⟨hi1, hi2, ⟨?_, ?_⟩, fun hn => ?_, ?_⟩
 · exact c2_b1
 · intro hc; rcases exists_hasLocalL2Symbol a with ⟨W, s, hW⟩
   rcases hc W s hW with ⟨h0, C, hC0, hC⟩; have hWg := (c2_lg hW)
   have hcl := genL2_closure_iff (c2_cc a) (c2_cs a) hWg (zak_partialSum a)
   rcases hasMaxGenL2_conjSym (fun N => (c2_cc a N).measurable) (c2_cs a) hWg with ⟨S, hSm, _, hSn,
    hSf, hSw⟩
   refine ⟨fun f => ?_, C, hC0, fun f g hfg => ?_⟩
   · let G (p : ℝ × ℝ) : ℂ := (S.indicator s p.2 : ℝ) * zak f p
     rcases exists_zak_of_memLp G (memLp_bdd_mul_box ((c2_om (hW.2.2.1.indicator hSm)).comp
      measurable_snd).aestronglyMeasurable (Lp.memLp (zak f)) C hC0 (qmp_snd_box.ae (p := fun t =>
      ‖((S.indicator s t : ℝ) : ℂ)‖ ≤ C) (hC.mono fun t ht => by
       by_cases h : t ∈ S <;> simp [h, ht, hC0]))) ((zak_conjSym f).mono fun p hp => by
      simp only [G, hp, star_mul']; by_cases h : p.2 ∈ S
      · rw [indicator_of_mem (hSf _ h), indicator_of_mem h, hSw _ h]
      · simp [h, show 1 - p.2 ∉ S from fun q => h (by simpa using hSf _ q)]) with ⟨g, hg⟩
     have ho : ∀ᵐ p ∂boxMeas, p.2 ∉ W → zak f p = 0 := by
      filter_upwards [qmp_snd_box.ae (ae_restrict_of_ae (compl_mem_ae_iff.mpr h0)), ae_restrict_mem
       measurableSet_unitBox] with p hp hb hn; exact (hp ⟨hb.2, hn⟩).elim
     refine ⟨g, (hcl f g).mpr ⟨ho, ?_⟩⟩
     filter_upwards [hg, ho, qmp_snd_box.ae (ae_restrict_of_ae (compl_mem_ae_iff.mpr hSn))] with p
      h1 h2 h3
     by_cases h : p.2 ∈ S
     · simp [G, h1, h]
     · simp [G, h1, h, h2 fun w => h3 ⟨w, h⟩]
   · have hq : ‖g‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
      rw [← zak_norm, boxL2_norm_sq, mul_pow, ← zak_norm f, boxL2_norm_sq, ← integral_const_mul]
      exact integral_mono_ae (Lp.memLp (zak g)).norm.integrable_sq
       ((Lp.memLp (zak f)).norm.integrable_sq.const_mul _)
       ((((hcl f g).mp hfg).2).mp ((qmp_snd_box.ae hC).mono fun p h2 h1 => by
        dsimp only; rw [h1, norm_mul, mul_pow, Complex.norm_real, norm_eq_abs]
        exact c2_mr (sq_le_sq' (by linarith [abs_nonneg (s p.2)]) h2) (sq_nonneg _)))
     nlinarith only [hq, norm_nonneg g, mul_nonneg hC0 (norm_nonneg f)]
 · have hb : ¬IsBoundedEverywhereGraph (operatorGraph a) := fun h => hn
    (cosinePartialSum_unif_bdd_imp (hi2.mp h)).1
   refine ⟨hb, fun hd hc ⟨C, hC0, hC⟩ => hb ⟨fun f => ?_, C, hC0, hC⟩⟩
   rcases mem_closure_iff_seq_limit.mp (hd f) with ⟨u, hu, ht⟩; choose v hv using hu
   have hl := (operatorGraph_symmetric_and_closable a).2.1
   rcases cauchySeq_tendsto_of_complete (show CauchySeq v from Metric.cauchySeq_iff.mpr
    fun e he => by
    rcases Metric.cauchySeq_iff.mp ht.cauchySeq (e / (C + 1)) (by positivity) with ⟨K, hK⟩
    refine ⟨K, fun m hm n hn => ?_⟩
    have h1 := hC (u m - u n) (v m - v n)
     (by simpa [sub_eq_add_neg, add_comm] using hl (-1) (u n, v n) (u m, v m) (hv n) (hv m))
    have h2 : ‖u m - u n‖ < e / (C + 1) := by simpa [dist_eq_norm] using hK m hm n hn
    rw [dist_eq_norm];
     exact (by linarith only [h1, norm_nonneg (u m - u n)] : _ ≤ (C + 1) * _).trans_lt
     ((mul_lt_mul_of_pos_left h2 (by linarith)).trans_eq (mul_div_cancel₀ e (by linarith))))
    with ⟨g, hg⟩
   exact ⟨g, hc.mem_of_tendsto (ht.prodMk_nhds hg) (c2_ev hv)⟩
 · rcases boundedNonL1Seq_properties with ⟨h1, h2, h3⟩
   rcases cosinePartialSum_unif_bdd_imp ⟨2 * (1 + π), by positivity, fun N t _ => h3 N t⟩ with
    ⟨_, h4, h5⟩
   exact ⟨h1, h2, h4, h5⟩
section
open MeasureTheory Filter Set Finset Real
private lemma c2_wm {F : ℕ → ℝ → ℂ} (hFc : ∀ N, Continuous (F N)) (hFs : ∀ N t, F N (1 - t) = star
 (F N t)) {T : ℕ → RealL2 → RealL2} (hT : ∀ N f, ⇑(zak (T N f)) =ᵐ[boxMeas] fun p => F N p.2 * ⇑(zak
  f)
 p) {E : Set ℝ} (hEm : MeasurableSet E) (hEu : E ⊆ Ioo 0 1) (hEf : ∀ t, t ∈ E → 1 - t ∈ E) {d : ℝ →
 ℝ} (hd : Measurable d) (hd0 : ∀ t, 0 ≤ d t) (hds : ∀ t ∈ E, d (1 - t) = d t) (hdom : ∀ f : RealL2,
 (∀ᵐ p ∂boxMeas, p.2 ∉ E → zak f p = 0) → Integrable (fun p : ℝ × ℝ => d p.2 ^ 2 * ‖zak f p‖ ^ 2)
 boxMeas → ∃ g, Tendsto (fun N => T N f) atTop (nhds g)) : ∃ C ≥ 0, ∀ᵐ t ∂volume.restrict E, ∀ N, ‖F
 N t‖ ≤ C * (1 + d t) := by
 have hp t : 0 < 1 + d t := by linarith [hd0 t]
 let y N t : ℂ := F N t * ((1 + d t)⁻¹ : ℝ)
 have hyn N t : ‖y N t‖ = ‖F N t‖ / (1 + d t) := by
  rw [div_eq_mul_inv, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos (inv_pos.mpr (hp t))]
 rcases uniform_multiplier_bound hEm hEu hEf y (fun N => (hFc N).measurable.mul (c2_om
  (measurable_const.add hd).inv)) (fun N t ht => by simp [y, hFs N t, hds t ht]) (fun N => by
   rcases isCompact_Icc.exists_bound_of_continuousOn (hFc N).continuousOn with ⟨B, hB⟩
   exact ⟨max B 0, le_max_right _ _, fun t ht => by
    rw [hyn]; exact (div_le_self (norm_nonneg _) (by linarith [hd0 t])).trans ((hB t
     (Ioo_subset_Icc_self (hEu ht))).trans (le_max_left _ _))⟩)
  (fun h hm ho he => by
   let h0 t := h t * (1 + d t)⁻¹
   rcases exists_zak_real_fiber h0 ((eLpNorm_mono (hm.aestronglyMeasurable.mul (measurable_const.add
    hd).inv.aestronglyMeasurable) fun t => by
     rw [norm_eq_abs, norm_eq_abs]; change |h t * (1 + d t)⁻¹| ≤ |h t|; rw [abs_mul, abs_of_pos (inv_pos.mpr (hp t)), ←
      div_eq_mul_inv]; exact div_le_self (abs_nonneg _) (by linarith [hd0 t])).trans_lt
      hm.eLpNorm_lt_top) (c2_ev fun t => by
     by_cases ht : t ∈ E
     · simp [h0, he t, hds t ht]
     · simp [h0, ho t ht, ho (1 - t) fun q => ht (by simpa using hEf (1 - t) q)]) with ⟨f, hf, _⟩
   have : IsProbabilityMeasure unitMeas := ⟨unitMeas_univ⟩
   have hmp : MeasurePreserving Prod.snd boxMeas unitMeas := boxMeas_eq_prod ▸ measurePreserving_snd
   rcases hdom f (hf.mono fun p e n => by simp [e, h0, ho p.2 n])
    ((hmp.integrable_comp_of_integrable hm.integrable_sq).mono' (((hd.comp measurable_snd).pow_const
    2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (zak f)).norm.pow 2)) (hf.mono fun p e =>
    by
      rw [norm_of_nonneg (by positivity), e, Complex.norm_real, norm_eq_abs, sq_abs]
      have hl : d p.2 * (1 + d p.2)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (hp p.2)]; linarith
      rw [show d p.2 ^ 2 * h0 p.2 ^ 2 = (d p.2 * (1 + d p.2)⁻¹) ^ 2 * h p.2 ^ 2 by simp [h0]; ring]
      exact mul_le_of_le_one_left (sq_nonneg _)
       (by nlinarith [mul_nonneg (hd0 p.2) (inv_nonneg.mpr (hp p.2).le)])))
     with ⟨g, hg⟩
   rcases (Metric.isBounded_range_of_tendsto _ hg.norm).exists_norm_le with ⟨R, hR⟩
   refine ⟨max R 0 ^ 2, fun N => ?_⟩
   rw [← c2_fp (u := T N f) (w := y N) (h := h) (by
    filter_upwards [hT N f, hf] with p h1 h2
    simp only [h1, h2, y, h0, Complex.ofReal_mul]; ring)]
   exact sq_le_sq' (by linarith [norm_nonneg (T N f), le_max_right R 0]) ((le_abs_self _).trans ((hR
    _ ⟨N, rfl⟩).trans (le_max_left _ _)))) with ⟨C, hC0, ha⟩
 exact ⟨C, hC0, ha.mono fun t ht N => (div_le_iff₀ (hp t)).mp (hyn N t ▸ ht N)⟩
private lemma c2_cm {W S : Set ℝ} (hSm : MeasurableSet S) (hSu : S ⊆ W) (hSf : ∀ t, t ∈ S → 1 - t ∈
 S) {w : ℝ → ℂ} (hw : Measurable w) (hSw : ∀ t ∈ S, w (1 - t) = star (w t)) (f : RealL2) (ho : ∀ᵐ p
 ∂boxMeas, p.2 ∉ S → zak f p = 0) (hi : Integrable (fun p : ℝ × ℝ => ‖w p.2‖ ^ 2 * ‖zak f p‖ ^ 2)
 boxMeas) : ∃ g : RealL2, (∀ᵐ p ∂boxMeas, p.2 ∉ W → zak f p = 0) ∧ ∀ᵐ p ∂boxMeas, zak g p = w p.2
 * zak f p := by
 let G (p : ℝ × ℝ) := S.indicator w p.2 * zak f p
 have ha : AEStronglyMeasurable G boxMeas := ((hw.indicator hSm).comp
  measurable_snd).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (zak f))
 rcases exists_zak_of_memLp G ((memLp_two_iff_integrable_sq_norm ha).mpr (hi.mono' (ha.norm.pow 2)
  (c2_ev fun p => by
   by_cases h : p.2 ∈ S
   · simp [G, h, mul_pow]
   · simp only [G, indicator_of_notMem h, zero_mul, norm_zero, zero_pow two_ne_zero]; positivity)))
  ((zak_conjSym f).mono fun p hp => by
   simp only [G, hp, star_mul']; by_cases h : p.2 ∈ S
   · rw [indicator_of_mem (hSf _ h), indicator_of_mem h, hSw _ h]
   · simp [h, show 1 - p.2 ∉ S from fun q => h (by simpa using hSf _ q)]) with ⟨g, hg⟩
 refine ⟨g, ho.mono fun _ h n => h fun s => n (hSu s), ?_⟩
 filter_upwards [hg, ho] with p h1 h2
 by_cases h : p.2 ∈ S
 · simp [G, h1, h]
 · simp [G, h1, h, h2 h]
private lemma c2_gc {F : ℕ → ℝ → ℂ} (hFc : ∀ N, Continuous (F N)) (hFs : ∀ N t, F N (1 - t) = star
 (F N t)) {T : ℕ → RealL2 → RealL2} (hT : ∀ N f, ⇑(zak (T N f)) =ᵐ[boxMeas] fun p => F N p.2 * ⇑(zak
  f)
 p) {W : Set ℝ} {e w : ℝ → ℂ} (hW : HasMaxGenL2 F W e) (hw : Measurable w) (hws : ∀ t, e (1 - t) =
 star (e t) → w (1 - t) = star (w t)) {G : Set (RealL2 × RealL2)} (hcl : ∀ f g, (f, g) ∈ closure G ↔
 (∀ᵐ p ∂boxMeas, p.2 ∉ W → zak f p = 0) ∧ ∀ᵐ p ∂boxMeas, zak g p = w p.2 * zak f p) (h1 : ∀ f g,
 (f, g) ∈ G → ∃ u, Tendsto (fun N => T N f) atTop (nhds u)) (h2 : ∀ f g u, (⇑(zak g) =ᵐ[boxMeas] fun
  p
 => w p.2 * zak f p) → (⇑(zak u) =ᵐ[boxMeas] fun p => e p.2 * zak f p) → Tendsto (fun N => T N f)
 atTop (nhds u) → (f, g) ∈ G) : IsClosed G ↔ ∃ C, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict W, (⨆ N,
  ENNReal.ofReal ‖F N
 t‖) ≤ ENNReal.ofReal (C * (1 + ‖w t‖)) := by
 constructor
 · intro hc
   rcases hasMaxGenL2_conjSym (fun N => (hFc N).measurable) hFs hW with ⟨S, hSm, hSu, hSn, hSf, hSw⟩
   rcases c2_wm hFc hFs hT hSm (hSu.trans inter_subset_right) hSf hw.norm (fun _ => norm_nonneg _)
    (fun t ht => by rw [hws t (hSw t ht), norm_star]) (fun f ho hi => by
     rcases c2_cm hSm (hSu.trans inter_subset_left) hSf hw (fun t ht => hws t (hSw t ht)) f ho hi
      with ⟨g, a, b⟩
     exact h1 f g (hc.closure_eq ▸ (hcl f g).mpr ⟨a, b⟩)) with ⟨C, hC0, ha⟩
   refine ⟨C, hC0, ?_⟩; rw [restrict_eq_of_sub_null (hSu.trans inter_subset_left) hSn]
   exact ha.mono fun t ht => iSup_le fun N => (c2_ri (by positivity)).mpr (ht N)
 · rintro ⟨C, hC0, ha⟩
   refine isClosed_of_closure_subset fun ⟨f, g⟩ hg => ?_; rcases (hcl f g).mp hg with ⟨ho, hm⟩
   rcases genL2_tendsto_of_dom hFc hFs hW hW.1 Subset.rfl hw.norm (ha.mono fun t ht N => (c2_ri (by
    positivity)).mp (iSup_le_iff.mp ht N)) f ho ((Lp.memLp (zak g)).norm.integrable_sq.congr
    (hm.mono fun p e => by simp [e, mul_pow])) with ⟨u, hu, ht⟩
   exact h2 f g u hm hu ((graph_tendsto_iff_zak F hT f u).mpr ht)
private lemma c2_kc0 {F : ℕ → ℝ → ℂ} (hFc : ∀ N, Continuous (F N)) (hFs : ∀ N t, F N (1 - t) = star
 (F N t)) {T : ℕ → RealL2 → RealL2} (hT : ∀ N f, ⇑(zak (T N f)) =ᵐ[boxMeas] fun p => F N p.2 * ⇑(zak
  f)
 p) {W : Set ℝ} {e w : ℝ → ℂ} (hW : HasMaxGenL2 F W e) (hw : Measurable w) (hws : ∀ t, e (1 - t) =
 star (e t) → w (1 - t) = star (w t)) {G : Set (RealL2 × RealL2)} (hG0 : ∀ f, (f, 0) ∈ G → (∀ᵐ p
 ∂boxMeas, p.2 ∉ W → zak f p = 0) ∧ ∀ᵐ p ∂boxMeas, zak (0 : RealL2) p = w p.2 * zak f p) (hcut :
 ∀ (B : ℕ → Set ℝ), (∀ k, MeasurableSet (B k) ∧ B k ⊆ W ∩ Ioo 0 1 ∧ (∀ t ∈ B k, 1 - t ∈ B k) ∧ (∀ t
 ∈ B k, e (1 - t) = star (e t)) ∧ (∀ t ∈ B k, ‖e t‖ ≤ k) ∧ Tendsto (fun N => ∫ t in B k, ‖F N t - e
 t‖ ^ 2) atTop (nhds 0)) → ∀ (f : RealL2) (k : ℕ), ∃ u v, (⇑(zak u) =ᵐ[boxMeas] {p : ℝ × ℝ | p.2 ∈ B
  k
 ∧ ‖zak f p‖ ≤ k}.indicator (⇑(zak f))) ∧ (⇑(zak v) =ᵐ[boxMeas] fun p => w p.2 * zak u p) ∧ (u, v) ∈
 G) (h1 : ∀ f, (f, 0) ∈ G → ∃ u, Tendsto (fun N => T N f) atTop (nhds u)) (h2 : ∀ f u, (∀ᵐ p
 ∂boxMeas, p.2 ∉ {t ∈ W | w t = 0} → zak f p = 0) → (⇑(zak u) =ᵐ[boxMeas] fun p => e p.2 * zak f p)
 → Tendsto (fun N => T N f) atTop (nhds u) → (f, 0) ∈ G) : IsClosed {f | (f, 0) ∈ G} ↔ ∃ C, 0 ≤ C ∧
 ∀ᵐ t ∂volume.restrict {t ∈ W | w t = 0}, (⨆ N, ENNReal.ofReal ‖F N t‖) ≤ ENNReal.ofReal C := by
 let Z := {t ∈ W | w t = 0}
 have hZm : MeasurableSet Z := hW.1.inter (measurableSet_eq_fun hw measurable_const)
 have hk : closure {f | (f, 0) ∈ G} = {f : RealL2 | ∀ᵐ p ∂boxMeas, p.2 ∉ Z → zak f p = 0} := by
  refine Subset.antisymm (closure_minimal (fun f hf => ?_) (isClosed_zakSupport Z hZm)) fun f (ho :
   ∀ᵐ p ∂boxMeas, _) => ?_
  · rcases hG0 f hf with ⟨a, b⟩; rw [zak_zero] at b
    filter_upwards [a, b, Lp.coeFn_zero ℂ 2 boxMeas] with p p1 p2 p3 hn
    by_cases h : p.2 ∈ W
    · rw [p3, Pi.zero_apply] at p2; exact (mul_eq_zero.mp p2.symm).resolve_left fun z => hn ⟨h, z⟩
    · exact p1 h
  · rcases genL2_sym_exhaustion hFc hFs hW with ⟨B, hB, hBm, hBn⟩
    choose u v hu hv hm using hcut B hB f
    have hoW : ∀ᵐ p ∂boxMeas, p.2 ∉ W → zak f p = 0 := ho.mono fun _ h n => h fun z => n z.1
    refine mem_closure_of_tendsto (cut_seq_tendsto_l2 (fun k => (hB k).1) hBm hBn f hoW f hoW u hu)
     (c2_ev fun k => ?_)
    exact show (u k, 0) ∈ G from c2_z0 (by
     filter_upwards [hv k, hu k, ho] with p p1 p2 p3
     rw [p1, p2, Pi.zero_apply]
     by_cases h : p.2 ∈ Z
     · simp [h.2]
     · simp [p3 h]) ▸ hm k
 rcases hasMaxGenL2_conjSym (fun N => (hFc N).measurable) hFs hW with ⟨S, hSm, hSu, hSn, hSf, hSw⟩
 let E := {t ∈ S | w t = 0}; have hEu : E ⊆ Z := fun _ ⟨a, b⟩ => ⟨(hSu a).1, b⟩
 constructor
 · intro hc
   rcases c2_wm hFc hFs hT (hSm.inter (measurableSet_eq_fun hw measurable_const)) (fun _ h => (hSu
    h.1).2) (fun t h => ⟨hSf t h.1, show w (1 - t) = 0 by rw [hws t (hSw t h.1), h.2, star_zero]⟩)
    measurable_const (fun _ => le_rfl) (fun _ _ => rfl) (fun f ho _ => h1 f (by
     have m : f ∈ closure {f | (f, 0) ∈ G} := by
      rw [hk]; exact ho.mono fun _ h n => h fun z => n (hEu z)
     rwa [hc.closure_eq] at m)) with ⟨C, hC0, ha⟩
   refine ⟨C, hC0, ?_⟩
   rw [restrict_eq_of_sub_null hEu (measure_mono_null (fun _ h => (⟨h.1.1, fun s => h.2 ⟨s, h.1.2⟩⟩
    : _ ∈ W \ S)) hSn)]
   exact ha.mono fun t ht => iSup_le fun N => (c2_ri hC0).mpr (by simpa using ht N)
 · rintro ⟨C, hC0, ha⟩
   refine isClosed_of_closure_subset fun f hf => ?_; rw [hk] at hf
   rcases genL2_tendsto_of_dom (d := fun _ => 0) hFc hFs hW hZm inter_subset_left measurable_const
    (ha.mono fun t ht N => by simpa using (c2_ri hC0).mp (iSup_le_iff.mp ht N))
    f hf (by simp) with ⟨u, hu, ht⟩
   exact h2 f u hf hu ((graph_tendsto_iff_zak F hT f u).mpr ht)
end
/-- Exact maximal-multiplier criterion for closedness of the symmetric averaging operator `A_a`
for an arbitrary real sequence `a`: given its maximal local-`L^2` cosine symbol `s` on `Omega`, the
graph `operatorGraph a` is closed in `L^2(R) x L^2(R)` if and only if
`S_*(a, theta) <= C (1 + |s(theta)|)` for a.e. `theta in Omega`. -/
theorem operatorGraph_isClosed_iff (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ)
    (hΩ : HasLocalL2Symbol a Ω s) :
    IsClosed (operatorGraph a) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂MeasureTheory.volume.restrict Ω,
        cosineMaximal a θ ≤ ENNReal.ofReal (C * (1 + |s θ|)) := by
 simpa [operatorGraph, cosineMaximal, Complex.norm_real, Real.norm_eq_abs] using c2_gc (c2_cc a)
  (c2_cs a) (zak_partialSum a) (c2_lg hΩ) (c2_om hΩ.2.2.1) (fun _ h => h) (genL2_closure_iff
  (c2_cc a) (c2_cs a) (c2_lg hΩ) (zak_partialSum a)) (fun _ g h => ⟨g, h⟩) (fun _ _ _ hm hu ht =>
  c2_ze (hm.trans hu.symm) ▸ ht)
/-- Exact maximal-multiplier criterion for closedness of the kernel `operatorKernel a` for an
arbitrary real sequence `a`: `operatorKernel a` is closed in `L^2(R)` if and only if the maximal
cosine multiplier `S_*(a, .)` is essentially bounded on the zero-locus `{theta in Omega | s(theta)
= 0}` of
the maximal local-`L^2` cosine symbol. -/
theorem operatorKernel_isClosed_iff (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ)
    (hΩ : HasLocalL2Symbol a Ω s) :
    IsClosed (operatorKernel a) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂MeasureTheory.volume.restrict {θ ∈ Ω | s θ = 0},
        cosineMaximal a θ ≤ ENNReal.ofReal C := by
 have hg := (c2_lg hΩ)
 exact (by
  simp only [cosineMaximal, Complex.norm_real, Real.norm_eq_abs,
   Complex.ofReal_eq_zero]; rfl : _ = _).mp (c2_kc0 (w := fun t => (s t : ℂ)) (c2_cc a) (c2_cs a)
   (zak_partialSum a) hg (c2_om hΩ.2.2.1) (fun _ h => h) (fun f hf => (genL2_closure_iff (c2_cc a)
   (c2_cs a) hg (zak_partialSum a) f 0).mp (subset_closure hf)) (genL2_cut_approx (c2_cc a) hg
   (zak_partialSum a)) (fun _ h => ⟨0, h⟩) fun f u ho hu ht => c2_z0 (by
    filter_upwards [hu, ho] with p p1 p2
    rw [p1, Pi.zero_apply]; by_cases h : p.2 ∈ Ω ∧ (s p.2 : ℂ) = 0
    · rw [h.2, zero_mul]
    · rw [p2 h, mul_zero]) ▸ ht)
/-- Exact maximal-multiplier characterizations for the separate two-series averaging operator
`A_a^{sep}`, its kernel `sepOperatorKernel a`, and the one-sided shift operators `A_a^+` and
`A_a^-` for every real sequence `a`: in particular, closedness of `sepOperatorGraph a` is
governed by the asymmetric ratio `E_*(a, theta) / (1 + |2 Re e(theta)|)` whereas closedness of the
one-sided operators `leftOperatorGraph a` and `rightOperatorGraph a` is governed by
`E_*(a, theta) / (1 + ||e(theta)||)`. -/
theorem sep_and_oneSided_isClosed_iff (a : ℕ → ℝ) :
    (∃ Ω e, HasSepLocalL2Symbol a Ω e) ∧
      ∀ Ω e, HasSepLocalL2Symbol a Ω e →
        (Dense (sepOperatorDomain a) ↔ MeasureTheory.volume (Set.Ico (0 : ℝ) 1 \ Ω) = 0) ∧
          (IsClosed (sepOperatorGraph a) ↔
            ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂MeasureTheory.volume.restrict Ω,
              expMaximal a θ ≤ ENNReal.ofReal (C * (1 + |2 * (e θ).re|))) ∧
          (IsClosed (sepOperatorKernel a) ↔
            ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂MeasureTheory.volume.restrict {θ ∈ Ω | (e θ).re = 0},
              expMaximal a θ ≤ ENNReal.ofReal C) ∧
          (IsClosed (leftOperatorGraph a) ↔ IsClosed (rightOperatorGraph a)) ∧
          (IsClosed (leftOperatorGraph a) ↔
            ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂MeasureTheory.volume.restrict Ω,
              expMaximal a θ ≤ ENNReal.ofReal (C * (1 + ‖e θ‖))) := by
 open MeasureTheory Filter Set Finset Real in
 have hFc := continuous_expPartialSum a; have hFs := expPartialSum_one_sub a
 refine ⟨exists_hasSepLocalL2Symbol a, fun W e hW => ?_⟩
 rcases hasMaxGenL2_conjSym (fun N => (hFc N).measurable) hFs hW with ⟨S, hSm, hSu, hSn, hSf, hSw⟩
 have hrL (f u : RealL2) (hu : (f, u) ∈ leftOperatorGraph a) : ∃ v : RealL2, (⇑(zak v) =ᵐ[boxMeas]
  fun p => star (e p.2) * zak f p) ∧ (f, v) ∈ rightOperatorGraph a := by
  have hz := (graph_tendsto_iff_zak (expPartialSum a) (zak_leftPartialSum a) f u).mp hu
  rcases genL2_limit_mem hFc hW f (zak u) hz with ⟨ho, hm⟩
  rcases c2_cm hSm (hSu.trans inter_subset_left) hSf (continuous_star.measurable.comp hW.2.2.1) (fun
   t ht => by dsimp only [Function.comp_def]; rw [hSw t ht]) f (by
    filter_upwards [ho, qmp_snd_box.ae (ae_restrict_of_ae (compl_mem_ae_iff.mpr hSn))] with p h1 h2
     n; exact h1 fun w => h2 ⟨w, n⟩)
   ((Lp.memLp (zak u)).norm.integrable_sq.congr (hm.mono fun p q => by simp [q, mul_pow]))
   with ⟨v, _, hv⟩
  refine ⟨v, hv, (graph_tendsto_iff_zak (fun N t => star (expPartialSum a N t)) (zak_rightPartialSum
   a) f v).mpr (hz.congr fun N => integral_congr_ae (hm.mp (hv.mono fun p h2 h1 => ?_)))⟩
  dsimp only [Function.comp_def] at h2 ⊢; rw [h1, h2, ← sub_mul, ← sub_mul, ← star_sub, norm_mul,
   norm_mul, norm_star]
 let w (t : ℝ) : ℂ := (2 * (e t).re : ℝ)
 have hwm : Measurable w := c2_om (measurable_const.mul (Complex.continuous_re.measurable.comp
  hW.2.2.1))
 have hws t (h : e (1 - t) = star (e t)) : w (1 - t) = star (w t) := by
  have := congrArg Complex.re h; simp [w, this]
 have haE (f u v : RealL2) (h1 : ⇑(zak u) =ᵐ[boxMeas] fun p => e p.2 * zak f p) (h2 : ⇑(zak v)
  =ᵐ[boxMeas] fun p => star (e p.2) * zak f p) : ⇑(zak (u + v)) =ᵐ[boxMeas] fun p => w p.2 * zak f p
  := by
  rw [zak_add]
  filter_upwards [Lp.coeFn_add (zak u) (zak v), h1, h2] with p b p1 p2
  rw [b, Pi.add_apply, p1, p2, ← add_mul]; congr 1; apply Complex.ext <;> simp [w]; ring
 have hWst : HasMaxGenL2 (fun N t => star (expPartialSum a N t)) W (fun t => star (e t)) := ⟨hW.1,
  hW.2.1, continuous_star.measurable.comp hW.2.2.1, by
   rcases hW.2.2.2.1 with ⟨E, hE, hq⟩
   exact ⟨E, fun k => ⟨(hE k).1, (hE k).2.1, by
    simpa only [← star_sub, norm_star] using
    (hE k).2.2⟩, hq⟩, fun F ⟨m, u, z, zm, zF⟩ => hW.2.2.2.2 F ⟨m, u, fun t => star (z t),
     continuous_star.measurable.comp zm, by
      convert zF using 4 with N t; rw [← norm_star, star_sub, star_star]⟩⟩
 have hct (B : ℕ → Set ℝ) (hB : ∀ k, MeasurableSet (B k) ∧ B k ⊆ W ∩ Ioo 0 1 ∧ (∀ t ∈ B k, 1 - t ∈ B
  k) ∧ (∀ t ∈ B k, e (1 - t) = star (e t)) ∧ (∀ t ∈ B k, ‖e t‖ ≤ k) ∧ Tendsto (fun N => ∫ t in B k,
  ‖expPartialSum a N t - e t‖ ^ 2) atTop (nhds 0)) (f : RealL2) k : ∃ u v, (⇑(zak u) =ᵐ[boxMeas] {p
   : ℝ × ℝ |
  p.2 ∈ B k ∧ ‖zak f p‖ ≤ k}.indicator (⇑(zak f))) ∧ (⇑(zak v) =ᵐ[boxMeas] fun p => w p.2 * zak u p)
   ∧
  (u, v) ∈ sepOperatorGraph a := by
  rcases genL2_cut_approx hFc hW (zak_leftPartialSum a) B hB f k with ⟨u, x, hu, hx, hl⟩
  rcases hrL u x hl with ⟨y, hy, hr⟩; exact ⟨u, x + y, hu, haE u x y hx hy, x, y, hl, hr, rfl⟩
 have hsC : closure (sepOperatorGraph a) = {q : RealL2 × RealL2 | (∀ᵐ p ∂boxMeas, p.2 ∉ W → (zak q.1
  : ℝ × ℝ → ℂ) p = 0) ∧ ∀ᵐ p ∂boxMeas, zak q.2 p = w p.2 * zak q.1 p} := by
  refine Subset.antisymm (closure_minimal (fun q ⟨x, y, h1, h2, hs⟩ => ?_) (isClosed_zakMulSet W
   hW.1 w hwm)) fun ⟨f, g⟩ ⟨ho, hm⟩ => ?_
  · rcases genL2_limit_mem hFc hW q.1 (zak x) ((graph_tendsto_iff_zak (expPartialSum a)
     (zak_leftPartialSum a) q.1 x).mp h1) with ⟨ho, m1⟩
    rcases genL2_limit_mem (fun N => (hFc N).star) hWst q.1 (zak y) ((graph_tendsto_iff_zak (fun N t
     => star (expPartialSum a N t)) (zak_rightPartialSum a) q.1 y).mp h2) with ⟨_, m2⟩
    exact ⟨ho, hs.symm ▸ haE q.1 x y m1 m2⟩
  · rcases genL2_sym_exhaustion hFc hFs hW with ⟨B, hB, hBm, hBn⟩
    choose u v hu hv hmem using hct B hB f
    exact mem_closure_of_tendsto ((cut_seq_tendsto_l2 (fun k => (hB k).1) hBm hBn f ho f ho u
     hu).prodMk_nhds (cut_seq_tendsto_l2 (fun k => (hB k).1) hBm hBn f ho g
     (by filter_upwards [ho, hm] with p a b n; simp [b, a n]) v fun k => by
       filter_upwards [hv k, hu k, hm] with p a b c
       by_cases h : p.2 ∈ B k ∧ ‖zak f p‖ ≤ k <;> simp [a, b, c, h]))
     (c2_ev hmem)
 have hlr : IsClosed (leftOperatorGraph a) ↔ IsClosed (rightOperatorGraph a) := by
  let r (q : RealL2 × RealL2) := (reflectL2 q.1, reflectL2 q.2)
  have hrc : Continuous r := reflectL2_continuous.prodMap reflectL2_continuous
  have hp : r ⁻¹' rightOperatorGraph a = leftOperatorGraph a := Set.ext fun ⟨f, g⟩ => ⟨fun (h :
   Tendsto _ _ _) => by
     have q := (reflectL2_continuous.tendsto _).comp h; rw [reflectL2_invol] at q
     exact q.congr fun N => by dsimp; rw [← reflectL2_leftPartialSum, reflectL2_invol],
    fun (h : Tendsto _ _ _) => ((reflectL2_continuous.tendsto g).comp h).congr fun N =>
     reflectL2_leftPartialSum a N f⟩
  exact ⟨fun h => (show r ⁻¹' leftOperatorGraph a = rightOperatorGraph a by
   ext ⟨f, g⟩; simp [← hp, r, reflectL2_invol]) ▸ h.preimage hrc, fun h => hp ▸ h.preimage hrc⟩
 refine ⟨?_, ?_, ?_, hlr, ?_⟩
 · rw [show sepOperatorDomain a = {f | ∃ g, (f, g) ∈ leftOperatorGraph a} from Set.ext fun f => ⟨fun
    ⟨_, x, _, h, _⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => let ⟨y, _, hy⟩ := hrL f x h; ⟨x + y, x, y, h, hy,
     rfl⟩⟩]
   exact genL2_dense_iff hFc hFs hW (zak_leftPartialSum a)
 · simpa [expMaximal, w, Complex.norm_real, norm_eq_abs] using c2_gc hFc hFs (zak_leftPartialSum a)
    hW hwm hws (fun f g => by rw [hsC]; rfl) (by rintro _ _ ⟨x, _, l, _⟩; exact ⟨x, l⟩) fun f g x hm
    hx ht => by
     rcases hrL f x ht with ⟨y, hy, hr⟩
     exact ⟨x, y, ht, hr, c2_ze (hm.trans (haE f x y hx hy).symm)⟩
 · simpa only [sepOperatorKernel, expMaximal, w, Complex.ofReal_eq_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] using c2_kc0 hFc hFs (zak_leftPartialSum a) hW hwm hws
    (fun f h => by have c : (f, (0 : RealL2)) ∈ closure (sepOperatorGraph a) := subset_closure h
                   rw [hsC] at c; exact c) hct (by rintro _ ⟨x, _, l, _⟩; exact ⟨x, l⟩) fun f x ho
                    hx ht => by
     rcases hrL f x ht with ⟨y, hy, hr⟩; refine ⟨x, y, ht, hr, (c2_z0 ?_).symm⟩
     filter_upwards [haE f x y hx hy, ho] with p p1 p2
     rw [p1, Pi.zero_apply]
     by_cases h : p.2 ∈ W ∧ w p.2 = 0
     · rw [h.2, zero_mul]
     · rw [p2 h, mul_zero]
 · simpa [leftOperatorGraph, expMaximal] using c2_gc hFc hFs (zak_leftPartialSum a) hW hW.2.2.1 (fun
    _ h => h) (genL2_closure_iff hFc hFs hW (zak_leftPartialSum a)) (fun _ g h => ⟨g, h⟩) fun _ _ _
    hm hu ht => c2_ze (hm.trans hu.symm) ▸ ht
section
open MeasureTheory Filter Set Finset Real
private lemma pi_lt_four_aux : π < 4 := by
 by_contra g; have s := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
  (by linarith [pi_pos]) (by linarith : 1 ≤ π / 4)
 rw [sin_pi_div_four] at s; nlinarith [sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1), sq_sqrt (show (0
  : ℝ) ≤ 2 by norm_num)]
private lemma c2_ta {a : ℕ → ℝ} (ha : c2_K a) (p : ℕ) : Tendsto (fun r => a (p + r)) atTop (nhds 0)
 := by
 simpa [Function.comp_def, add_comm] using ha.2.2.comp (tendsto_add_atTop_nat p)
private lemma convexNull_le {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤
 m) : a m ≤ a n := by
 obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
 induction k with
 | zero => simp
 | succ r ih => exact (ha.1 (n + r) (by omega)).trans (ih (by omega))
private lemma convexNull_nonneg {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ a n
 := le_of_tendsto (c2_ta ha n) (Eventually.of_forall fun _ => convexNull_le ha hn (by omega))
private abbrev c2_nn {a : ℕ → ℝ} (h : c2_K a) {n : ℕ} (n1 : 1 ≤ n) := convexNull_nonneg h n1
private lemma c2_dn {a : ℕ → ℝ} (ha : c2_K a) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ a n - a (n + 1) :=
 sub_nonneg.mpr (ha.1 n hn)
private lemma c2_dl {a : ℕ → ℝ} (ha : c2_K a) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) : a m - a (m + 1)
 ≤ a n - a (n + 1) := by
 obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
 induction k with
 | zero => simp
 | succ r ih =>
  rw [show n + (r + 1) + 1 = n + r + 2 by omega, show n + (r + 1) = n + r + 1 by omega]
  linarith [ih (by omega), ha.2.1 (n + r) (by omega)]
private lemma c2_dt (a : ℕ → ℝ) (p m : ℕ) : (∑ k ∈ Finset.Ico p (p + m), (a k - a (k + 1))) = a p -
 a (p + m) := by
 induction m with
 | zero => simp
 | succ r ih => rw [← add_assoc, sum_Ico_succ_top (by omega), ih]; ring
private lemma c2_d2 (a : ℕ → ℝ) (p m : ℕ) : (∑ k ∈ Finset.Ico p (p + m), (a k - 2 * a (k + 1) + a (k
 + 2))) = a p - a (p + 1) - (a (p + m) - a (p + m + 1)) := by
 simpa [show ∀ k, a k - 2 * a (k + 1) + a (k + 2) = a k - a (k + 1) - (a (k + 1) - a (k + 2)) from
  fun _ => by ring] using c2_dt (fun k => a k - a (k + 1)) p m
private lemma c2_ic (p m : ℕ) (h : p ≤ m + 1) :
 Finset.Icc p (m + 1) = insert (m + 1) (Finset.Icc p m) := by ext; simp; omega
private lemma c2_iu {α : Type*} [AddCommMonoid α] (f : ℕ → α) {L M : ℕ} (h : L ≤ M) : (∑ k ∈
 Finset.Icc 1 M, f k) = (∑ k ∈ Finset.Icc 1 L, f k) + ∑ k ∈ Finset.Icc (L + 1) M, f k := by
 rw [← sum_union (disjoint_left.mpr fun _ a b => by simp at a b; omega)]; congr 1; ext; simp; omega
private lemma c2_sr (f : ℕ → ℝ) (N : ℕ) : (∑ n ∈ range N, f (n + 1)) = ∑ k ∈ Finset.Icc 1 N, f k :=
 by
 induction N with
 | zero => simp
 | succ m ih => rw [sum_range_succ, ih, c2_ic 1 m (by omega), sum_insert (by simp), add_comm]
private lemma c2_gl {a : ℕ → ℝ} (ha : c2_K a) {p q : ℕ} (hp : 1 ≤ p) (h : p ≤ q) : ((q - p : ℕ) : ℝ)
 * (a q - a (q + 1)) ≤ a p - a q ∧ a p - a q ≤ ((q - p : ℕ) : ℝ) * (a p - a (p + 1)) := by
 have e : a p - a q = ∑ k ∈ Finset.Ico p q, (a k - a (k + 1)) := by
  simpa [Nat.add_sub_of_le h] using (c2_dt a p (q - p)).symm
 have c : ((q - p : ℕ) : ℝ) = (Finset.Ico p q).card := by simp
 refine ⟨?_, ?_⟩ <;> rw [e, c, ← nsmul_eq_mul, ← sum_const]
 · exact sum_le_sum fun k hk => c2_dl ha (hp.trans (c2_mo hk).1) (c2_mo hk).2.le
 · exact sum_le_sum fun k hk => c2_dl ha hp (c2_mo hk).1
private lemma c2_cw (a : ℕ → ℝ) (M : ℕ) : cesaroExcess a M = ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * (a k -
 a (k + 1)) := by
 induction M with
 | zero => simp [cesaroExcess]
 | succ m ih =>
  unfold cesaroExcess at ih ⊢
  rw [c2_ic 1 m (by omega), sum_insert (by simp), sum_insert (by simp), ← ih, show (∑ k ∈ Finset.Icc
   1 m,
   (a k - a (m + 2))) = (∑ k ∈ Finset.Icc 1 m, (a k - a (m + 1))) + ∑ _k ∈ Finset.Icc 1 m, (a (m +
    1) - a (m +
   2)) by rw [← sum_add_distrib]; congr 1; ext; ring]
  simp; ring
private lemma cesaroExcess_sum_eq (a : ℕ → ℝ) (M : ℕ) : (∑ k ∈ Finset.Icc 1 M, a k) = cesaroExcess a
 M + (M : ℝ) * a (M + 1) := by
 simp [cesaroExcess, sum_sub_distrib]
private lemma sq_diff2_identity (a : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) : (∑ k ∈ Finset.Icc 1 M, ((k + 1 :
 ℕ) : ℝ) ^ 2 * (a k - 2 * a (k + 1) + a (k + 2))) + ((M + 1 : ℕ) : ℝ) ^ 2 * (a (M + 1) - a (M + 2))
 = (2 * a 1 - a 2) - a (M + 1) + 2 * cesaroExcess a M := by
 obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
 induction r with
 | zero => simp [cesaroExcess]; ring
 | succ m ih =>
  have e := ih (by omega); simp only [← add_assoc, c2_cw] at e ⊢
  rw [c2_ic 1 (1 + m) (by omega), sum_insert (by simp), sum_insert (by simp)]
  push_cast at e ⊢; linarith
private lemma c2_cn {a : ℕ → ℝ} (ha : c2_K a) (M : ℕ) : 0 ≤ cesaroExcess a M := sum_nonneg fun _ h
 => sub_nonneg.mpr (convexNull_le ha (c2_mi h).1 (by linarith [(c2_mi h).2]))
private lemma c2_cmo {a : ℕ → ℝ} (ha : c2_K a) {m n : ℕ} (h : m ≤ n) : cesaroExcess a m ≤
 cesaroExcess a n := by
 simp only [c2_cw]; exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) fun _ k _
  => mul_nonneg (Nat.cast_nonneg _) (c2_dn ha (c2_mi k).1)
private lemma c2_ks (M : ℕ) : (M : ℝ) ^ 2 ≤ 2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) := by
 induction M with
 | zero => simp
 | succ m ih => rw [c2_ic 1 m (by omega), sum_insert (by simp)]; push_cast; nlinarith
private lemma c2_sp {t : ℝ} (ht : t ∈ c2_U) : 0 < sin (π * t) := sin_pos_of_pos_of_lt_pi
 (mul_pos pi_pos ht.1) (by nlinarith only [pi_pos, ht.2])
private lemma c2_p4 : (1 / 4 : ℝ) ≤ 4 / π ^ 2 := by
 rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [pi_lt_four_aux, pi_pos]
private lemma sin_pi_ge_of_sym {θ δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : δ ≤ 1 - θ) : 2 * δ ≤ sin
 (π * θ) := by
 have g x (a : δ ≤ x) (b : x ≤ 1 / 2) : 2 * δ ≤ sin (π * x) := by
  have j := mul_le_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos] : π * x ≤ π / 2)
  have : 2 / π * (π * x) = 2 * x := by field_simp
  linarith
 rcases le_total θ (1 / 2) with h | h
 · exact g θ h1 h
 · simpa [mul_sub, mul_one] using g (1 - θ) h2 (by linarith)
private lemma c2_es {a : ℕ → ℝ} (ha : c2_K a) (t : ℝ) (N : ℕ) : ‖expPartialSum a N t‖ ≤ ∑ k ∈
 Finset.Icc 1 N, a k := (norm_sum_le _ _).trans (sum_le_sum fun k hk => by
  change ‖(a k : ℂ) * eChar k t‖ ≤ a k
  simp [eChar_norm, abs_of_nonneg (c2_nn ha (c2_mi hk).1)])
private lemma c2_eg {t : ℝ} (ht : t ∈ c2_U) (p q : ℕ) : ‖∑ j ∈ Finset.Icc p q, eChar (j : ℤ) t‖ ≤ 1
 / sin (π * t) := by
 have hs := c2_sp ht
 by_cases h : p ≤ q
 · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
   have tl : (eChar 1 t - 1) * ∑ j ∈ Finset.Icc p (p + m), eChar j t = eChar (p + m + 1 : ℕ) t -
    eChar p t := by
    induction m with
    | zero => simp [sub_mul, ← eChar_add, add_comm]
    | succ r ih =>
     rw [← add_assoc, c2_ic p (p + r) (by omega), sum_insert (by simp), mul_add, ih
     (by omega), sub_mul, one_mul, ← eChar_add, show (1 : ℤ) + (p + r + 1 : ℕ) = (p + r + 1 + 1 : ℕ)
     by omega]
     ring
   have hd : ‖eChar 1 t - 1‖ = 2 * sin (π * t) := by
    have hq : ‖eChar 1 t - 1‖ ^ 2 = (2 * sin (π * t)) ^ 2 := by
     rw [← Complex.normSq_eq_norm_sq, show eChar 1 t = Complex.exp ((2 * (π * t) : ℝ) *
      Complex.I) by unfold eChar; congr 1; push_cast; ring, Complex.exp_mul_I, Complex.normSq_apply]
     simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      cos_two_mul', sin_two_mul]; nlinarith [sin_sq_add_cos_sq (π * t)]
    nlinarith [norm_nonneg (eChar 1 t - 1), hs]
   rw [le_div_iff₀ hs]; suffices 2 * sin (π * t) * ‖∑ j ∈ Finset.Icc p (p + m), eChar j t‖ ≤ 2
    by
    linarith
   rw [← hd, ← norm_mul, tl]
   exact (norm_sub_le _ _).trans (by rw [eChar_norm, eChar_norm]; norm_num)
 · simp [Finset.Icc_eq_empty h, hs.le]
private lemma convexNull_exp_cauchy {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {θ : ℝ} (hθ : θ ∈ Ioo (0 :
 ℝ) 1) {M N : ℕ} (hMN : M ≤ N) : ‖expPartialSum a N θ - expPartialSum a M θ‖ ≤ a (M + 1) / sin
 (π * θ) := by
 have ab (c : ℕ → ℝ) (d : ℕ → ℂ) (p m : ℕ) : (∑ k ∈ Finset.Icc p (p + m), (c k : ℂ) * d k) = (∑ k ∈
  Finset.Ico p
  (p + m), ((c k - c (k + 1) : ℝ) : ℂ) * ∑ j ∈ Finset.Icc p k, d j) + c (p + m) * ∑ j ∈ Finset.Icc p
   (p + m), d
  j := by
  induction m with
  | zero => simp
  | succ r ih =>
   rw [← add_assoc, c2_ic p (p + r) (by omega), sum_insert (by simp), ih,
   sum_Ico_succ_top (by omega), sum_insert (by simp)]; push_cast; ring
 rcases eq_or_lt_of_le hMN with rfl | hl
 · simp [div_nonneg (c2_nn ha (n := M + 1) (by omega)) (c2_sp hθ).le]
 · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl)
   have e : expPartialSum a (M + 1 + m) θ - expPartialSum a M θ = ∑ k ∈ Finset.Icc (M + 1) (M + 1 +
    m), (a k : ℂ) * eChar k θ := by unfold expPartialSum; rw [c2_iu _ hMN, add_sub_cancel_left]; rfl
   rw [e, ab]
   refine ((norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum (g := fun k =>
    (a k - a (k + 1)) * (1 / sin (π * θ))) fun k hk => ?_)) (d := a (M + 1 + m) * (1 / sin
    (π * θ))) ?_)).trans_eq (by rw [← sum_mul, ← add_mul, c2_dt]; ring)
   · have k1 : 1 ≤ k := by linarith [(c2_mo hk).1]
     rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (c2_dn ha k1)]
     exact c2_ml (c2_eg hθ _ _) (c2_dn ha k1)
   · have n0 := c2_nn ha (n := M + 1 + m) (by omega)
     rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg n0]; exact c2_ml (c2_eg hθ _ _) n0
private lemma convexNull_hasSymbols {a : ℕ → ℝ} (ha : IsConvexNullSeq a) : ∃ e : ℝ → ℂ,
 HasSepLocalL2Symbol a (Ioo (0 : ℝ) 1) e ∧ HasLocalL2Symbol a (Ioo (0 : ℝ) 1) (fun θ => 2 * (e
 θ).re) ∧ (∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (fun N => expPartialSum a N θ) atTop (nhds (e θ))) ∧ (∀ θ ∈
 Ioo (0 : ℝ) 1, Tendsto (fun N => cosinePartialSum a N θ) atTop (nhds (2 * (e θ).re))) ∧ (∀ θ ∈ Ioo
 (0 : ℝ) 1, e (1 - θ) = star (e θ)) ∧ (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ N : ℕ, ‖expPartialSum a N θ‖ ≤ a 1 /
 sin (π * θ)) := by
 have hc (t : ℝ) : ∃ z, t ∈ c2_U → Tendsto (fun N => expPartialSum a N t) atTop (nhds z) := by
  by_cases ht : t ∈ c2_U; swap; · exact ⟨0, fun p => (ht p).elim⟩
  suffices ∃ z, Tendsto (fun N => expPartialSum a N t) atTop (nhds z) from let ⟨z, hz⟩ := this; ⟨z,
   fun _ => hz⟩
  exact cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun r hr => by
   rcases (Metric.tendsto_atTop.mp (by simpa using (c2_ta ha 1).div_const (sin (π * t)))) (r /
    2) (half_pos hr) with ⟨K, hK⟩
   have h0 := hK K le_rfl
   rw [dist_eq, sub_zero, abs_of_nonneg (div_nonneg (c2_nn ha (by omega)) (c2_sp ht).le), add_comm 1
    K] at h0
   refine ⟨K, fun m hm n hn => ?_⟩
   have d1 := convexNull_exp_cauchy ha ht hm; have d2 := convexNull_exp_cauchy ha ht hn
   rw [dist_eq_norm, show expPartialSum a m t - expPartialSum a n t = (expPartialSum a m t -
    expPartialSum a K t) - (expPartialSum a n t - expPartialSum a K t) by
    ring]; linarith [norm_sub_le (expPartialSum a m t - expPartialSum a K t)
    (expPartialSum a n t - expPartialSum a K t)])
 choose y hy using hc; let e := (c2_U).indicator y
 have hp t (ht : t ∈ c2_U) : Tendsto (fun N => expPartialSum a N t) atTop (nhds (e t)) :=
  by simpa [e, ht] using hy t ht
 have hm : Measurable e := measurable_of_tendsto_metrizable (fun N => (continuous_expPartialSum a
  N).measurable.indicator measurableSet_Ioo) (tendsto_pi_nhds.mpr fun t => by
   by_cases h : t ∈ c2_U
   · exact (hp t h).congr fun _ => (indicator_of_mem h _).symm
   · simp [e, h])
 let E (k : ℕ) := Icc (1 / ((k : ℝ) + 3)) (1 - 1 / ((k : ℝ) + 3))
 have hEu k : E k ⊆ Ioo 0 1 := fun t h => ⟨lt_of_lt_of_le (by positivity) h.1,
  lt_of_le_of_lt h.2 (by linarith [show (0 : ℝ) < 1 / (k + 3) by positivity])⟩
 have hEt k : Tendsto (fun N => ∫⁻ t in E k, ENNReal.ofReal (‖expPartialSum a N t - e t‖ ^ 2)) atTop
  (nhds 0) := ennreal_squeeze (g := fun N => ENNReal.ofReal ((a (1 + N) * (k + 3)) ^ 2)) (fun N =>
   (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((a (1 + N) * (k + 3)) ^ 2))
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ENNReal.ofReal_le_ofReal (by
     have tl : ‖expPartialSum a N t - e t‖ ≤ a (N + 1) / sin (π * t) := le_of_tendsto
      ((tendsto_const_nhds.sub (hp t (hEu k ht))).norm.comp (tendsto_add_atTop_nat N)) (c2_ev fun j
      => by dsimp; rw [norm_sub_rev]; exact convexNull_exp_cauchy ha (hEu k ht) (by omega))
     have sg : 1 / ((k : ℝ) + 3) ≤ sin (π * t) := by
      linarith [sin_pi_ge_of_sym (δ := 1 / ((k : ℝ) + 3)) (by positivity) ht.1
       (by linarith [ht.2]), show (0 : ℝ) < 1 / (k + 3) by positivity]
     have u : ‖expPartialSum a N t - e t‖ ≤ a (1 + N) * (k + 3) := by
      rw [add_comm 1 N]; exact tl.trans
       ((c2_vl (c2_nn ha (by omega)) (by positivity) sg).trans_eq (by field_simp))
     exact sq_le_sq' (by linarith [norm_nonneg (expPartialSum a N t - e t)]) u))).trans
   ((setLIntegral_const _ _).trans_le ((mul_le_mul_right ((measure_mono ((hEu k).trans
    Ioo_subset_Ico_self)).trans (by rw [volume_Ico, sub_zero, ENNReal.ofReal_one])) _).trans_eq
    (mul_one _))))
   (by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
     (by simpa using ((c2_ta ha 1).mul_const ((k : ℝ) + 3)).pow 2))
 have hUn : c2_U = ⋃ k, E k := Subset.antisymm (fun t ht => by
  rcases exists_nat_one_div_lt (lt_min ht.1 (sub_pos.mpr ht.2)) with ⟨k, hk⟩
  have l : 1 / ((k : ℝ) + 3) ≤ 1 / (k + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  exact mem_iUnion.mpr ⟨k, by linarith [(lt_min_iff.mp hk).1], by linarith [(lt_min_iff.mp hk).2]⟩)
  (iUnion_subset hEu)
 have hmx F (u : F ⊆ unitIco) := measure_mono_null (sdiff_subset_sdiff_left u) c2_in
 refine ⟨e, ⟨measurableSet_Ioo, Ioo_subset_Ico_self, hm, ⟨E, fun k => ⟨measurableSet_Icc, hEu k, hEt
  k⟩, hUn⟩, fun F h => hmx F h.2.1⟩, ⟨measurableSet_Ioo, Ioo_subset_Ico_self, measurable_const.mul
  (Complex.continuous_re.measurable.comp hm), ⟨E, fun k => ⟨measurableSet_Icc, hEu k,
  ennreal_squeeze (g := fun N => 4 * ∫⁻ t in E k, ENNReal.ofReal (‖expPartialSum a N t - e t‖ ^ 2))
   (fun N => by
      have mf := (continuous_expPartialSum a N).measurable
      rw [← lintegral_const_mul (4 : ENNReal) (by fun_prop)]
      refine lintegral_mono fun t => ?_; dsimp only
      rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
       cosinePartialSum_re_exp]
      have r := Complex.abs_re_le_norm (expPartialSum a N t - e t)
      refine ENNReal.ofReal_le_ofReal ?_; simp only [Complex.sub_re] at r
      linarith only [pow_le_pow_left₀ (abs_nonneg _) r 2,
       sq_abs ((expPartialSum a N t).re - (e t).re)])
     (by simpa using ENNReal.Tendsto.const_mul (hEt k) (.inr ENNReal.ofNat_ne_top))⟩, hUn⟩,
   fun F h => hmx F h.2.1⟩, hp,
  fun t ht => (((Complex.continuous_re.tendsto _).comp (hp t ht)).const_mul 2).congr fun N =>
   (cosinePartialSum_re_exp a N t).symm,
  fun t ht => tendsto_nhds_unique (hp _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) ((hp t
   ht).star.congr fun N => (expPartialSum_one_sub a N t).symm),
  fun t ht N => by simpa [expPartialSum] using convexNull_exp_cauchy ha ht (Nat.zero_le N)⟩
private noncomputable def c2_fK (n : ℕ) (t : ℝ) : ℝ := (sin (((n + 1 : ℕ) : ℝ) * π * t) / sin
 (π * t)) ^ 2
private lemma c2_fh {a : ℕ → ℝ} (ha : c2_K a) {t y : ℝ} (ht : t ∈ c2_U) (hy : Tendsto (fun N =>
 cosinePartialSum
 a N t) atTop (nhds y)) : HasSum (fun n => (a (n + 1) - 2 * a (n + 1 + 1) + a (n + 1 + 2)) * c2_fK
  (n + 1) t) (y + (2 * a 1 - a 2))
 := by
 let p := π * t; have hs : 0 < sin p := c2_sp ht
 let D (k : ℕ) := sin ((2 * k + 1) * p) / sin p
 have hD (k : ℕ) : (∑ j ∈ Finset.Icc 1 k, 2 * cos (2 * π * j * t)) = D k - 1 := by
  induction k with
  | zero => simp [D, hs.ne']
  | succ m ih =>
   rw [c2_ic 1 m (by omega), sum_insert (by simp), ih]; simp only [D]
   rw [eq_sub_iff_add_eq, add_assoc, sub_add_cancel, eq_div_iff hs.ne']
   have e1 := sin_add (2 * (m + 1 : ℕ) * p) p; have e2 := sin_sub (2 * (m + 1 : ℕ) * p) p
   rw [add_mul, div_mul_cancel₀ _ hs.ne',
    show 2 * π * (m + 1 : ℕ) * t = 2 * (m + 1 : ℕ) * p by simp [p]; ring,
    show (2 * ((m + 1 : ℕ) : ℝ) + 1) * p = 2 * (m + 1 : ℕ) * p + p by ring,
    show (2 * (m : ℝ) + 1) * p = 2 * (m + 1 : ℕ) * p - p by push_cast; ring]; linarith
 have hF (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, (D k - 1)) = c2_fK n t - (n + 1 : ℕ) := by
  induction n with
  | zero => simp [c2_fK, p, hs.ne']
  | succ m ih =>
   rw [c2_ic 1 m (by omega), sum_insert (by simp), ih]
   suffices c2_fK (m + 1) t - c2_fK m t = D (m + 1) by push_cast; linarith
   simp only [c2_fK, D, div_pow, ← sub_div]; have sp : sin (π * t) = sin p := rfl
   rw [sp, div_eq_div_iff (pow_ne_zero 2 hs.ne') hs.ne']; let x := ((m + 1 : ℕ) : ℝ) * p
   have c1 : cos (2 * (x + p)) = 1 - 2 * sin (x + p) ^ 2 := by
    linarith [cos_two_mul' (x + p), sin_sq_add_cos_sq (x + p)]
   have c2 : cos (2 * x) = 1 - 2 * sin x ^ 2 := by linarith [cos_two_mul' x, sin_sq_add_cos_sq x]
   have s1 := cos_add ((2 * (m + 1 : ℕ) + 1) * p) p
   have s2 := cos_sub ((2 * (m + 1 : ℕ) + 1) * p) p
   rw [show 2 * (x + p) = (2 * (m + 1 : ℕ) + 1) * p + p by simp [x]; ring] at c1
   rw [show 2 * x = (2 * (m + 1 : ℕ) + 1) * p - p by simp [x]; ring] at c2
   rw [show ((m + 1 + 1 : ℕ) : ℝ) * π * t = x + p by simp [x, p]; ring,
    show ((m + 1 : ℕ) : ℝ) * π * t = x by simp [x, p]; ring,
    show sin (x + p) ^ 2 - sin x ^ 2 = sin ((2 * (m + 1 : ℕ) + 1) * p) * sin p by linarith]; ring
 refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (ha.2.1 (n + 1) (by omega))
  (sq_nonneg _)) _).mpr ?_
 have h1 := squeeze_zero (f := fun m => (a (1 + m) - a (2 + m)) * c2_fK (m + 1) t) (fun m =>
  mul_nonneg (by simpa only [add_comm 1 m, add_comm 2 m] using c2_dn ha (n := m + 1) (by omega))
   (sq_nonneg _)) (fun m => c2_ml
   (by simpa [c2_fK, div_pow] using div_le_div_of_nonneg_right (sin_sq_le_one _) (sq_nonneg _))
   (by simpa only [add_comm 1 m, add_comm 2 m] using c2_dn ha (n := m + 1) (by omega)))
  (by simpa [p] using ((c2_ta ha 1).sub (c2_ta ha 2)).mul_const (sin p ^ 2)⁻¹)
 have h2 := squeeze_zero_norm (f := fun m => a (2 + m) * D (m + 2)) (fun m => by
  have n0 := c2_nn ha (n := 2 + m) (by omega)
  simpa [D, abs_mul, abs_div, abs_of_nonneg n0, abs_of_pos hs] using c2_ml
   (div_le_div_of_nonneg_right (abs_sin_le_one _) hs.le) n0)
  (by simpa using (c2_ta ha 2).mul_const (1 / sin p))
 refine (by
  simpa only [sub_zero] using (((hy.comp (tendsto_add_atTop_nat 2)).add_const
   (2 * a 1 - a 2)).sub h1).sub h2 : Tendsto _ _ _).congr fun m => ?_
 dsimp only [Function.comp_def]; rw [add_comm 1 m, add_comm 2 m]
 have hc : cosinePartialSum a (m + 2) t = ∑ k ∈ Finset.Icc 1 (1 + (m + 1)), a k * (2 * cos (2 *
  π * k * t)) :=
  by unfold cosinePartialSum; rw [show 1 + (m + 1) = m + 2 by omega, mul_sum]; congr 1; ext
     ring
 have io (r : ℕ) : Finset.Ico 1 (1 + r) = Finset.Icc 1 r := by ext; simp; omega
 have tl (q : ℕ) : (∑ n ∈ range q, ((n + 2 : ℕ) : ℝ) * (a (n + 1) - 2 * a (n + 1 + 1) + a (n + 1 +
  2))) = 2 * a 1 - a 2 - a (q + 1) - (q + 1 : ℕ) * (a (q + 1) - a (q + 2)) := by
  induction q with
  | zero => simp; ring
  | succ r ih => rw [sum_range_succ, ih]; push_cast; ring
 rw [hc, abel_sum_Icc, io, show 1 + (m + 1) = m + 2 by omega, hD (m + 2),
  sum_congr rfl fun k _ => by rw [hD k], show m + 1 = 1 + m by omega,
  abel_sum_Icc (fun k => a k - a (k + 1)) (fun k => D k - 1) 1 m, io,
  sum_congr rfl fun k _ => by rw [hF k],
  ← c2_sr (fun k => (a k - a (k + 1) - (a (k + 1) - a (k + 2))) * (c2_fK k t - (k + 1 : ℕ))) m,
  show (∑ n ∈ range m, (a (n + 1) - a (n + 2) - (a (n + 2) - a (n + 3))) * (c2_fK (n + 1) t - (n + 1
   + 1 : ℕ))) = (∑ n ∈ range m, (a (n + 1) - 2 * a (n + 1 + 1) + a (n + 1 + 2)) * c2_fK (n + 1) t) -
    ∑ n ∈ range m, ((n + 2 : ℕ) :
   ℝ) * (a (n + 1) - 2 * a (n + 1 + 1) + a (n + 1 + 2)) by
   rw [← sum_sub_distrib]; refine sum_congr rfl fun n _ => by push_cast; ring,
  tl m, show 1 + m = m + 1 by omega, hF (m + 1)]; simp only [c2_fK]; push_cast; ring
private lemma convexNull_fejer_lower {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {θ y : ℝ} (hθ : θ ∈ Ioo (0
 : ℝ) 1) (hy : Tendsto (fun N => cosinePartialSum a N θ) atTop (nhds y)) {M : ℕ} (hM : 1 ≤ M) (hθM :
 θ ≤ 1 / (4 * (M : ℝ))) : (4 / π ^ 2) * (∑ k ∈ Finset.Icc 1 M, ((k + 1 : ℕ) : ℝ) ^ 2 * (a k -
 2 * a (k + 1) + a (k + 2))) ≤ y + (2 * a 1 - a 2) := by
 have hf := c2_fh ha hθ hy; have hs := c2_sp hθ
 rw [← c2_sr (fun k => ((k + 1 : ℕ) : ℝ) ^ 2 * (a k - 2 * a (k + 1) + a (k + 2))) M, mul_sum]
 refine (sum_le_sum fun n hn => ?_).trans (hf.tsum_eq ▸ hf.summable.sum_le_tsum (range M) fun n _ =>
  mul_nonneg (ha.2.1 _ (by omega)) (sq_nonneg _))
 have h1 : (M : ℝ) * θ ≤ 1 / 4 := by
  linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp hθM]
 have h2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * M := by
  exact_mod_cast (show n + 2 ≤ 2 * M by
  have := mem_range.mp hn; omega)
 have hp0 := mul_pos pi_pos hθ.1
 have hj := mul_le_sin (mul_nonneg (by positivity) hθ.1.le) (by
  nlinarith [pi_pos, c2_mr h2 hθ.1.le] : ((n + 2 : ℕ) : ℝ) * π * θ ≤ π / 2)
 have hn1 : 2 * ((n + 2 : ℕ) : ℝ) * θ ≤ sin (((n + 2 : ℕ) : ℝ) * π * θ) := by
  convert hj using 1; field_simp
 have hd : sin (π * θ) ≤ π * θ := by
  simpa [abs_of_pos hs, abs_of_pos hp0] using abs_sin_le_abs (x := π * θ)
 have hr : 2 / π * (n + 2 : ℕ) ≤ sin (((n + 2 : ℕ) : ℝ) * π * θ) / sin (π * θ) :=
  (show 2 / π * (n + 2 : ℕ) = 2 * (n + 2 : ℕ) * θ / (π * θ) by
   have := hθ.1.ne'; field_simp).trans_le ((div_le_div_of_nonneg_right hn1 hp0.le).trans (c2_vl
    ((mul_nonneg (by positivity) hθ.1.le).trans hn1) hs hd))
 have hq : 4 / π ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2 ≤ c2_fK (n + 1) θ := by
  simpa only [c2_fK, show n + 1 + 1 = n + 2 from rfl, show (2 / π * (n + 2 : ℕ)) ^ 2 =
   4 / π ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2 by ring] using
   sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 / π * (n + 2 : ℕ) by positivity]) hr
 exact (show 4 / π ^ 2 * (((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (a (n + 1) - 2 * a (n + 1 + 1) + a (n +
  1 + 2))) = (a (n + 1) - 2 * a (n + 1 + 1) + a (n + 1 + 2)) * (4 / π ^ 2 * ((n + 2 : ℕ) : ℝ)
   ^ 2) by
   ring).trans_le (c2_ml hq (ha.2.1 (n + 1) (by omega)))
private lemma convexNull_exp_le_partial {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {θ : ℝ} (hθ : 0 < θ)
 (hθ8 : θ ≤ 1 / 8) {M : ℕ} (hM : M = Nat.floor (1 / (4 * θ))) (N : ℕ) : ‖expPartialSum a N θ‖ ≤ 5 *
 ∑ k ∈ Finset.Icc 1 M, a k := by
 have hM2 : 2 ≤ M := hM ▸ Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; norm_num; linarith)
 have hlt := (div_lt_iff₀ (by positivity : 0 < 4 * θ)).mp (hM ▸ Nat.lt_floor_add_one (1 / (4 * θ)))
 have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
 have hs : 1 / (4 * (M : ℝ)) ≤ sin (π * θ) := (by
   rw [div_le_iff₀ (by linarith)]; nlinarith :
   1 / (4 * (M : ℝ)) ≤ 2 * θ).trans (sin_pi_ge_of_sym hθ le_rfl (by linarith))
 have ht : (M : ℝ) * a (M + 1) ≤ ∑ k ∈ Finset.Icc 1 M, a k := by
  linarith [cesaroExcess_sum_eq a M, c2_cn ha M]
 have h0 : 0 ≤ ∑ k ∈ Finset.Icc 1 M, a k := (mul_nonneg (Nat.cast_nonneg _) (c2_nn ha (by
  omega))).trans ht
 by_cases h : N ≤ M
 · exact ((c2_es ha θ N).trans (sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) fun _
    k _ => c2_nn ha (c2_mi k).1)).trans (by linarith)
 · have hc : ‖expPartialSum a N θ - expPartialSum a M θ‖ ≤ 4 * (M * a (M + 1)) :=
    (convexNull_exp_cauchy ha ⟨hθ, by
   linarith⟩ (by omega : M ≤ N)).trans ((c2_vl (c2_nn ha (by omega)) (one_div_pos.mpr (by linarith))
   hs).trans_eq (by field_simp))
   have : ‖expPartialSum a N θ‖ ≤ ‖expPartialSum a M θ‖ + ‖expPartialSum a N θ - expPartialSum a M
    θ‖ := by
    simpa using norm_add_le (expPartialSum a M θ) (expPartialSum a N θ - expPartialSum a M θ)
   linarith [c2_es ha θ M]
private lemma c2_eb {a : ℕ → ℝ} (ha : c2_K a) (hs : Summable fun n => a (n + 1)) (t : ℝ) (N : ℕ) :
 ‖expPartialSum a N t‖ ≤ ∑' n, a (n + 1) := (c2_es ha t N).trans (c2_sr a N ▸ hs.sum_le_tsum _ fun _
  _ =>
 c2_nn ha (by omega))
private lemma c2_cb {a : ℕ → ℝ} (ha : c2_K a) {K B : ℝ} (hK0 : 0 ≤ K) (hK : ∀ M : ℕ, 1 ≤ M → (M : ℝ)
 * a (M + 1) ≤ K * (1 + cesaroExcess a M)) (hB : ∀ M : ℕ, 1 ≤ M → cesaroExcess a M ≤ B) : Summable
  fun n => a (n +
 1) := summable_of_sum_range_le (c := max B 0 + K * (1 + max B 0)) (fun _ => c2_nn ha (by omega))
 fun N => by
   rcases eq_zero_or_pos N with rfl | (h : 1 ≤ N)
   · simp only [Finset.range_zero, sum_empty]; positivity
   · rw [c2_sr, cesaroExcess_sum_eq]
     have b : cesaroExcess a N ≤ max B 0 := (hB N h).trans (le_max_left _ _)
     nlinarith [hK N h, le_max_right B 0]
private lemma c2_3w {a : ℕ → ℝ} (ha : c2_K a) {e : ℝ → ℂ} (hs : ∀ t ∈ c2_U, e (1 - t) = star (e t))
 (hb : ∀ t ∈ c2_U, ∀ N, ‖expPartialSum a N t‖ ≤ a 1 / sin (π * t)) {d C : ℝ} {g : ℂ → ℝ} (hd :
  0 < d)
 (hg : ∀ z, 0 ≤ g z) (hgs : ∀ t, e (1 - t) = star (e t) → g (e (1 - t)) = g (e t)) (hC : a 1 / (2 *
 d) ≤ C) (hn : ∀ t, 0 < t → t ≤ d → ∀ N, ‖expPartialSum a N t‖ ≤ C * (1 + g (e t))) {t : ℝ} (ht : t
  ∈ c2_U)
 (N : ℕ) : ‖expPartialSum a N t‖ ≤ C * (1 + g (e t)) := by
 by_cases h1 : t ≤ d
 · exact hn t ht.1 h1 N
 by_cases h2 : 1 - t ≤ d
 · rw [← norm_star, ← expPartialSum_one_sub, ← hgs t (hs t ht)]
   exact hn _ (by linarith [ht.2]) h2 N
 · have a1 := c2_nn ha le_rfl
   exact ((hb t ht N).trans (c2_vl a1 (by positivity) (sin_pi_ge_of_sym hd (le_of_not_ge h1)
    (le_of_not_ge h2)))).trans (hC.trans (le_mul_of_one_le_right ((div_nonneg a1 (by
    positivity)).trans hC) (by linarith [hg (e t)])))
private lemma c2_kc {a : ℕ → ℝ} (ha : c2_K a) : IsClosed (operatorKernel a) ∧ IsClosed
 (sepOperatorKernel a) := by
 rcases convexNull_hasSymbols ha with ⟨e, hsp, hcs, _, hpC, hsy, hbd⟩
 suffices ∃ C ≥ 0, ∀ t ∈ c2_U, (e t).re = 0 → ∀ N, ‖expPartialSum a N t‖ ≤ C by
  rcases this with ⟨C, hC0, hC⟩
  refine ⟨(operatorKernel_isClosed_iff a _ _ hcs).mpr ⟨2 * C, by linarith,
   (ae_restrict_mem (measurableSet_Ioo.inter (measurableSet_eq_fun hcs.2.2.1
    measurable_const))).mono fun t ⟨ht, h0⟩ => iSup_le fun N => (c2_ri (by linarith)).mpr ?_⟩,
   ((sep_and_oneSided_isClosed_iff a).2 _ _ hsp).2.2.1.mpr ⟨C, hC0, (ae_restrict_mem
    (measurableSet_Ioo.inter (measurableSet_eq_fun (Complex.continuous_re.measurable.comp hsp.2.2.1)
    measurable_const))).mono fun t ⟨ht, h0⟩ => iSup_le fun N => (c2_ri hC0).mpr (hC t ht h0 N)⟩⟩
  linarith [c2_ce a N t, hC t ht (by linarith [show 2 * (e t).re = 0 from h0]) N]
 by_cases hl : Summable fun n => a (n + 1)
 · exact ⟨∑' n, a (n + 1), tsum_nonneg fun _ => c2_nn ha (by omega), fun t _ _ => c2_eb ha hl t⟩
 · have hu (R : ℝ) : ∃ M : ℕ, 1 ≤ M ∧ R ≤ ∑ k ∈ Finset.Icc 1 M, ((k + 1 : ℕ) : ℝ) ^ 2 * (a k - 2 * a
    (k + 1) + a (k + 2)) := by
    by_contra hn; let B := max R 0; have hB0 : 0 ≤ B := le_max_right _ _
    have hB (M : ℕ) (hM : 1 ≤ M) : (∑ k ∈ Finset.Icc 1 M, ((k + 1 : ℕ) : ℝ) ^ 2 * (a k - 2 * a (k +
     1) + a (k + 2))) ≤ B := (le_of_not_ge fun g => hn ⟨M, hM, g⟩).trans (le_max_left _ _)
    have hd (m : ℕ) (hm : 1 ≤ m) : ((m + 1 : ℕ) : ℝ) ^ 2 * (a m - a (m + 1)) ≤ B :=
     le_of_tendsto (f := fun r => ((m + 1 : ℕ) : ℝ) ^ 2 *
     (a m - a (m + 1) - (a (m + r) - a (m + 1 + r))))
     (by simpa using (tendsto_const_nhds.sub ((c2_ta ha m).sub (c2_ta ha (m + 1)))).const_mul _)
     (c2_ev fun r => by
       rw [show m + 1 + r = m + r + 1 by omega, ← c2_d2, mul_sum]
       exact ((sum_le_sum fun k hk => c2_mr (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (c2_mo hk).1 1) 2)
        (ha.2.1 k (hm.trans (c2_mo hk).1))).trans (sum_le_sum_of_subset_of_nonneg
        (fun _ k => Finset.mem_Icc.mpr ⟨hm.trans (c2_mo k).1,
        (c2_mo k).2.le⟩) fun _ k _ => mul_nonneg (sq_nonneg _)
        (ha.2.1 _ (c2_mi k).1))).trans (hB (m + r) (by omega)))
    refine hl (c2_cb ha (K := B) (B := B + a 1) hB0 (fun M hM => ?_) fun M hM => ?_)
    · refine ((mul_le_mul (by push_cast; linarith) (show a (M + 1) ≤ B / (M + 1 : ℕ) from
       le_of_tendsto (by simpa using tendsto_const_nhds.sub (c2_ta ha (M + 1))) (c2_ev fun r => by
        rw [← c2_dt]
        refine (sum_le_sum (g := fun k : ℕ => B * (1 / (k : ℝ) - 1 / (k + 1 : ℕ))) fun k hk =>
         ?_).trans (by
          have h0 : (0 : ℝ) ≤ 1 / (M + 1 + r : ℕ) := by positivity
          rw [← mul_sum, ← mul_one_div]
          exact c2_ml (by linarith only [inv_diff_telescope (M + 1) r, h0]) hB0)
        have k1 : 1 ≤ k := by linarith [(c2_mo hk).1]
        have kp : (k : ℝ) ≠ 0 := by positivity
        exact ((le_div_iff₀ (by positivity)).mpr (by linarith [hd k k1])).trans
         ((c2_vl hB0 (by positivity) (by
          push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) * (k + 1 : ℕ) ≤
          ((k + 1 : ℕ) : ℝ) ^ 2)).trans_eq (by field_simp; push_cast; ring))))
       (c2_nn ha (by omega)) (by positivity)).trans_eq (mul_div_cancel₀ B (by positivity))).trans
       (le_mul_of_one_le_right hB0 (by linarith [c2_cn ha M]))
    · have := (c2_mr (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ M + 2)
       : ((M + 1 : ℕ) : ℝ) ≤ (M + 2 : ℕ)) 2) (c2_dn ha (n := M + 1) (by omega))).trans
       (hd (M + 1) (by omega))
      linarith [sq_diff2_identity a hM, hB M hM, c2_nn ha le_rfl, c2_dn ha le_rfl,
       convexNull_le ha le_rfl (show 1 ≤ M + 1 by omega)]
   rcases hu (π ^ 2 / 4 * (2 * a 1 + 1)) with ⟨M, hM, hMg⟩
   have hp t (ht : t ∈ c2_U) (hl : t ≤ 1 / (4 * (M : ℝ))) : 0 < (e t).re := by
    have := c2_ml hMg (by positivity : (0 : ℝ) ≤ 4 / π ^ 2)
    rw [← mul_assoc, div_mul_div_cancel₀ (pow_ne_zero 2 pi_pos.ne'), div_self (by norm_num),
     one_mul] at this
    linarith [convexNull_fejer_lower ha ht (hpC t ht) hM hl, c2_nn ha (n := 2) (by omega)]
   refine ⟨2 * M * a 1, mul_nonneg (by positivity) (c2_nn ha le_rfl), fun t ht h0 N => ?_⟩
   have sg := sin_pi_ge_of_sym (δ := 1 / (4 * (M : ℝ))) (by positivity) (le_of_not_ge fun l => (hp t
    ht l).ne' h0) (le_of_not_ge fun l => (hp _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ l).ne' (by
    simp [hsy t ht, h0]))
   exact (hbd t ht N).trans ((c2_vl (c2_nn ha le_rfl) (by positivity) sg).trans_eq (by
     have : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
     field_simp; ring))
end
section
open MeasureTheory Filter Set Finset Real
private lemma c2_sc {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {e : ℝ → ℂ}
 (hcs : HasLocalL2Symbol a (Ioo 0 1) fun θ => 2 * (e θ).re)
 (hpC : ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (fun N => cosinePartialSum a N θ) atTop (nhds (2 * (e θ).re)))
 (hc : IsClosed (operatorGraph a)) : HasBoundedCesaroRatio a := by
 have ha1 := c2_nn ha le_rfl; have ha2 := c2_nn ha (n := 2) (by omega)
 rcases (operatorGraph_isClosed_iff a _ _ hcs).mp hc with ⟨C, hC0, hC⟩
 refine ⟨C * (145 + 10 * a 1), by positivity, fun M hM => ?_⟩
 let J := Ioo (1 / (16 * (M : ℝ))) (1 / (8 * (M : ℝ)))
 have h1M : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; have hMp : (0 : ℝ) < M := by linarith
 have hJu : J ⊆ Ioo 0 1 := fun _ h => ⟨lt_trans (by positivity) h.1,
  h.2.trans_le (by rw [div_le_one (by positivity)]; linarith)⟩
 have hJp : 0 < volume J := by rw [volume_Ioo, ENNReal.ofReal_pos]; field_simp; linarith
 have : NeBot (ae (volume.restrict J)) := ae_neBot.mpr fun z => hJp.ne'
  (by simpa using congrArg (· Set.univ) z)
 rcases ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae_restrict_of_subset hJu
  hC)).exists with ⟨t, htJ, htb⟩
 have ht := hJu htJ
 have hSM : |cosinePartialSum a M t| ≤ C * (1 + |2 * (e t).re|) := (c2_ri (by positivity)).mp
  (iSup_le_iff.mp htb M)
 have hlo : (M : ℝ) * a (M + 1) ≤ cosinePartialSum a M t := by
  rw [show (M : ℝ) * a (M + 1) = ∑ _k ∈ Finset.Icc 1 M, a (M + 1) by simp, cosinePartialSum,
   mul_sum]
  refine sum_le_sum fun k hk => ?_
  have kM : (k : ℝ) ≤ M := by exact_mod_cast (c2_mi hk).2
  have : (1 / 2 : ℝ) ≤ cos (2 * π * k * t) := by
   rw [← cos_pi_div_three]; exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity)
    ht.1.le) (by linarith [pi_pos]) (by
     nlinarith only [pi_pos, c2_mr kM ht.1.le,
      (lt_div_iff₀ (by linarith : (0 : ℝ) < 8 * M)).mp htJ.2])
  have ak := convexNull_le ha (c2_mi hk).1 (Nat.le_succ_of_le (c2_mi hk).2)
  nlinarith only [this, ak, c2_nn ha (n := M + 1) (by omega)]
 have hf := c2_fh ha ht (hpC t ht)
 have h8 : 1 / (8 * (M : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
 have hs1 : 1 / (8 * (M : ℝ)) ≤ sin (π * t) := (show 1 / (8 * (M : ℝ)) = 2 *
  (1 / (16 * (M : ℝ))) by ring).trans_le (sin_pi_ge_of_sym (by positivity) htJ.1.le
  (by linarith [htJ.1, htJ.2, h8]))
 have hs2 : 2 * t ≤ sin (π * t) := sin_pi_ge_of_sym ht.1 le_rfl (by linarith [htJ.2, h8])
 have hhd : (∑ n ∈ range M, (a (n + 1) - 2 * a (n + 1 + 1) + a (n + 1 + 2)) * c2_fK (n + 1) t) ≤ 8
  * a 1 + 8 * cesaroExcess a M :=
  (show (∑ n ∈ range M, _) ≤ 4 * ∑ k ∈ Finset.Icc 1 M, ((k + 1 : ℕ) : ℝ) ^ 2 *
   (a k - 2 * a (k + 1) + a (k + 2)) by
   rw [mul_sum, ← c2_sr (fun k => 4 * (((k + 1 : ℕ) : ℝ) ^ 2 * (a k - 2 * a (k + 1) + a (k + 2))))]
   refine sum_le_sum fun n _ => ?_
   have ht0 : 0 < t := ht.1; have ap : 0 < ((n + 2 : ℕ) : ℝ) * π * t := by positivity
   have r : |sin (((n + 2 : ℕ) : ℝ) * π * t) / sin (π * t)| ≤ 2 * (n + 2 : ℕ) := by
    rw [abs_div, abs_of_pos (c2_sp ht)]
    exact (div_le_div₀ ap.le (by
     simpa only [abs_of_pos ap] using abs_sin_le_abs
      (x := ((n + 2 : ℕ) : ℝ) * π * t)) (by positivity) hs2).trans
     ((show _ = π / 2 * (n + 2 : ℕ) by field_simp).trans_le
      (c2_mr (by linarith [pi_lt_four_aux]) (by positivity)))
   linarith [c2_ml (show c2_fK (n + 1) t ≤ 4 * ((n + 2 : ℕ) : ℝ) ^ 2 by
    simpa only [c2_fK, show n + 1 + 1 = n + 2 from rfl, sq_abs, mul_pow,
     show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) r 2)
    (ha.2.1 (n + 1) (by omega))]).trans
  (by
   linarith [sq_diff2_identity a hM, c2_nn ha (n := M + 1) (by omega),
   mul_nonneg (sq_nonneg ((M + 1 : ℕ) : ℝ)) (c2_dn ha (n := M + 1) (by omega))])
 have htl : (∑' j, (a (j + M + 1) - 2 * a (j + M + 1 + 1) + a (j + M + 1 + 2)) * c2_fK (j + M + 1)
  t) ≤ 128 * cesaroExcess a M :=
  ((summable_nat_add_iff M).mpr hf.summable).tsum_le_of_sum_range_le fun K => by
   have b1 : (∑ j ∈ range K, (a (j + M + 1) - 2 * a (j + M + 1 + 1) + a (j + M + 1 + 2)) * c2_fK (j
    + M + 1) t) ≤
    (∑ j ∈ Finset.Ico (M + 1) (M + 1 + K), (a j - 2 * a (j + 1) + a (j + 2))) * (64 * (M : ℝ) ^ 2)
     := by
    rw [sum_Ico_eq_sum_range, add_tsub_cancel_left, sum_mul]; refine sum_le_sum fun j _ => ?_
    have r : |sin (((j + M + 2 : ℕ) : ℝ) * π * t) / sin (π * t)| ≤ 8 * M := by
     rw [abs_div, abs_of_pos (c2_sp ht)]
     simpa using div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity) hs1
    rw [show M + 1 + j = j + M + 1 by omega]
    exact c2_ml (by
     simpa only [c2_fK, show j + M + 1 + 1 = j + M + 2 by omega, sq_abs, mul_pow,
     show (8 : ℝ) ^ 2 = 64 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) r 2)
     (ha.2.1 (j + M + 1) (by omega))
   rw [c2_d2] at b1
   have b2 : (M : ℝ) ^ 2 * (a (M + 1) - a (M + 2)) ≤ 2 * cesaroExcess a M := (c2_mr (c2_ks M)
    (c2_dn ha (by omega))).trans (by
     rw [mul_assoc, sum_mul, c2_cw]; exact c2_ml (sum_le_sum fun k hk =>
     c2_ml (c2_dl ha (c2_mi hk).1 (by linarith [(c2_mi hk).2])) (Nat.cast_nonneg _)) zero_le_two)
   linarith [c2_ml (c2_dn ha (n := M + 1 + K) (by omega)) (sq_nonneg (M : ℝ))]
 have hsp2 := (hf.summable.sum_add_tsum_nat_add M).symm; rw [hf.tsum_eq] at hsp2
 have hnn : 0 ≤ 2 * (e t).re + (2 * a 1 - a 2) := hf.tsum_eq ▸ tsum_nonneg fun _ => mul_nonneg
  (ha.2.1 _ (by omega)) (sq_nonneg _)
 have hu : |2 * (e t).re| ≤ 10 * a 1 + 144 * cesaroExcess a M := abs_le.mpr
  ⟨by linarith [c2_cn ha M, ha.1 1 le_rfl], by linarith [c2_cn ha M, ha.1 1 le_rfl]⟩
 exact (hlo.trans ((le_abs_self _).trans hSM)).trans
  (mul_assoc C _ _ ▸ c2_ml (by nlinarith only [hu, c2_cn ha M, c2_nn ha le_rfl]) hC0)
private lemma c2_cS {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {e : ℝ → ℂ}
 (hsp : HasSepLocalL2Symbol a (Ioo 0 1) e)
 (hpC : ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (fun N => cosinePartialSum a N θ) atTop (nhds (2 * (e θ).re)))
 (hsy : ∀ θ ∈ Ioo (0 : ℝ) 1, e (1 - θ) = star (e θ))
 (hbd : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ N, ‖expPartialSum a N θ‖ ≤ a 1 / sin (π * θ)) :
 HasBoundedCesaroRatio a → IsClosed (sepOperatorGraph a) := by
 have hsA := (sep_and_oneSided_isClosed_iff a).2 _ _ hsp
 have ha1 := c2_nn ha le_rfl; have ha2 := c2_nn ha (n := 2) (by omega)
 have hgt (hb : ¬∃ B, ∀ M : ℕ, 1 ≤ M → cesaroExcess a M ≤ B) : ∃ m : ℕ, 1 ≤ m ∧ 1 < cesaroExcess a m
  :=
  by_contra fun n => hb ⟨1, fun M hM => not_lt.mp fun g => n ⟨M, hM, g⟩⟩
 rintro ⟨K, hK0, hK⟩
 by_cases hb : ∃ B, ∀ M : ℕ, 1 ≤ M → cesaroExcess a M ≤ B
 · rcases hb with ⟨B, hB⟩; have hl := c2_cb ha hK0 hK hB
   have h0 : 0 ≤ ∑' n, a (n + 1) := tsum_nonneg fun _ => c2_nn ha (by omega)
   exact hsA.2.1.mpr ⟨_, h0, c2_ev fun t => iSup_le fun N => (c2_ri (by positivity)).mpr ((c2_eb ha
    hl t N).trans (le_mul_of_one_le_right h0 (by linarith [abs_nonneg (2 * (e t).re)])))⟩
 · rcases hgt hb with ⟨M1, hM1, hD1⟩
   let K1 := max (2 * K) 1
   have hK1 (M : ℕ) (h : M1 ≤ M) : (M : ℝ) * a (M + 1) ≤ K1 * cesaroExcess a M :=
    (hK M (by omega)).trans (by
     nlinarith only [hK0, hD1.le.trans (c2_cmo ha h), le_max_left (2 * K) 1])
   let Q := Nat.ceil (4 * K1) + 2
   have hQ6 : 6 ≤ Q := by
    have : 4 ≤ Nat.ceil (4 * K1) := by
     exact_mod_cast (show ((4 : ℕ) : ℝ) ≤ 4 * K1 by
     push_cast; linarith [le_max_right (2 * K) 1]).trans (Nat.le_ceil _)
    omega
   let M2 := Q * M1 + 2; have hM2 : 8 ≤ M2 := by change 8 ≤ Q * M1 + 2; nlinarith only [hQ6, hM1]
   let d : ℝ := 1 / (4 * M2)
   have hd8 : d ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 8 ≤ 4 * M2 by omega))
   have hnr t (ht : 0 < t) (htd : t ≤ d) N : ‖expPartialSum a N t‖ ≤ 20 * (1 + 2 * Q * K1) * (1 + 2
    * a 1) * (1 + |2 * (e t).re|) := by
    have htI : t ∈ c2_U := ⟨ht, by linarith⟩; let M := Nat.floor (1 / (4 * t))
    have hMg : M2 ≤ M := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
     (by have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M2)).mp htd; linarith))
    have htM : t ≤ 1 / (4 * (M : ℝ)) := (le_div_iff₀ (by
     exact_mod_cast (show 0 < 4 * M by omega))).mpr (by
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * t)).mp
       (Nat.floor_le (by positivity : 0 ≤ 1 / (4 * t)))])
    let L := M / Q
    have hLM1 : M1 ≤ L := (Nat.le_div_iff_mul_le (by omega)).mpr
     (by have : Q * M1 + 2 ≤ M := hMg; linarith only [this])
    have hL1 : 1 ≤ L := by omega
    have hQL : Q * L ≤ M := mul_comm Q L ▸ Nat.div_mul_le_self M Q
    have hLM0 : L ≤ M := (Nat.le_mul_of_pos_left L (by omega)).trans hQL
    have hMu : M ≤ 2 * Q * L := by
     nlinarith only [hL1, show Q * L + M % Q = M from Nat.div_add_mod M Q,
      Nat.mod_lt M (by omega : 0 < Q)]
    have hQ1 : 4 * K1 ≤ (Q - 1 : ℕ) := by
     rw [show Q - 1 = Nat.ceil (4 * K1) + 1 by omega]; push_cast; linarith [Nat.le_ceil (4 * K1)]
    have hrm : ((L + 1 : ℕ) : ℝ) ^ 2 * (a (M + 1) - a (M + 2)) ≤ cesaroExcess a L := by
     have tl : ((M - L : ℕ) : ℝ) * (a (M + 1) - a (M + 2)) ≤ a (L + 1) := by
      have := (c2_gl ha (p := L + 1) (q := M + 1) (by omega) (by omega)).1
      rw [Nat.succ_sub_succ] at this; linarith [c2_nn ha (n := M + 1) (by omega)]
     have hML : ((Q - 1 : ℕ) : ℝ) * L ≤ (M - L : ℕ) := by
      exact_mod_cast (show (Q - 1) * L ≤ M - L by rw [Nat.sub_one_mul]; omega)
     have hL2 : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by
      exact_mod_cast (show (L + 1) ^ 2 ≤ 4 * L ^ 2 by nlinarith only [hL1])
     have d0 := c2_dn ha (n := M + 1) (by omega)
     refine le_of_mul_le_mul_left (a := ((Q - 1 : ℕ) : ℝ)) ?_
      (by exact_mod_cast (show 0 < Q - 1 by omega))
     have u1 := c2_ml (c2_mr hL2 d0) (Nat.cast_nonneg (Q - 1))
     have u2 := c2_ml (c2_mr hML d0) (Nat.cast_nonneg L); have u3 := c2_ml tl (Nat.cast_nonneg L)
     linarith [hK1 L hLM1, c2_mr hQ1 (c2_cn ha L)]
    have hWg : cesaroExcess a L ≤ ∑ k ∈ Finset.Icc 1 M, ((k + 1 : ℕ) : ℝ) ^ 2 *
     (a k - 2 * a (k + 1) + a (k + 2)) := by
     rw [c2_iu _ (by omega : L ≤ M)]
     have d2 := c2_d2 a (L + 1) (M - L); rw [show L + 1 + (M - L) = M + 1 by omega] at d2
     have : ((L + 1 : ℕ) : ℝ) ^ 2 * (a (L + 1) - a (L + 2) - (a (M + 1) - a (M + 2))) ≤
      ∑ k ∈ Finset.Icc (L + 1) M, ((k + 1 : ℕ) : ℝ) ^ 2 * (a k - 2 * a (k + 1) + a (k + 2)) := by
      rw [← d2, mul_sum, show Finset.Ico (L + 1) (M + 1) = Finset.Icc (L + 1) M by ext; simp]
      exact sum_le_sum fun k hk => c2_mr (pow_le_pow_left₀ (by positivity)
       (by exact_mod_cast (by have := (c2_mi hk).1; omega : L + 1 ≤ k + 1)) 2)
       (ha.2.1 k (by linarith [(c2_mi hk).1]))
     linarith [sq_diff2_identity a hL1, convexNull_le ha le_rfl (show 1 ≤ L + 1 by omega),
      c2_dn ha le_rfl]
    have hsL : 1 / 4 * cesaroExcess a L ≤ |2 * (e t).re| + 2 * a 1 := by
     linarith [convexNull_fejer_lower ha htI (hpC t htI) (by omega) htM, mul_le_mul c2_p4 hWg
      (c2_cn ha L) (by positivity), le_abs_self (2 * (e t).re)]
    have hFM : (∑ k ∈ Finset.Icc 1 M, a k) ≤ (1 + 2 * Q * K1) * cesaroExcess a L := by
     rw [c2_iu _ (by omega : L ≤ M), cesaroExcess_sum_eq]
     linarith [(sum_le_sum (s := Finset.Icc (L + 1) M) (g := fun _ => a (L + 1)) fun k hk =>
      convexNull_le ha (by omega) (c2_mi hk).1).trans_eq (by simp : _ = ↑(M - L) * a (L + 1)),
      c2_mr (show (L : ℝ) + (M - L : ℕ) ≤ 2 * Q * L by exact_mod_cast (by omega : _ ≤ 2 * Q * L))
       (c2_nn ha (n := L + 1) (by omega)),
      c2_ml (hK1 L hLM1) (by positivity : (0 : ℝ) ≤ 2 * Q)]
    have hP : 0 ≤ 20 * (1 + 2 * (Q : ℝ) * K1) := by positivity
    have u1 := c2_ml hsL hP
    have u2 : |2 * (e t).re| + 2 * a 1 ≤ (1 + 2 * a 1) * (1 + |2 * (e t).re|) := by
     nlinarith only [c2_nn ha le_rfl, abs_nonneg (2 * (e t).re)]
    linarith [convexNull_exp_le_partial ha ht (htd.trans hd8) (M := M) rfl N, c2_ml u2 hP]
   let C := max (20 * (1 + 2 * Q * K1) * (1 + 2 * a 1)) (a 1 / (2 * d))
   have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
   refine hsA.2.1.mpr ⟨C, hC0, (ae_restrict_mem measurableSet_Ioo).mono fun t ht => iSup_le fun N
    => (c2_ri (by positivity)).mpr ?_⟩
   exact c2_3w (g := fun z => |2 * z.re|) ha hsy hbd (by positivity) (fun _ => abs_nonneg _)
    (fun t h => by simp [h]) (le_max_right _ _) (fun t a b N => (hnr t a b N).trans
     (c2_mr (le_max_left _ _) (by positivity))) ht N
end

/-- Complete Karamata-Cesaro classification of closedness for every convex nonincreasing null
sequence `a`: both `operatorDomain a` and `sepOperatorDomain a` are dense in `L^2(R)`, both
`operatorKernel a` and `sepOperatorKernel a` are unconditionally closed in `L^2(R)`, and
`IsClosed (operatorGraph a)` is equivalent to `IsClosed (sepOperatorGraph a)`, to the uniform
Cesaro-ratio condition `HasBoundedCesaroRatio a`, and to
`Summable (fun n => a (n + 1)) or HasSubunitTailRatio a`. -/
theorem convexNullSeq_closed_iff (a : ℕ → ℝ) (ha : IsConvexNullSeq a) :
    Dense (operatorDomain a) ∧ Dense (sepOperatorDomain a) ∧
      IsClosed (operatorKernel a) ∧ IsClosed (sepOperatorKernel a) ∧
      (IsClosed (operatorGraph a) ↔ IsClosed (sepOperatorGraph a)) ∧
      (IsClosed (operatorGraph a) ↔ HasBoundedCesaroRatio a) ∧
      (HasBoundedCesaroRatio a ↔
        Summable (fun n : ℕ => a (n + 1)) ∨ HasSubunitTailRatio a) := by
 open MeasureTheory Filter Set Finset Real in
 rcases convexNull_hasSymbols ha with ⟨e, hsp, hcs, _, hpC, hsy, hbd⟩
 have hsA := (sep_and_oneSided_isClosed_iff a).2 _ _ hsp
 have hkr := c2_kc ha
 have hsS (hc : IsClosed (sepOperatorGraph a)) : IsClosed (operatorGraph a) := by
  rcases hsA.2.1.mp hc with ⟨C, hC0, hC⟩
  refine (operatorGraph_isClosed_iff a _ _ hcs).mpr ⟨2 * C, by linarith, hC.mono fun t ht =>
   iSup_le fun N => (c2_ri (by positivity)).mpr ?_⟩
  linarith [c2_ce a N t, (c2_ri (by positivity)).mp (iSup_le_iff.mp ht N)]
 have hSC := c2_sc ha hcs hpC
 have hCs := c2_cS ha hsp hpC hsy hbd
 have ha1 := c2_nn ha le_rfl
 have hgt (hb : ¬∃ B, ∀ M : ℕ, 1 ≤ M → cesaroExcess a M ≤ B) :
  ∃ m : ℕ, 1 ≤ m ∧ 1 < cesaroExcess a m :=
  by_contra fun n => hb ⟨1, fun M hM => not_lt.mp fun g => n ⟨M, hM, g⟩⟩
 refine ⟨((localL2Symbol_and_density a).2.2.1 _ _ hcs).2.2.mpr c2_in, hsA.1.mpr c2_in, hkr.1, hkr.2,
  ⟨fun h => hCs (hSC h), hsS⟩, ⟨hSC, fun h => hsS (hCs h)⟩, ⟨?_, ?_⟩⟩
 · rintro ⟨K, hK0, hK⟩
   by_cases hb : ∃ B, ∀ M : ℕ, 1 ≤ M → cesaroExcess a M ≤ B
   · rcases hb with ⟨B, hB⟩; exact .inl (c2_cb ha hK0 hK hB)
   · rcases hgt hb with ⟨m, _, hd⟩
     refine .inr ⟨2 * K / (2 * K + 1), (div_lt_one (by positivity)).mpr (by linarith), m, fun M hM
      => ?_⟩
     have := hd.le.trans (c2_cmo ha hM)
     rw [cesaroExcess_sum_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
     nlinarith only [this, hK0, hK M (by omega), c2_nn ha (n := M + 1) (by omega)]
 · rintro (hl | ⟨r, hr, m, hm⟩)
   · have h0 : 0 ≤ ∑' n, a (n + 1) := tsum_nonneg fun _ => c2_nn ha (by omega)
     refine ⟨_, h0, fun M _ => ?_⟩
     have h := hl.sum_le_tsum (range M) fun _ _ => c2_nn ha (by omega)
     rw [c2_sr, cesaroExcess_sum_eq] at h
     exact (by linarith [c2_cn ha M] : (M : ℝ) * a (M + 1) ≤ _).trans (le_mul_of_one_le_right h0 (by
      linarith [c2_cn ha M]))
   · let q := max r 0; have hq : 0 < 1 - q := by simp [q, hr]
     let K := max (q / (1 - q)) (m * a 1); have hK0 : 0 ≤ K := le_trans (by positivity)
      (le_max_right _ _)
     refine ⟨K, hK0, fun M hM => ?_⟩
     by_cases hg : m ≤ M
     · have h1 : (M : ℝ) * a (M + 1) ≤ q * (cesaroExcess a M + M * a (M + 1)) := cesaroExcess_sum_eq
        a M ▸ (hm M hg).trans (c2_mr (le_max_left _ _) (sum_nonneg fun _ k => c2_nn ha (c2_mi k).1))
       exact ((show (M : ℝ) * a (M + 1) ≤ q / (1 - q) * (1 + cesaroExcess a M) by
        rw [div_mul_eq_mul_div, le_div_iff₀ hq];
         nlinarith only [h1, le_max_right r 0, c2_cn ha M]).trans
        (c2_mr (le_max_left _ _) (by linarith [c2_cn ha M])))
     · exact ((mul_le_mul (by exact_mod_cast (by omega : M ≤ m)) (convexNull_le ha le_rfl
        (by omega)) (c2_nn ha (by omega)) (by positivity)).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right hK0 (by linarith [c2_cn ha M]))
section
open MeasureTheory Filter Set Finset Real
private lemma c2_tB {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {θ Y : ℝ} (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8)
 (hp : 0 < π * θ) (hs : 0 < sin (π * θ)) (hsl : sin (π * θ) ≤ π * θ) {D : ℕ → ℝ}
 (hD : ∀ k : ℕ, D k = (cos (π * θ) - cos ((2 * k + 1) * (π * θ))) / (2 * sin (π * θ)))
 (hsL : ∀ S : Finset ℕ, (∀ k ∈ S, 1 ≤ k) → (∑ k ∈ S, (a k - a (k + 1)) * (D k + 1)) ≤ Y)
 {M : ℕ} (hM2 : 2 ≤ M) (hMl : (M : ℝ) * θ ≤ 1 / 4) (hMg : 1 / 6 < (M : ℝ) * θ) :
 (M : ℝ) * a (10 * M) ≤ 28 * Y := by
 let p := π * θ
 let kr (r : ℕ) := Nat.floor ((2 * (r + 1 : ℕ) + 3 / 4) / (2 * θ))
 have kl (r : ℕ) : (kr r : ℝ) * (2 * θ) ≤ 2 * (r + 1 : ℕ) + 3 / 4 := (le_div_iff₀ (by
  positivity)).mp (Nat.floor_le (by positivity))
 have kg (r : ℕ) : 2 * (r + 1 : ℕ) + 3 / 4 < (kr r + 1) * (2 * θ) := (div_lt_iff₀ (by
  positivity)).mp (Nat.lt_floor_add_one _)
 have kdj (r : ℕ) : kr r + M < kr (r + 1) := by
  suffices ((kr r + M : ℕ) : ℝ) < kr (r + 1) by exact_mod_cast this
  exact lt_of_mul_lt_mul_right (a := 2 * θ)
   (by have a := kl r; have b := kg (r + 1); push_cast at a b ⊢; linarith) (by positivity)
 have kmo : StrictMono kr := strictMono_nat_of_lt_succ fun r => (Nat.le_add_right _ _).trans_lt
  (kdj r)
 have kgp (r : ℕ) : kr (r + 1) - kr r ≤ 7 * M := Nat.le_of_lt_succ (by
  have : ((kr (r + 1) - kr r : ℕ) : ℝ) < 7 * M + 1 := by
   rw [Nat.cast_sub (kmo (Nat.lt_succ_self r)).le]
   exact lt_of_mul_lt_mul_right (a := 2 * θ)
    (by have a := kl (r + 1); have b := kg r; push_cast at a b ⊢; linarith) (by positivity)
  exact_mod_cast this)
 have k0 : kr 0 + M ≤ 10 * M := le_of_lt (by
  suffices ((kr 0 + M : ℕ) : ℝ) < 10 * M by exact_mod_cast this
  exact lt_of_mul_lt_mul_right (a := 2 * θ) (by
   have a := kl 0; push_cast at a ⊢; linarith only [a, hMg, hMl]) (by
   positivity))
 have kp (r : ℕ) : 1 ≤ kr r := (Nat.le_floor (by
  rw [le_div_iff₀ (by positivity)]; push_cast; linarith)).trans (kmo.monotone (Nat.zero_le r))
 refine (c2_ml (convexNull_le ha (by omega) k0) (by positivity)).trans (le_of_tendsto (f := fun R
  => (M : ℝ) * (a (kr 0 + M) - a (kr R + M))) (by
    simpa using (tendsto_const_nhds.sub (ha.2.2.comp ((tendsto_add_atTop_nat M).comp
     kmo.tendsto_atTop))).const_mul _) (c2_ev fun R => ?_))
 let B r := Finset.Ico (kr r) (kr r + M); let S := ∑ r ∈ range R, ∑ k ∈ B r, (a k - a (k + 1))
 have dj : PairwiseDisjoint (↑(range R) : Set ℕ) B := by
  have f i j (h : i < j) : Disjoint (B i) (B j) := disjoint_left.mpr fun k a b => by
   have := (kdj i).le.trans (kmo.monotone h); simp [B] at a b; omega
  exact fun i _ j _ h => (lt_or_gt_of_ne h).elim (f i j) fun g => (f j i g).symm
 have su := hsL ((range R).biUnion B) fun k hk => by
  rcases mem_biUnion.mp hk with ⟨r, _, h⟩; exact (kp r).trans (c2_mo h).1
 rw [sum_biUnion dj] at su
 have cp : (1 / 2 : ℝ) ≤ cos p := cos_pi_div_three ▸ cos_le_cos_of_nonneg_of_le_pi hp.le
  (by linarith only [pi_pos]) (by change π * θ ≤ π / 3; nlinarith only [pi_pos, hθ8])
 have dh0 : (M : ℝ) / 4 ≤ 1 / 2 / (2 * sin p) := ((div_le_div_iff₀ (by norm_num)
  (by positivity : 0 < 4 * p)).mpr (by
   dsimp only [p]
   nlinarith only [hMl, hθ, Nat.cast_nonneg (α := ℝ) M, pi_lt_four_aux, pi_pos])).trans
  ((by field_simp; ring : 1 / (4 * p) = (1 / 2) / (2 * p)).trans_le
   (c2_vl (by norm_num) (by positivity) (by linarith)))
 have lo : (M : ℝ) / 4 * S ≤ Y := by
  dsimp only [S]; rw [mul_sum]; refine (sum_le_sum fun r _ => ?_).trans su; rw [mul_sum]
  exact sum_le_sum fun k hk => by
   have kI := c2_mo hk; have k1 : (kr r : ℝ) ≤ k := by exact_mod_cast kI.1
   have k2 : (k : ℝ) ≤ kr r + M := by exact_mod_cast kI.2.le
   have cn : cos ((2 * k + 1) * p) ≤ 0 := by
    rw [show (2 * (k : ℝ) + 1) * p = ((2 * k + 1) * θ - 2 * (r + 1 : ℕ)) * π + (r + 1 : ℕ) *
     (2 * π) by simp [p]; ring, cos_add_nat_mul_two_pi]
    exact cos_nonpos_of_pi_div_two_le_of_le
     (by nlinarith only [c2_mr k1 hθ.le, hθ8, kg r, pi_pos])
     (by nlinarith only [c2_mr k2 hθ.le, hθ8, hMl, kl r, pi_pos])
   refine (mul_comm _ _).trans_le (c2_ml ?_ (c2_dn ha ((kp r).trans kI.1)))
   rw [hD]; linarith [div_le_div_of_nonneg_right (by
    linarith : (1 / 2 : ℝ) ≤ cos p - cos ((2 * k + 1) * p)) (by positivity : 0 ≤ 2 * sin p)]
 have bk : a (kr 0 + M) - a (kr R + M) ≤ 7 * S := by
  rw [show a (kr 0 + M) - a (kr R + M) = ∑ r ∈ range R, (a (kr r + M) - a (kr (r + 1) + M)) by
   simpa only [neg_sub_neg] using (sum_range_sub (fun r => -a (kr r + M)) R).symm]
  dsimp only [S]; rw [mul_sum]
  refine sum_le_sum fun r _ => ?_; have rlt := (kmo (Nat.lt_succ_self r)).le
  have g1 := (c2_gl ha (p := kr r + M) (q := kr (r + 1) + M) (by have := kp r; omega)
   (Nat.add_le_add_right rlt M)).2
  have g2 := (c2_gl ha (p := kr r) (q := kr r + M) (kp r) (by omega)).1
  rw [Nat.add_sub_add_right] at g1; rw [add_tsub_cancel_left] at g2
  linarith [c2_dt a (kr r) M, c2_mr (show ((kr (r + 1) - kr r : ℕ) : ℝ) ≤ 7 * M by
   exact_mod_cast kgp r) (c2_dn ha (n := kr r + M) (by have := kp r; omega))]
 linarith [c2_ml bk (Nat.cast_nonneg M)]
private lemma convexNull_oneSided_near {a : ℕ → ℝ} (ha : IsConvexNullSeq a) {e : ℝ → ℂ} (hpt : ∀ θ ∈
 Ioo (0 : ℝ) 1, Tendsto (fun N => expPartialSum a N θ) atTop (nhds (e θ))) (hptC : ∀ θ ∈ Ioo (0 : ℝ)
 1, Tendsto (fun N => cosinePartialSum a N θ) atTop (nhds (2 * (e θ).re))) {θ : ℝ} (hθ : 0 < θ) (hθ8
 : θ ≤ 1 / 8) (N : ℕ) : ‖expPartialSum a N θ‖ ≤ 5000 * (1 + a 1) * (1 + ‖e θ‖) := by
 have htI : θ ∈ c2_U := ⟨hθ, by linarith⟩
 let p := π * θ; have hp : 0 < p := mul_pos pi_pos hθ; have hs : 0 < sin p := c2_sp htI
 have hsl : sin p ≤ p := by simpa [abs_of_pos hs, abs_of_pos hp] using abs_sin_le_abs (x := p)
 let D (k : ℕ) := ∑ j ∈ Finset.Icc 1 k, sin (2 * π * j * θ)
 have hD (k : ℕ) : D k = (cos p - cos ((2 * k + 1) * p)) / (2 * sin p) := by
  induction k with
  | zero => simp [D]
  | succ m ih =>
   simp only [D] at ih ⊢
   rw [c2_ic 1 m (by omega), sum_insert (by simp), ih, eq_div_iff (by positivity)]
   have c1 := cos_sub (2 * (m + 1 : ℕ) * p) p; have c2 := cos_add (2 * (m + 1 : ℕ) * p) p
   rw [add_mul, div_mul_cancel₀ _ (mul_pos two_pos hs).ne',
    show 2 * π * (m + 1 : ℕ) * θ = 2 * (m + 1 : ℕ) * p by simp [p]; ring,
    show (2 * (m : ℝ) + 1) * p = 2 * (m + 1 : ℕ) * p - p by push_cast; ring,
    show (2 * ((m + 1 : ℕ) : ℝ) + 1) * p = 2 * (m + 1 : ℕ) * p + p by ring]; linarith
 have hDg (k : ℕ) : 0 ≤ D k + 1 := by
  rw [hD k]; have h2 : p / 2 ≤ π / 4 := by change π * θ / 2 ≤ π / 4; nlinarith only [pi_pos, hθ8]
  have sc : sin (p / 2) ≤ cos (p / 2) := (sin_le_sin_of_le_of_le_pi_div_two (by linarith)
   (by linarith) h2).trans (sin_pi_div_four.trans_le (cos_pi_div_four.symm.trans_le
    (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2)))
  have c0 := cos_two_mul' (p / 2); rw [mul_div_cancel₀ _ two_ne_zero] at c0
  have c1 := sin_sq_add_cos_sq (p / 2)
  have s1 := sin_two_mul (p / 2); rw [mul_div_cancel₀ _ two_ne_zero] at s1
  have : (-1 : ℝ) ≤ (cos p - cos ((2 * k + 1) * p)) / (2 * sin p) := (le_div_iff₀ (by
   positivity)).mpr (by
    nlinarith only [sc, c0, c1, s1, cos_le_one ((2 * k + 1) * p),
     sin_pos_of_pos_of_lt_pi (half_pos hp) (by linarith only [h2, pi_pos])])
  linarith
 let Y := (e θ).im + a 1
 have hiS : HasSum (fun n => (a (n + 1) - a (n + 2)) * (D (n + 1) + 1)) Y :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun _ => mul_nonneg (c2_dn ha (by omega)) (hDg _)) _).mpr (by
   have t1 := ((Complex.continuous_im.continuousAt.tendsto.comp (hpt θ htI)).comp
    (tendsto_add_atTop_nat 1)).add_const (a 1)
   have t2 := squeeze_zero (f := fun m => a (1 + m) * (D (m + 1) + 1)) (g := fun m => a (1 + m) *
    (1 / sin p + 1)) (fun m => mul_nonneg (c2_nn ha (by omega)) (hDg _)) (fun m => c2_ml (by
     rw [hD]; linarith [(div_le_div_iff₀ (by positivity : 0 < 2 * sin p) hs).mpr (by
       nlinarith only [hs, neg_one_le_cos ((2 * (m + 1 : ℕ) + 1) * p), cos_le_one p] :
       (cos p - cos ((2 * (m + 1 : ℕ) + 1) * p)) * sin p ≤ 1 * (2 * sin p))])
     (c2_nn ha (by omega))) (by simpa using (c2_ta ha 1).mul_const (1 / sin p + 1))
   refine (by simpa only [sub_zero] using t1.sub t2 : Tendsto _ _ _).congr fun m => ?_
   dsimp only [Function.comp_def]; rw [add_comm 1 m]
   have im : (expPartialSum a (m + 1) θ).im = ∑ k ∈ Finset.Icc 1 (1 + m), a k * sin (2 * π * k
    * θ) := by
    unfold expPartialSum; rw [Complex.im_sum, add_comm 1 m]; refine sum_congr rfl fun k _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1; convert exp_mul_I_im (2 * π * k * θ) using 2; push_cast; ring
   rw [im, abel_sum_Icc, show (∑ n ∈ range m, (a (n + 1) - a (n + 2)) * (D (n + 1) + 1)) = (∑ k ∈
    Finset.Ico 1 (1 + m), (a k - a (k + 1)) * D k) + ∑ k ∈ Finset.Ico 1 (1 + m), (a k - a (k + 1))
     by
     rw [← sum_add_distrib, sum_Ico_eq_sum_range, add_tsub_cancel_left]
     exact sum_congr rfl fun n _ => by simp [add_comm 1 n, mul_add], c2_dt, add_comm 1 m]; ring)
 have hsL (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) : (∑ k ∈ S, (a k - a (k + 1)) * (D k + 1)) ≤ Y := by
  refine (le_of_eq ?_).trans (hiS.tsum_eq ▸ hiS.summable.sum_le_tsum (S.image (· - 1)) fun _ _ =>
   mul_nonneg (c2_dn ha (by omega)) (hDg _))
  symm; rw [sum_image fun x hx y hy _ => by have := hS x hx; have := hS y hy; omega]
  exact sum_congr rfl fun k hk => by have := hS k hk; simp [Nat.sub_add_cancel this]
 let M := Nat.floor (1 / (4 * θ))
 have hM2 : 2 ≤ M := Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; norm_num; linarith)
 have hMl : (M : ℝ) * θ ≤ 1 / 4 := by
  linarith [(le_div_iff₀ (by positivity : 0 < 4 * θ)).mp
   (Nat.floor_le (by positivity : 0 ≤ 1 / (4 * θ)))]
 have hMg : 1 / 6 < (M : ℝ) * θ := by
  nlinarith only [hθ, show (2 : ℝ) ≤ M by exact_mod_cast hM2,
   (div_lt_iff₀ (by positivity : 0 < 4 * θ)).mp (Nat.lt_floor_add_one (1 / (4 * θ)))]
 have hdB : (M : ℝ) ^ 2 * (a (M + 1) - a (M + 2)) ≤ 54 * Y := by
  let S := Finset.Icc (M / 2) M
  have hDg1 k (hk : k ∈ S) : (M : ℝ) / 27 ≤ D k + 1 := by
   have kI := c2_mi hk
   have sd : 2 * (k : ℝ) ^ 2 * θ ≤ D k := (by
    linarith [c2_ml (c2_ks k) hθ.le]
    : 2 * (k : ℝ) ^ 2 * θ ≤ 4 * θ * ∑ j ∈ Finset.Icc 1 k, (j : ℝ)).trans (by
     rw [mul_sum]; refine sum_le_sum fun j hj => ?_
     have jM : (j : ℝ) ≤ M := by exact_mod_cast (c2_mi hj).2.trans kI.2
     have u := mul_le_sin (by positivity)
      (by nlinarith only [pi_pos, hMl, c2_mr jM hθ.le] : 2 * π * j * θ ≤ π / 2)
     have : 2 / π * (2 * π * j * θ) = 4 * j * θ := by field_simp; ring
     linarith)
   have kM : (M : ℝ) ≤ 3 * k := by exact_mod_cast (show M ≤ 3 * k by omega)
   have : (M : ℝ) ^ 2 * θ ≤ 9 * ((k : ℝ) ^ 2 * θ) := by
    have mk : (M : ℝ) ^ 2 ≤ 9 * k ^ 2 := by nlinarith only [kM, Nat.cast_nonneg (α := ℝ) M]
    linarith only [c2_mr mk hθ.le]
   linarith only [sd, this, c2_ml hMg.le (Nat.cast_nonneg M)]
  have hc : (M : ℝ) ≤ 2 * S.card := by exact_mod_cast (show M ≤ 2 * S.card by simp [S]; omega)
  have d0 := c2_dn ha (n := M + 1) (by omega)
  linarith [((by
   linarith only [c2_mr hc (mul_nonneg d0 (by positivity : (0 : ℝ) ≤ M / 27))] :
   (M : ℝ) ^ 2 / 54 * (a (M + 1) - a (M + 2)) ≤ S.card * ((a (M + 1) - a (M + 2)) * (M / 27))).trans
   (by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun k hk => mul_le_mul
     (c2_dl ha (by have := (c2_mi hk).1; omega) (by have := (c2_mi hk).2; omega)) (hDg1 k hk)
     (by positivity) (c2_dn ha (by have := (c2_mi hk).1; omega)))).trans
   (hsL S fun k hk => by have := (c2_mi hk).1; omega)]
 have htB := c2_tB ha hθ hθ8 hp hs hsl hD hsL hM2 hMl hMg
 have hMa : (M : ℝ) * a (M + 1) ≤ 514 * Y := by
  have g := (c2_gl ha (p := M + 1) (q := 10 * M) (by omega) (by omega)).2
  have c : ((10 * M - (M + 1) : ℕ) : ℝ) ≤ 9 * M := by exact_mod_cast (by omega : _ ≤ 9 * M)
  have d0 := c2_dn ha (n := M + 1) (by omega)
  have m := c2_ml (g.trans (c2_mr c d0)) (Nat.cast_nonneg M)
  rw [show (M : ℝ) * (9 * M * (a (M + 1) - a (M + 2))) = 9 * (M ^ 2 * (a (M + 1) - a (M + 2))) by
   ring] at m; linarith
 have hqM : ((M + 1 : ℕ) : ℝ) ^ 2 * (a (M + 1) - a (M + 2)) ≤ 216 * Y := by
  linarith [c2_mr (show ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * M ^ 2 by
   exact_mod_cast (show (M + 1) ^ 2 ≤ 4 * M ^ 2 by nlinarith only [hM2]))
   (c2_dn ha (n := M + 1) (by omega))]
 have hf := convexNull_fejer_lower ha htI (hptC θ htI) (M := M) (by omega) ((le_div_iff₀ (by
  positivity)).mpr (by linarith))
 have hw := c2_mr c2_p4 (sum_nonneg (s := Finset.Icc 1 M) fun k hk => mul_nonneg (sq_nonneg ((k + 1
  : ℕ) : ℝ)) (ha.2.1 k (c2_mi hk).1))
 have hre : (e θ).re ≤ ‖e θ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
 have him : (e θ).im ≤ ‖e θ‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
 have hDM : cesaroExcess a M ≤ 4 * ‖e θ‖ + 108 * Y + 4 * a 1 := by
  linarith [sq_diff2_identity a (M := M) (by omega), c2_nn ha (n := 2) (by omega), convexNull_le ha
   le_rfl (show 1 ≤ M + 1 by omega), c2_nn ha (n := M + 1) (by omega)]
 linarith only [hMa, hDM, him, c2_ml (norm_nonneg (e θ)) (c2_nn ha le_rfl), c2_nn ha le_rfl,
  norm_nonneg (e θ), convexNull_exp_le_partial ha hθ hθ8 (M := M) rfl N, cesaroExcess_sum_eq a M,
  show Y = (e θ).im + a 1 from rfl]
end
/-- Universal closedness of the one-sided averaging operators `A_a^+` and `A_a^-` for every
convex nonincreasing null sequence `a`: regardless of whether the symmetric operator `A_a` or the
separate two-series operator `A_a^{sep}` is closed, the imaginary sine symbol `Im e(theta)` removes
the Cesaro-ratio barrier and forces both `leftOperatorGraph a` and `rightOperatorGraph a` to be
closed in `L^2(R) x L^2(R)`. -/
theorem convexNullSeq_oneSided_isClosed (a : ℕ → ℝ) (ha : IsConvexNullSeq a) :
    IsClosed (leftOperatorGraph a) ∧ IsClosed (rightOperatorGraph a) := by
 open MeasureTheory Filter Set Real in
 rcases convexNull_hasSymbols ha with ⟨e, hsp, _, hp, hpC, hsy, hbd⟩
 have hA := (sep_and_oneSided_isClosed_iff a).2 _ _ hsp
 suffices h : IsClosed (leftOperatorGraph a) from ⟨h, hA.2.2.2.1.mp h⟩
 have ha1 := c2_nn ha le_rfl
 refine hA.2.2.2.2.mpr ⟨5000 * (1 + a 1), by positivity, (ae_restrict_mem measurableSet_Ioo).mono
  fun t ht => iSup_le fun N => (c2_ri (by positivity)).mpr ?_⟩
 exact c2_3w (g := (‖·‖)) ha hsy hbd (d := 1 / 8) (by norm_num) norm_nonneg
  (fun t h => by rw [h, norm_star]) (by norm_num; linarith)
  (fun t a b => convexNull_oneSided_near ha hp hpC a b) ht N
section
open Filter Set
private lemma c2_od {f f' : ℝ → ℝ} (hp : ∀ n : ℕ, 1 ≤ n → f (n + 1) ≤ f n) (hd : ∀ x, 1 ≤ x →
 HasDerivAt f (f' x) x) (hi : ∀ x y, 1 ≤ x → x ≤ y → f' x ≤ f' y) (h0 : Tendsto (fun n : ℕ => f n)
 atTop (nhds 0)) : c2_K fun n => if n = 0 then 0 else f n := by
 have sl (a : ℝ) (ha : 1 ≤ a) : ∃ c ∈ Ioo a (a + 1), f (a + 1) - f a = f' c := by
  rcases exists_hasDerivAt_eq_slope f f' (lt_add_one a) (fun x hx => (hd x (ha.trans
   hx.1)).continuousAt.continuousWithinAt) (fun x hx => hd x (ha.trans hx.1.le)) with ⟨c, hc, he⟩
  exact ⟨c, hc, by have := (eq_div_iff (by norm_num : a + 1 - a ≠ 0)).mp he; linarith⟩
 refine ⟨fun n hn => by simpa [show n ≠ 0 by omega] using hp n hn, fun n hn => ?_,
  h0.congr' (eventually_atTop.mpr ⟨1, fun n hn => by simp [show n ≠ 0 by omega]⟩)⟩
 have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
 rcases sl n n1 with ⟨u, hu, eu⟩; rcases sl (n + 1) (by linarith) with ⟨v, hv, ev⟩
 simp only [show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, show n + 2 ≠ 0 by omega, ↓reduceIte]
 push_cast; rw [show (n : ℝ) + 2 = n + 1 + 1 by ring]
 linarith [hi u v (n1.trans hu.1.le) (hu.2.le.trans hv.1.le)]
end
/-- Complete regime classification for the power-law family `powerSeq alpha` (`a_n = n^{-alpha}`,
`alpha > 0`):
`powerSeq alpha` is a convex null sequence satisfying `HasSubunitTailRatio` for every `alpha > 0`,
so all
four partial-sum graphs (`operatorGraph`, `sepOperatorGraph`, `leftOperatorGraph`,
`rightOperatorGraph`) and both kernels are unconditionally closed and both domains are dense, while
`a in l^2` holds iff `1 / 2 < alpha` and `operatorGraph` is everywhere-defined and bounded iff `1 <
alpha`;
in particular, for every `alpha in (0, 1 / 2]`, `powerSeq alpha` gives a densely defined unbounded
closed
averaging operator outside `l^2`. -/
theorem powerSeq_classification (α : ℝ) (hα : 0 < α) :
    IsConvexNullSeq (powerSeq α) ∧ HasSubunitTailRatio (powerSeq α) ∧
      Dense (operatorDomain (powerSeq α)) ∧ Dense (sepOperatorDomain (powerSeq α)) ∧
      IsClosed (operatorGraph (powerSeq α)) ∧ IsClosed (sepOperatorGraph (powerSeq α)) ∧
      IsClosed (leftOperatorGraph (powerSeq α)) ∧ IsClosed (rightOperatorGraph (powerSeq α)) ∧
      IsClosed (operatorKernel (powerSeq α)) ∧ IsClosed (sepOperatorKernel (powerSeq α)) ∧
      (Summable (fun n : ℕ => (powerSeq α (n + 1)) ^ 2) ↔ 1 / 2 < α) ∧
      (Summable (fun n : ℕ => powerSeq α (n + 1)) ↔ 1 < α) ∧
      (IsBoundedEverywhereGraph (operatorGraph (powerSeq α)) ↔ 1 < α) := by
 open Filter Finset Real in
 let a := powerSeq α
 have hc : c2_K a := c2_od (f := fun x => x ^ (-α)) (f' := fun x => -α * x ^ (-α - 1))
  (fun n hn => c2_rp (by exact_mod_cast (by omega : 0 < n)) (by linarith) (by linarith)) (fun x hx
  => by simpa using hasDerivAt_rpow_const (p := -α) (.inl (by linarith))) (fun x y hx h => by
  nlinarith only [hα, c2_rp (by linarith only [hx]) h (by linarith only [hα] : -α - 1 ≤ 0)])
  ((tendsto_rpow_neg_atTop hα).comp
  tendsto_natCast_atTop_atTop)
 have hs : HasSubunitTailRatio a := by
  have h2 : (1 : ℝ) < 2 ^ α := one_lt_rpow one_lt_two hα
  refine ⟨3 / (2 + 2 ^ α), (div_lt_one (by linarith)).mpr (by linarith), 2, fun M hM => ?_⟩
  let h := M / 2; let q := a (M + 1)
  have hq : q = ((M + 1 : ℕ) : ℝ) ^ (-α) := by simp [q, a, powerSeq]
  have s1 : (h : ℝ) * 2 ^ α * q ≤ ∑ k ∈ Icc 1 h, a k := (show (h : ℝ) * 2 ^ α * q = ∑ _k ∈
   Icc 1 h, (2 : ℝ) ^ α * q by simp [mul_assoc]).trans_le (sum_le_sum fun k hk => by
     have kI := c2_mi hk; simp only [a, powerSeq, show k ≠ 0 by omega, ↓reduceIte, hq]
     rw [show (2 : ℝ) ^ α * ((M + 1 : ℕ) : ℝ) ^ (-α) = (((M + 1 : ℕ) : ℝ) / 2) ^ (-α) by
      rw [div_rpow (by positivity) zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]]
     exact c2_rp (by exact_mod_cast (by omega : 0 < k)) (by
      have : (2 : ℝ) * k ≤ (M + 1 : ℕ) := by exact_mod_cast (by omega : 2 * k ≤ M + 1)
      linarith) (by linarith))
  have s2 : ((M - h : ℕ) : ℝ) * q ≤ ∑ k ∈ Icc (h + 1) M, a k :=
   (sum_le_sum (f := fun _ => q) fun k hk => convexNull_le hc
   (by have := (c2_mi hk).1; omega) (by have := (c2_mi hk).2; omega)).trans' (by simp)
  have mh : (M : ℝ) ≤ 3 * h := by exact_mod_cast (by omega : M ≤ 3 * h)
  have cb : ((2 : ℝ) + 2 ^ α) / 3 * M ≤ h * 2 ^ α + (M - h : ℕ) := by
   rw [Nat.cast_sub (by omega : h ≤ M)]; nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), c2_iu _ (by omega : h ≤ M)]
  linarith [c2_mr cb (show 0 ≤ q by rw [hq]; positivity)]
 rcases convexNullSeq_closed_iff _ hc with ⟨d1, d2, k1, k2, i1, i2, i3⟩
 rcases convexNullSeq_oneSided_isClosed _ hc with ⟨l1, r1⟩; have cS := i2.mpr (i3.mpr (.inr hs))
 have sm (k : ℕ) (hk : 0 < k) : Summable (fun n => a (n + 1) ^ k) ↔ 1 / (k : ℝ) < α := by
  have : (fun n => a (n + 1) ^ k) = fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(k * α)) :=
   funext fun n => by
    simp only [a, powerSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    ← rpow_natCast _ k, ← rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
  rw [this, summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(k * α))) 1, summable_nat_rpow,
   div_lt_iff₀ (by exact_mod_cast hk), mul_comm]; constructor <;> intro <;> linarith
 have p1 : Summable (fun n => a (n + 1)) ↔ 1 < α := by simpa using sm 1 one_pos
 refine ⟨hc, hs, d1, d2, cS, i1.mp cS, l1, r1, k1, k2, sm 2 two_pos, p1, ?_⟩
 rw [← p1, (bounded_everywhere_and_closure_iff _).2.1]
 refine ⟨fun ⟨C, _, hC⟩ => summable_of_sum_range_le (c := C / 2) (fun _ => c2_nn hc (by omega)) fun
  N => by
   have := (le_abs_self _).trans (hC N 0 ⟨le_rfl, zero_lt_one⟩)
   simp only [cosinePartialSum, mul_zero, cos_zero, mul_one, ← c2_sr] at this; linarith,
  fun h => ⟨2 * ∑' n, a (n + 1), mul_nonneg zero_le_two (tsum_nonneg fun _ => c2_nn hc (by
   omega)), fun N t _ => by linarith [c2_ce a N t, c2_eb hc h t N]⟩⟩
section
open Filter Finset Real
private lemma c2_iC {β : ℝ} (hβ : 0 < β) (hc : c2_K (invLogPowSeq β))
 (hl1 : ∀ x : ℝ, 1 ≤ x → 1 < log (x + 2)) (hl0 : ∀ x : ℝ, 1 ≤ x → 0 < log (x + 2))
 (hgd : ∀ x : ℝ, 1 ≤ x → HasDerivAt (fun t => log (t + 2) ^ (-β))
  (-β * log (x + 2) ^ (-β - 1) / (x + 2)) x)
 (lgb : ∀ x c : ℝ, 0 < x → 0 < c → log x ≤ c * x ^ (1 / c)) :
 ¬HasBoundedCesaroRatio (invLogPowSeq β) := fun ⟨K, hK0, hK⟩ => by
 let g x := log (x + 2) ^ (-β); let g' x := -β * log (x + 2) ^ (-β - 1) / (x + 2)
 let a := invLogPowSeq β
 have hd (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) * (a k - a (k + 1)) ≤ β * log (k + 2) ^ (-β - 1) := by
  have k1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  rcases exists_hasDerivAt_eq_slope g g' (lt_add_one _) (fun x hx => (hgd x (k1.trans
   hx.1)).continuousAt.continuousWithinAt) (fun x hx => hgd x (k1.trans hx.1.le)) with ⟨c, hc, he⟩
  have sl : a k - a (k + 1) = -g' c := by
   simp only [a, invLogPowSeq, show k ≠ 0 by omega, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.cast_add, Nat.cast_one]
   have := (eq_div_iff (by norm_num : (k : ℝ) + 1 - k ≠ 0)).mp he; dsimp only [g] at this; linarith
  rw [sl, show (k : ℝ) * -g' c = β * log (c + 2) ^ (-β - 1) * (k / (c + 2)) by simp [g']; ring]
  simpa using mul_le_mul (c2_ml (c2_rp (hl0 k k1) (log_le_log (by linarith)
   (by linarith [hc.1] : (k : ℝ) + 2 ≤ c + 2)) (by linarith)) hβ.le)
   ((div_le_one (by linarith [hc.1])).mpr (by linarith [hc.1]))
   (div_nonneg (Nat.cast_nonneg _) (by linarith [hc.1]))
   (mul_nonneg hβ.le (rpow_nonneg (hl0 k k1).le _))
 have hcu (M : ℕ) (hM : 9 ≤ M) :
  cesaroExcess a M ≤ β * sqrt M + β * 2 ^ (β + 1) * M * log M ^ (-β - 1) := by
  let L := Nat.floor (sqrt M); have h1M : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have lM : 0 < log M := log_pos (by exact_mod_cast (by omega : 1 < M))
  rw [c2_cw, c2_iu _ (show L ≤ M from Nat.floor_le_of_le (sqrt_le_iff.mpr ⟨by positivity,
   by nlinarith only [h1M]⟩))]
  refine add_le_add (((sum_le_sum (g := fun _ => β) fun k hk => (hd k (c2_mi hk).1).trans
   (mul_le_of_le_one_right hβ.le (rpow_le_one_of_one_le_of_nonpos
    (hl1 k (by exact_mod_cast (c2_mi hk).1)).le (by linarith)))).trans_eq
   (by rw [sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_comm])).trans
   (c2_ml (Nat.floor_le (sqrt_nonneg _)) hβ.le)) (((sum_le_sum
    (g := fun _ => β * (2 ^ (β + 1) * log M ^ (-β - 1))) fun k hk => (hd k (by
     have := (c2_mi hk).1; omega)).trans (c2_ml ((c2_rp (y := log (k + 2)) (z := -β - 1)
      (half_pos lM) (log_sqrt (Nat.cast_nonneg M) ▸ log_le_log (by positivity) (by
       have : (L : ℝ) + 1 ≤ k := by exact_mod_cast (c2_mi hk).1
       linarith [Nat.lt_floor_add_one (sqrt M)])) (by linarith)).trans_eq (by
      rw [div_rpow lM.le zero_le_two, show -β - 1 = -(β + 1) by ring, rpow_neg zero_le_two,
       div_inv_eq_mul, mul_comm])) hβ.le)).trans
    (show _ ≤ (M : ℝ) * (β * (2 ^ (β + 1) * log M ^ (-β - 1))) by
     rw [sum_const, nsmul_eq_mul]
     exact c2_mr (by exact_mod_cast (show (Icc (L + 1) M).card ≤ M by simp))
      (by positivity))).trans_eq (by ring))
 have t0 := squeeze_zero' (f := fun M : ℕ => (1 + β * sqrt M + β * 2 ^ (β + 1) * M *
  log M ^ (-β - 1)) / (M * (2 ^ (-β) * log M ^ (-β)))) (g := fun M : ℕ => 2 ^ β * (1 + β) *
  ((4 * β) ^ β * (M : ℝ) ^ (-(1 / 4 : ℝ))) + β * 2 ^ (2 * β + 1) * (log M)⁻¹)
  (eventually_atTop.mpr ⟨3, fun M h => by
   have := log_pos (by exact_mod_cast (by omega : 1 < M) : (1 : ℝ) < M); positivity⟩)
  (eventually_atTop.mpr ⟨3, fun M h => by
   have mp : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
   have m0 : (0 : ℝ) < M := by linarith
   have lp := log_pos mp
   have sq : 1 ≤ sqrt M := one_le_sqrt.mpr mp.le
   rw [add_div]; refine add_le_add ?_ (le_of_eq ?_)
   · have : sqrt M ≠ 0 := (sqrt_pos.mpr m0).ne'
     refine ((div_le_div_of_nonneg_right (show _ ≤ (1 + β) * sqrt M by nlinarith)
      (by positivity)).trans_eq (show _ = 2 ^ β * (1 + β) * (log M ^ β / sqrt M) by
       rw [show (M : ℝ) * (2 ^ (-β) * log M ^ (-β)) = sqrt M * sqrt M * (2 ^ (-β) * log M ^ (-β))
        by rw [mul_self_sqrt m0.le], rpow_neg zero_le_two, rpow_neg lp.le]; field_simp)).trans
      (c2_ml ?_ (by positivity))
     rw [div_eq_mul_inv, sqrt_eq_rpow, ← rpow_neg m0.le]
     exact (c2_mr (rpow_le_rpow lp.le (lgb M (4 * β) m0 (by positivity)) hβ.le)
      (by positivity)).trans_eq (by
       rw [mul_rpow (by positivity) (by positivity), mul_assoc, ← rpow_mul m0.le,
        show 1 / (4 * β) * β = 1 / 4 by field_simp, ← rpow_add m0]; norm_num)
   · rw [show 2 * β + 1 = β + 1 + β by ring, rpow_add two_pos, rpow_add two_pos, rpow_one,
      show -β - 1 = -β + -1 by ring, rpow_add lp, rpow_neg_one, rpow_neg zero_le_two,
      rpow_neg lp.le]
     field_simp [m0.ne', (rpow_pos_of_pos lp β).ne', (rpow_pos_of_pos two_pos β).ne']
     rw [rpow_add_one two_pos.ne']⟩)
  (by
   simpa using ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop).const_mul ((4 * β) ^ β)).const_mul (2 ^ β * (1 + β))).add
    ((tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp
     tendsto_natCast_atTop_atTop)).const_mul _))
 rcases ((t0.eventually (gt_mem_nhds (by positivity : 0 < 1 / (K + 1)))).and
  (eventually_ge_atTop 16)).exists with ⟨M, lt, h16⟩
 have : 0 < M := by omega
 have lp : 0 < log M := log_pos (by exact_mod_cast (by omega : 1 < M))
 rw [div_lt_iff₀ (by positivity)] at lt
 have hm := mul_lt_mul_of_pos_left lt (by positivity : 0 < K + 1)
 rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm
 have al : 2 ^ (-β) * log M ^ (-β) ≤ a (M + 1) := by
  simp only [a, invLogPowSeq, show M + 1 ≠ 0 by omega, ↓reduceIte, ← mul_rpow zero_le_two lp.le]
  exact c2_rp (hl0 (M + 1 : ℕ) (by exact_mod_cast Nat.succ_pos M)) ((show 2 * log (M : ℝ) =
   log ((M : ℝ) ^ 2) by simp [log_pow]) ▸ log_le_log (by positivity)
   (by
    have h16r : (16 : ℝ) ≤ M := by exact_mod_cast h16
    push_cast; nlinarith only [h16r])) (by linarith only [hβ])
 nlinarith only [hm, hK0, hK M (by omega), hcu M (by omega), c2_cn hc M,
  c2_ml al (Nat.cast_nonneg M)]
end

/-- Inverse-logarithmic counterexample family `invLogPowSeq beta` (`a_n = (log(n + 2))^{-beta}`,
`beta > 0`): for every `beta > 0`, `invLogPowSeq beta` is a convex null sequence lying outside both
`l^1`
and `l^2`, its symmetric and separate-sum domains are dense in `L^2(R)`, both kernels
`operatorKernel` and `sepOperatorKernel` are closed in `L^2(R)`, and both one-sided operators
`leftOperatorGraph` and `rightOperatorGraph` are closed, yet `HasBoundedCesaroRatio` fails and
neither `operatorGraph (invLogPowSeq beta)` nor `sepOperatorGraph (invLogPowSeq beta)` is closed. -/
theorem invLogPowSeq_counterexample (β : ℝ) (hβ : 0 < β) :
    IsConvexNullSeq (invLogPowSeq β) ∧
      ¬ Summable (fun n : ℕ => invLogPowSeq β (n + 1)) ∧
      ¬ Summable (fun n : ℕ => (invLogPowSeq β (n + 1)) ^ 2) ∧
      ¬ HasBoundedCesaroRatio (invLogPowSeq β) ∧
      Dense (operatorDomain (invLogPowSeq β)) ∧ Dense (sepOperatorDomain (invLogPowSeq β)) ∧
      IsClosed (operatorKernel (invLogPowSeq β)) ∧
      IsClosed (sepOperatorKernel (invLogPowSeq β)) ∧
      IsClosed (leftOperatorGraph (invLogPowSeq β)) ∧
      IsClosed (rightOperatorGraph (invLogPowSeq β)) ∧
      ¬ IsClosed (operatorGraph (invLogPowSeq β)) ∧
      ¬ IsClosed (sepOperatorGraph (invLogPowSeq β)) := by
 open Filter Finset Real in
 have hl1 (x : ℝ) (hx : 1 ≤ x) : 1 < log (x + 2) := by
  rw [lt_log_iff_exp_lt (by linarith)]
  have h := pow_le_pow_left₀ (by norm_num) (add_one_le_exp (-1 / 6 : ℝ)) 6
  rw [← exp_nat_mul, show (6 : ℕ) * (-1 / 6 : ℝ) = -1 by norm_num, exp_neg,
   le_inv_comm₀ (by norm_num) (exp_pos 1)] at h; linarith
 have hl0 (x : ℝ) (hx : 1 ≤ x) : 0 < log (x + 2) := zero_lt_one.trans (hl1 x hx)
 let g x := log (x + 2) ^ (-β); let g' x := -β * log (x + 2) ^ (-β - 1) / (x + 2)
 have hgd (x : ℝ) (hx : 1 ≤ x) : HasDerivAt g (g' x) x := by
  simpa only [g, g', Function.comp_def, div_eq_mul_inv, mul_assoc, id_eq, one_mul] using
   (hasDerivAt_rpow_const (p := -β) (.inl (hl0 x hx).ne')).comp x (((hasDerivAt_id x).add_const (2 :
   ℝ)).log (by dsimp; linarith))
 let a := invLogPowSeq β
 have hc : c2_K a := c2_od (fun n hn => c2_rp (hl0 n (by exact_mod_cast hn))
  (log_le_log (by positivity) (by linarith)) (by linarith)) hgd (fun x y hx h => by
   have m := mul_le_mul (c2_rp (hl0 x hx) (log_le_log (by linarith) (by linarith : x + 2 ≤ y + 2))
    (by linarith : -β - 1 ≤ 0))
    (one_div_le_one_div_of_le (by linarith) (by linarith : x + 2 ≤ y + 2))
    (one_div_nonneg.mpr (by linarith)) (rpow_nonneg (hl0 x hx).le _)
   simp only [g', div_eq_mul_inv, mul_assoc] at m ⊢; nlinarith only [m, hβ])
  ((tendsto_rpow_neg_atTop hβ).comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add
   tendsto_const_nhds)))
 have lgb (x c : ℝ) (hx : 0 < x) (hc : 0 < c) : log x ≤ c * x ^ (1 / c) := by
  have h := c2_ml (log_le_sub_one_of_pos (rpow_pos_of_pos hx (1 / c))) hc.le
  rw [log_rpow hx, ← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at h; linarith
 have hnS (c : ℝ) (hc : 0 < c) : ¬Summable fun n => invLogPowSeq c (n + 1) := fun hs =>
  not_summable_natCast_inv ((summable_nat_add_iff 3).mp ((((show Summable fun n : ℕ => c ^ (-c) / (n
  + 3 : ℕ) from .of_nonneg_of_le (fun _ => by positivity) (fun n => by
    simp only [invLogPowSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have p : (0 : ℝ) < (n + 3 : ℕ) := by positivity
    rw [show c ^ (-c) / (n + 3 : ℕ) = (c * (n + 3 : ℕ) ^ (1 / c)) ^ (-c) by
     rw [mul_rpow hc.le (by positivity), ← rpow_mul p.le, show 1 / c * -c = -1 by field_simp,
      rpow_neg_one, div_eq_mul_inv]]
    exact c2_rp (hl0 (n + 1 : ℕ) (by exact_mod_cast Nat.succ_pos n))
     (by rw [show ((n + 1 : ℕ) : ℝ) + 2 = (n + 3 : ℕ) by push_cast; ring]; exact lgb _ c p hc)
     (by linarith)) hs)).mul_left (c ^ c)).congr fun n => by
      rw [div_eq_mul_inv, ← mul_assoc, ← rpow_add hc, add_neg_cancel, rpow_zero, one_mul]))
 have hn2 : ¬Summable fun n => a (n + 1) ^ 2 := fun hs => hnS (2 * β) (by linarith)
  (hs.congr fun n => by
   simp only [a, invLogPowSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    ← rpow_natCast
    _ 2, ← rpow_mul (hl0 (n + 1 : ℕ) (by exact_mod_cast Nat.succ_pos n)).le]
   congr 1; push_cast; ring)
 have hnC : ¬HasBoundedCesaroRatio a := c2_iC hβ hc hl1 hl0 hgd lgb
 rcases convexNullSeq_closed_iff _ hc with ⟨d1, d2, k1, k2, i1, i2, _⟩
 rcases convexNullSeq_oneSided_isClosed _ hc with ⟨l1, r1⟩
 exact ⟨hc, hnS β hβ, hn2, hnC, d1, d2, k1, k2, l1, r1, mt i2.mp hnC, mt (i2.mp ∘ i1.mpr) hnC⟩
/-- Negative resolution of MathOverflow 471145: there exists a real sequence `a` (specifically
`invLogSeq`, `a_n = (log(n + 2))^(-1)` for `n >= 1`) outside `l^2` whose symmetric averaging
operator
`A_a` on real `L^2(R)` is densely defined and has closed kernel `operatorKernel a`, yet whose graph
`operatorGraph a` fails to be closed in `L^2(R) x L^2(R)`. -/
theorem mathoverflow_471145 :
    ¬ ∀ a : ℕ → ℝ,
      ¬ Summable (fun n : ℕ => (a (n + 1)) ^ 2) →
      Dense (operatorDomain a) →
      IsClosed (operatorKernel a) →
      IsClosed (operatorGraph a) := by
 intro h; have c := invLogPowSeq_counterexample 1 zero_lt_one
 rw [show invLogPowSeq 1 = invLogSeq from funext fun _ => by
  simp [invLogSeq, invLogPowSeq, Real.rpow_neg_one]] at c
 exact c.2.2.2.2.2.2.2.2.2.2.1 (h _ c.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.2.1)

noncomputable section
open MeasureTheory Real
open Real (pi)
open Measure (restrict_mono)
open Set (Icc Ico Ioc Ioo indicator_of_mem indicator_of_notMem uIcc_of_le)
open Filter (Eventually Tendsto atTop)
open Finset (abs_sum_le_sum_abs mul_sum sum_congr sum_insert sum_le_sum sum_union)
open ENNReal (measurable_ofReal ofReal ofReal_le_ofReal ofReal_pos one_lt_top toReal toReal_ofReal)
open Complex (I I_im I_re abs_im_le_norm abs_re_le_norm add_im add_re continuous_re)
open Complex (exp_ofReal_mul_I imCLM im_sum mul_im mul_re neg_im neg_re norm_I)
open Complex (norm_exp_ofReal_mul_I norm_real ofReal_im ofReal_re reCLM re_sum sub_im sub_re)
open intervalIntegral (integral_add_adjacent_intervals integral_comp_sub_left integral_congr)
open intervalIntegral (integral_eq_sub_of_hasDerivAt integral_mono_on)
open intervalIntegral (integral_mul_deriv_eq_deriv_mul integral_of_le)
open Int (floor_eq_iff fract_lt_one fract_nonneg)
open Nat (ceil floor floor_le le_ceil)
private abbrev c3_U:=unitMeas
private abbrev c3_X:=Complex.exp
private lemma c3_a (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
 ext n;simp only [Finset.mem_Icc,Finset.mem_insert];omega
private lemma c3_b {r m : ℕ} : Finset.Icc 1 r ∪ Finset.Icc (r + 1) m = Finset.Icc 1 (max r m) ∧
  Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) m) :=
 ⟨by
  ext k;simp only [Finset.mem_union,Finset.mem_Icc];omega,
  Finset.disjoint_left.mpr fun _ a b=>by simp only [Finset.mem_Icc] at a b;omega⟩
private lemma c3_c {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 2 * min u (1 - u) ≤ sin (pi * u) :=
 sin_pi_ge_of_sym (lt_min hu.1 (sub_pos.mpr hu.2)) (min_le_left _ _) (min_le_right _ _)
private lemma c3_d {u : ℝ} (hu : |u| < 1) : 2 * min |u| (1 - |u|) ≤ |sin (pi * u)| := by
 have he : |sin (pi*u)| = sin (pi * |u|):=by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
     (by nlinarith [pi_pos,abs_of_nonneg h]))]
  · rw [abs_of_neg h,show pi*u = -(pi*-u) by ring,sin_neg,abs_neg,
     abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos])
      (by nlinarith [pi_pos,abs_of_neg h]))]
 rw [he]
 rcases eq_or_lt_of_le (abs_nonneg u) with h | h
 · simp [←h]
 · exact c3_c ⟨h,hu⟩
private lemma c3_e {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < sin (pi * u) :=
 sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hu.1) (by nlinarith only [pi_pos,hu.2])
private lemma c3_f {h : ℝ → ℝ} (hh : Integrable h c3_U) (θ : ℝ) : Tendsto
  (fun N : ℕ => ∫ t : ℝ, h t * sin (((2 * N + 1 : ℕ) : ℝ) * pi * (θ - t)) ∂c3_U)
  atTop (nhds 0) := by
 let sn (N : ℕ) (t : ℝ) : ℝ:=sin (((2*N+1 : ℕ) : ℝ)*pi*(θ-t))
 have k : ∀ (N : ℕ) {f : ℝ→ℝ},Integrable f c3_U→Integrable (fun t=>f t*sn N t) c3_U:=fun N f hf =>
  hf.norm.mono' (hf.1.mul (Continuous.aestronglyMeasurable (by fun_prop)))
   (Eventually.of_forall fun t=>by
    simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg (f t)) (abs_sin_le_one _))
 have l : ∀ (g : ℝ→ℝ) (B : ℝ),AEStronglyMeasurable g c3_U→(∀ t,|g t|≤B)→
  Tendsto (fun N : ℕ => ∫ t,g t*sn N t ∂c3_U) atTop (nhds 0):=by
  intro g B hgm hB;set G : ℝ→ℂ:=fun t=>(g t : ℂ)*c3_X (((-(pi*t) : ℝ) : ℂ)*I)
  have p : AEStronglyMeasurable G c3_U:=
   (Complex.continuous_ofReal.comp_aestronglyMeasurable hgm).mul
    (Continuous.aestronglyMeasurable (by fun_prop))
  have q : ∀ t,‖G t‖≤B:=fun t=>by
   rw [norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,norm_eq_abs];exact hB t
  have r : ∀ N : ℕ,(∫ t,g t*sn N t ∂c3_U) =(c3_X ((((2*N+1 : ℕ) : ℝ)*pi*θ : ℝ)*I) *
    ∫ t,G t*eChar (-(N : ℤ)) t ∂c3_U).im:=fun N=>by
   have hi : Integrable (fun t=>G t*eChar (-(N : ℤ)) t) c3_U:=(integrable_const B).mono'
     (p.mul (eChar_continuous _).aestronglyMeasurable)
     (Eventually.of_forall fun t=>by rw [norm_mul,eChar_norm,mul_one];exact q t)
   rw [←integral_const_mul];change _=imCLM _;rw [←imCLM.integral_comp_comm (hi.const_mul _)]
   refine integral_congr_ae (Eventually.of_forall fun t => ?_)
   have s : c3_X ((((2*N+1 : ℕ) : ℝ)*pi*θ : ℝ)*I) * (G t*eChar (-(N : ℤ)) t)=(g t : ℂ)*c3_X
     (((((2*N+1 : ℕ) : ℝ)*pi*(θ-t) : ℝ) : ℂ)*I):=by
    simp only [G,eChar];rw [mul_assoc (g t : ℂ),←Complex.exp_add,
     ←mul_left_comm (g t : ℂ),←Complex.exp_add];congr 2;push_cast;ring
   change g t*sn N t=(c3_X _*(G t*eChar _ t)).im
   rw [s,mul_im,ofReal_re,ofReal_im,exp_mul_I_im,zero_mul,add_zero]
  have : Fact ((0 : ℝ)<1):=⟨zero_lt_one⟩
  have e : volume.restrict (Ioc (0 : ℝ) 1)=c3_U:=Measure.restrict_congr_set Ico_ae_eq_Ioc.symm
  have m : MemLp G 2 (volume.restrict (Ioc (0 : ℝ) 1)):=by
   rw [e];exact (memLp_top_of_bound p B (Eventually.of_forall q)).mono_exponent le_top
  have n:=((hasSum_sq_fourierCoeffOn zero_lt_one m).summable.comp_injective
   Int.ofNat_injective).tendsto_atTop_zero
  have h1 : Tendsto (fun N : ℕ => ‖∫ t,G t*eChar (-(N : ℤ)) t ∂c3_U‖)
   atTop (nhds 0):=(sqrt_zero▸(continuous_sqrt.tendsto 0).comp n).congr
   fun N=>by
    dsimp only [Function.comp_def];rw [sqrt_sq (norm_nonneg _),fourierCoeffOn_eq_integral]
    simp only [sub_zero,div_one,one_smul,smul_eq_mul,integral_of_le zero_le_one,e]
    exact congrArg norm (integral_congr_ae (Eventually.of_forall fun t=>by
     dsimp only;rw [mul_comm,fourier_coe_apply,eChar];congr 2
     simp only [Int.ofNat_eq_natCast];push_cast;ring))
  simp_rw [r]
  exact squeeze_zero_norm (fun N=>by
   rw [norm_eq_abs];exact (abs_im_le_norm _).trans
    (by rw [norm_mul,norm_exp_ofReal_mul_I,one_mul])) h1
 rw [Metric.tendsto_atTop];intro ε hε;let gK (K : ℕ) (t : ℝ) : ℝ:=if |h t|≤(K : ℝ) then h t else 0
 have b : ∀ K,AEStronglyMeasurable (gK K) c3_U:=fun K =>
  (hh.1.stronglyMeasurable_mk.measurable.ite
   (measurableSet_le (continuous_abs.measurable.comp hh.1.stronglyMeasurable_mk.measurable)
    (measurable_const (a:=(K : ℝ)))) (measurable_const (a:=(0 : ℝ)))).aestronglyMeasurable.congr
   (hh.1.ae_eq_mk.mono fun t ht=>by dsimp only [gK,Function.comp_def];rw [ht])
 have i : ∀ K t,|gK K t|≤K:=fun K t=>by dsimp only [gK];split_ifs with c;exacts [c,by simp]
 have j : Tendsto (fun K : ℕ => ∫ t,|h t-gK K t| ∂c3_U) atTop (nhds (∫ _t,(0 : ℝ) ∂c3_U)):=
  tendsto_integral_of_dominated_convergence (fun t => |h t|) (fun K=>(hh.1.sub (b K)).norm) hh.norm
   (fun _=>Eventually.of_forall fun t=>by dsimp only [gK];split_ifs <;> simp [abs_nonneg])
   (Eventually.of_forall fun t=>tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨ceil |h t|,fun K hK=>by
     dsimp only [gK];rw [if_pos ((le_ceil _).trans (by exact_mod_cast hK)),sub_self,abs_zero]⟩))
 rw [integral_zero] at j
 rcases (Metric.tendsto_atTop.mp j) (ε/2) (half_pos hε) with ⟨K,hK⟩
 have u : (∫ t,|h t-gK K t| ∂c3_U)<ε/2:=by
  simpa [Real.dist_eq,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)] using hK K le_rfl
 rcases (Metric.tendsto_atTop.mp (l (gK K) K (b K) (i K))) (ε/2) (half_pos hε) with ⟨N₀,hN₀⟩
 have d : Integrable (gK K) c3_U:=(integrable_const (K : ℝ)).mono' (b K)
   (Eventually.of_forall fun t=>(norm_eq_abs _).trans_le (i K t))
 refine ⟨N₀,fun N hN => ?_⟩
 have v:=hN₀ N hN;rw [Real.dist_eq,sub_zero] at v ⊢
 have hd : |∫ t,(h t-gK K t)*sn N t ∂c3_U|≤∫ t,|h t-gK K t| ∂c3_U:=
  (norm_eq_abs _▸norm_integral_le_integral_norm _).trans
   (integral_mono_ae (k N (hh.sub d)).norm (hh.sub d).norm (Eventually.of_forall fun t=>by
     simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)))
 have o : (∫ t,h t*sn N t ∂c3_U)-∫ t,gK K t*sn N t ∂c3_U =∫ t,(h t-gK K t)*sn N t ∂c3_U:=by
  simp_rw [sub_mul];exact (integral_sub (k N hh) (k N d)).symm
 linarith [o▸abs_sub_abs_le_abs_sub (∫ t,h t*sn N t ∂c3_U) (∫ t,gK K t*sn N t ∂c3_U)]
private lemma c3_g (N : ℕ) (u : ℝ) (a : sin (pi * u) ≠ 0) :
 1 + 2 * (∑ n ∈ Finset.Icc 1 N, cos (2 * pi * (n : ℝ) * u)) =
  sin (((2 * N + 1 : ℕ) : ℝ) * pi * u) / sin (pi * u) := by
 rw [eq_div_iff a];induction N with
 | zero=>simp
 | succ m ih =>
  rw [c3_a,sum_insert (by simp)]
  have : 2*cos (2*pi*((m+1 : ℕ) : ℝ)*u)*sin (pi*u) =sin (2*pi*((m+1 : ℕ) : ℝ)*u+pi*u) -
    sin (2*pi*((m+1 : ℕ) : ℝ)*u-pi*u):=by
   rw [sin_add,sin_sub];ring
  rw [show ((2*(m+1)+1 : ℕ) : ℝ)*pi*u =2*pi*((m+1 : ℕ) : ℝ)*u+pi*u by push_cast;ring]
  rw [show ((2*m+1 : ℕ) : ℝ)*pi*u =2*pi*((m+1 : ℕ) : ℝ)*u-pi*u by push_cast;ring] at ih;linarith
private lemma c3_h (N : ℕ) (θ : ℝ) : (∫ t : ℝ, (1 + 2 * ∑ n ∈ Finset.Icc 1 N,
  cos (2 * pi * (n : ℝ) * (θ - t))) ∂c3_U) = 1 := by
 have hc : ∀ n : ℕ,1≤n→(∫ t,cos (2*pi*(n : ℝ)*(θ-t)) ∂c3_U)=0:=fun n hn=>by
  have b : (fun t=>cos (2*pi*(n : ℝ)*(θ-t)))=fun t =>
   reCLM (c3_X ((2*pi*(n : ℝ)*θ : ℝ)*I) * eChar (-(n : ℤ)) t):=funext fun t=>by
   simp only [eChar,Complex.reCLM_apply,←Complex.exp_add,←exp_mul_I_re];congr 2;push_cast;ring
  rw [b,reCLM.integral_comp_comm
   ((((eChar_continuous _).const_mul _).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Set.Ico_subset_Icc_self),
   integral_const_mul,eChar_integral,if_neg (by omega),mul_zero,map_zero]
 have a : ∀ n∈Finset.Icc 1 N,Integrable (fun t=>cos (2*pi*(n : ℝ)*(θ-t))) c3_U:=fun n _ =>
  ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
   isCompact_Icc).mono_set Set.Ico_subset_Icc_self
 rw [integral_add (integrable_const 1) ((integrable_finsetSum _ a).const_mul 2),
  integral_const_mul,integral_finsetSum _ a,
  Finset.sum_eq_zero fun n hn=>hc n (Finset.mem_Icc.mp hn).1]
 simp [measureReal_def]
private lemma c3_i : (31 / 10 : ℝ) < pi := by
 have hc : 1-2*sin (pi/12)^2=sqrt 3/2:=by
  rw [show 1-2*sin (pi/12)^2=cos (pi/6) by
   rw [show pi/6=2*(pi/12) by ring,cos_two_mul',cos_sq'];ring,
   cos_pi_div_six]
 have h3 : sqrt 3<6239/3600:=by
  nlinarith only [sq_sqrt (show (0 : ℝ)≤3 by norm_num),sqrt_nonneg 3]
 have hs : (31/120 : ℝ)<sin (pi/12):=by
  nlinarith [sin_pos_of_pos_of_lt_pi (by positivity : 0<pi/12) (by linarith [pi_pos])]
 linarith [sin_le (by positivity : 0≤pi/12)]
private lemma c3_j {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 2 : ℝ)) = (sqrt x)⁻¹ := by
 rw [rpow_neg hx,sqrt_eq_rpow]
private lemma c3_k {N : ℕ} : (1 / (4 * (N : ℝ))) ^ (-(1 / 2 : ℝ)) = 2 * sqrt (N : ℝ) := by
 rw [c3_j (by positivity),one_div,sqrt_inv,inv_inv,
  sqrt_mul (by norm_num),show (4 : ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]
private lemma c3_l {f k : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (1 / 4))
 (hk : ContinuousOn k (Icc 0 (1 / 4))) :
 IntervalIntegrable (fun u => f u * k u) volume 0 (1 / 4) := by
 rcases isCompact_Icc.exists_bound_of_continuousOn hk with ⟨B,hB⟩
 rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hf ⊢
 exact (hf.norm.mul_const (max B 0)).mono'
  (hf.1.mul ((hk.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
  ((ae_restrict_mem measurableSet_Ioc).mono fun u hu=>by
   rw [norm_mul];exact mul_le_mul_of_nonneg_left
    ((hB u ⟨hu.1.le,hu.2⟩).trans (le_max_left _ _)) (norm_nonneg _))
private lemma c3_m {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (d : a ≤ b) (hb : b ≤ 1)
 (hg : IntervalIntegrable g volume a b) (e : ∀ t ∈ Ioo a b, f t = g t)
 (hz : ∀ t ∈ unitIco, t ∉ Ioo a b → f t = 0) :
 Integrable f c3_U ∧ (∫ t, f t ∂c3_U) = ∫ t in a..b, g t := by
 have i : IntegrableOn f (Ioo a b):=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le d).mp hg).congr_fun
   (fun t ht=>(e t ht).symm) measurableSet_Ioo
 have c : (Ioo a b).indicator f =ᵐ[c3_U] f:=
  (ae_restrict_mem measurableSet_unitIco).mono fun t ht=>by
   by_cases h : t∈Ioo a b
   · exact indicator_of_mem h f
   · rw [indicator_of_notMem h,hz t ht h]
 refine ⟨((integrable_indicator_iff measurableSet_Ioo).mpr i).restrict.congr c,?_⟩
 rw [←integral_congr_ae c,integral_indicator measurableSet_Ioo,
  Measure.restrict_restrict measurableSet_Ioo,
  Set.inter_eq_self_of_subset_left (show Ioo a b⊆unitIco from fun t ht =>
   ⟨ha.trans ht.1.le,ht.2.trans_le hb⟩),
  setIntegral_congr_fun measurableSet_Ioo e,
  ←integral_Ioc_eq_integral_Ioo,←integral_of_le d]
private lemma c3_n {N : ℕ} (l : (64 : ℝ) ≤ (N : ℝ)) {ε : ℝ}
 (w : 0 < ε) (m : ε < 1 / (512 * (N : ℝ))) {v : ℝ}
 (hv : v ∈ Icc (1 / (8 * (N : ℝ))) (1 / (4 * (N : ℝ)))) :
 let d : ℝ := 1/(2*(N : ℝ)+1);let φ : ℝ→ℝ:=fun u=>(sin (pi*(ε+u)))⁻¹
 (N : ℝ)*sqrt (N : ℝ)/8≤(v^(-(1/2 : ℝ))*φ v-(v+d)^(-(1/2 : ℝ))*φ (v+d)) *
   sin (((2*N+1 : ℕ) : ℝ)*pi*(ε+v)):=by
 intro d φ
 have n : (0 : ℝ)<(N : ℝ):=by linarith
 have o : 1/(3*(N : ℝ))≤d:=one_div_le_one_div_of_le (by positivity) (by linarith)
 have p : d≤1/(2*(N : ℝ)):=one_div_le_one_div_of_le (by positivity) (by linarith)
 have h : ε<1/32768:=lt_of_lt_of_le m
  (one_div_le_one_div_of_le (by norm_num) (show (32768 : ℝ)≤512*(N : ℝ) by linarith))
 have e : ∀ u∈Icc (0 : ℝ) (1/4),0<sin (pi*(ε+u)):=fun u hu =>
  sin_pos_of_pos_of_lt_pi (by nlinarith only [w,h,pi_pos,hu.1]) (by nlinarith only [w,h,pi_pos,
   hu.2])
 have b : 0<v:=lt_of_lt_of_le (by positivity) hv.1
 have f : v≤1/256:=le_trans hv.2 (one_div_le_one_div_of_le (by norm_num) (by linarith))
 have h1 : 2*sqrt (N : ℝ)≤v^(-(1/2 : ℝ)):=c3_k▸rpow_le_rpow_of_nonpos b hv.2 (by norm_num)
 have i : 4/(9*(N : ℝ))≤v+d:=by
  have : 4/(9*(N : ℝ))≤1/(8*(N : ℝ))+1/(3*(N : ℝ)):=by field_simp;linarith
  linarith [hv.1]
 have h2 : (v+d)^(-(1/2 : ℝ))≤(3/2 : ℝ)*sqrt (N : ℝ):=by
  refine le_trans (rpow_le_rpow_of_nonpos (by positivity) i (by norm_num)) (le_of_eq ?_)
  rw [c3_j (by positivity),sqrt_div (by norm_num),inv_div,
   sqrt_mul (by norm_num),show (9 : ℝ)=3^2 by norm_num,sqrt_sq (by norm_num),
   show (4 : ℝ)=2^2 by norm_num,sqrt_sq (by norm_num),mul_div_right_comm]
 have a : ε+v≤129/(512*(N : ℝ)):=by
  have : 1/(512*(N : ℝ))+1/(4*(N : ℝ))=129/(512*(N : ℝ)):=by field_simp;ring
  linarith [hv.2]
 have q : (N : ℝ)/2≤φ v:=by
  have hs : sin (pi*(ε+v))≤2/(N : ℝ):=
   (sin_le (by positivity)).trans ((mul_le_mul_of_nonneg_left a pi_pos.le).trans (by
     rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith only [n,pi_lt_four_aux]))
  simpa using inv_anti₀ (e v ⟨b.le,by linarith⟩) hs
 have r : v+d≤1/4:=by
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<128) (by linarith : (128 : ℝ)≤2*N)]
 have c : φ (v+d)≤φ v:=inv_anti₀ (e v ⟨b.le,by linarith⟩)
  (sin_le_sin_of_le_of_le_pi_div_two (by nlinarith only [w,b,pi_pos])
   (by nlinarith only [r,h,pi_pos]) (by nlinarith only [pi_pos,show (0 : ℝ)<d by positivity]))
 have j : (N : ℝ)*sqrt (N : ℝ)/4≤v^(-(1/2 : ℝ))*φ v-(v+d)^(-(1/2 : ℝ))*φ (v+d):=by
  nlinarith [rpow_nonneg (show 0≤v+d by positivity) (-(1/2 : ℝ)),sqrt_nonneg N]
 set α : ℝ:=((2*N+1 : ℕ) : ℝ)*pi*(ε+v)
 have k : pi/4≤α:=by
  have : (1/4 : ℝ)≤((2*N+1 : ℕ) : ℝ)*(ε+v):=
   (show (1/4 : ℝ)=2*(N : ℝ)*(1/(8*(N : ℝ))) by field_simp;ring).trans_le
    (mul_le_mul (by push_cast;linarith) (by linarith [hv.1]) (by positivity) (by positivity))
  dsimp only [α];nlinarith only [this,pi_pos]
 have s : α≤3*pi/4:=by
  have : ((2*N+1 : ℕ) : ℝ)*(ε+v)≤3/4:=(mul_le_mul_of_nonneg_left a (by positivity)).trans
    (by rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)];push_cast;linarith)
  dsimp only [α];nlinarith only [this,pi_pos]
 have g : (1/2 : ℝ)≤sin (pi/4):=by
  rw [sin_pi_div_four];nlinarith only [sq_sqrt (zero_le_two),sqrt_nonneg 2]
 have t : (1/2 : ℝ)≤sin α:=by
  rcases le_total α (pi/2) with hm | hm
  · exact g.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) hm k)
  · rw [←sin_pi_sub]
    exact g.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
 nlinarith only [j,t,show 0≤(N : ℝ)*sqrt (N : ℝ)/4 by positivity]
private lemma c3_o1 {N : ℕ} (H : (64 : ℝ) ≤ (N : ℝ)) {ε : ℝ}
 (a8 : 1 / (1024 * (N : ℝ)) < ε) (Z : ε < 1 / (512 * (N : ℝ))) :
 |∫ u in (0 : ℝ)..(1 / 4),
  sin (((2 * N + 1 : ℕ) : ℝ) * pi * (ε + u)) / sin (pi * (ε + u))| ≤ 400 := by
 let ω : ℝ := ((2 * N + 1 : ℕ) : ℝ) * pi; let K : ℝ → ℝ := fun v => sin (ω * v) / sin (pi * v)
 have a1 : (0 : ℝ)<(N : ℝ):=by linarith
 have J : 0<ω:=by positivity
 have Q : 0<ε:=lt_trans (by positivity) a8
 have a9 : ε<1/32768:=lt_of_lt_of_le Z (one_div_le_one_div_of_le (by norm_num) (by linarith))
 let W : ℝ→ℝ:=fun u=>(1-cos (ω*(ε+u)))/ω
 have L : ∀ u : ℝ,HasDerivAt W (sin (ω*(ε+u))) u:=fun u=>by
  have h1 : HasDerivAt (fun x=>ω*(ε+x)) ω u:=by
   simpa using ((hasDerivAt_id u).const_add ε).const_mul ω
  have h2:=(h1.cos.const_sub 1).div_const ω
  exact h2.congr_deriv (by have:=J.ne';field_simp)
 have i : ∀ u : ℝ,0≤W u:=fun u =>
  div_nonneg (by linarith [(abs_le.mp (abs_cos_le_one (ω*(ε+u)))).2]) J.le
 have j : ∀ u : ℝ,W u≤2/ω:=fun u =>
  div_le_div_of_nonneg_right (by linarith [(abs_le.mp (abs_cos_le_one (ω*(ε+u)))).1]) J.le
 let φ : ℝ→ℝ:=fun u=>(sin (pi*(ε+u)))⁻¹
 let φ' : ℝ→ℝ:=fun u =>
  -(pi*cos (pi*(ε+u))/sin (pi*(ε+u))^2)
 have c : ∀ u∈Icc (0 : ℝ) (1/4),0<sin (pi*(ε+u)):=fun u hu =>
  sin_pos_of_pos_of_lt_pi (by nlinarith only [Q,a9,pi_pos,hu.1]) (by nlinarith only [Q,a9,pi_pos,
   hu.2])
 have y : ∀ u∈Icc (0 : ℝ) (1/4),HasDerivAt φ (φ' u) u:=fun u hu=>by
  have h1 : HasDerivAt (fun x=>pi*(ε+x)) pi u:=by
   simpa using ((hasDerivAt_id u).const_add ε).const_mul pi
  exact (h1.sin.inv (c u hu).ne').congr_deriv (by simp [φ'];ring)
 have h : ∀ u∈Icc (0 : ℝ) (1/4),φ' u≤0:=fun u hu =>
  neg_nonpos.mpr (div_nonneg (mul_nonneg pi_pos.le (cos_nonneg_of_mem_Icc ⟨by
    nlinarith only [Q,a9,pi_pos,hu.1], by nlinarith only [Q,a9,pi_pos,hu.2]⟩)) (sq_nonneg _))
 have m : ContinuousOn φ' (Icc 0 (1/4)):=
  ((continuousOn_const.mul (continuous_cos.comp (by fun_prop)).continuousOn).div
   ((continuous_sin.comp (by fun_prop)).pow 2).continuousOn
   fun u hu=>pow_ne_zero 2 (c u hu).ne').neg
 have z:=integral_mul_deriv_eq_deriv_mul (a:=(0 : ℝ)) (b:=1/4)
  (fun u hu=>y u (by rwa [uIcc_of_le (by norm_num)] at hu))
  (fun u _=>L u)
  (m.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
 have M : (∫ u in (0 : ℝ)..(1/4),K (ε+u)) =
  φ (1/4)*W (1/4)-φ 0*W 0+∫ u in (0 : ℝ)..(1/4),(-φ' u)*W u:=by
  have h1 : (∫ u in (0 : ℝ)..(1/4),K (ε+u)) =∫ u in (0 : ℝ)..(1/4),φ u*sin (ω*(ε+u)):=
   integral_congr fun u _=>by simp [K,φ,div_eq_mul_inv,mul_comm]
  have h2 : -(∫ u in (0 : ℝ)..(1/4),φ' u*W u) =∫ u in (0 : ℝ)..(1/4),(-φ' u)*W u:=by
   simp_rw [neg_mul,intervalIntegral.integral_neg]
  linarith
 have aa : 0≤∫ u in (0 : ℝ)..(1/4),(-φ' u)*W u:=
  intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
   mul_nonneg (neg_nonneg.mpr (h u hu)) (i u)
 have ab : (∫ u in (0 : ℝ)..(1/4),(-φ' u)*W u)≤(2/ω)*(φ 0-φ (1/4)):=by
  have T:=integral_eq_sub_of_hasDerivAt (f:=φ) (f':=φ') (a:=0) (b:=1/4)
   (fun u hu=>y u (by rwa [uIcc_of_le (by norm_num)] at hu))
   (m.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  calc _≤∫ u in (0 : ℝ)..(1/4),(-φ' u)*(2/ω):=integral_mono_on (by norm_num)
         ((m.neg.mul (Continuous.continuousOn (by fun_prop))).mono
          (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
         ((m.neg.mul continuousOn_const).mono
          (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
         fun u hu=>mul_le_mul_of_nonneg_left (j u) (neg_nonneg.mpr (h u hu))
       _=(2/ω)*(φ 0-φ (1/4)):=by
        rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_neg,T];ring
 have r : 0<φ 0:=inv_pos.mpr (c 0 ⟨le_rfl,by norm_num⟩)
 have A : 0<φ (1/4):=inv_pos.mpr (c (1/4) ⟨by norm_num,le_rfl⟩)
 have a2 : (2/ω)*φ 0≤400:=by
  have hs : 2*ε≤sin (pi*ε):=sin_pi_ge_of_sym Q le_rfl (by linarith)
  have h1 : φ 0≤(2*ε)⁻¹:=by simpa only [φ,add_zero] using inv_anti₀ (by positivity) hs
  have h2 : (2*ε)⁻¹≤512*(N : ℝ):=by
   rw [←one_div,div_le_iff₀ (by positivity)]
   have:=(div_lt_iff₀ (by positivity)).mp a8;linarith
  have h3 : 2/ω≤1/(3*(N : ℝ)):=by
   rw [div_le_div_iff₀ J (by positivity)]
   have : (2*(N : ℝ))*3≤((2*N+1 : ℕ) : ℝ)*pi:=by push_cast;nlinarith only [a1,c3_i]
   linarith
  calc (2/ω)*φ 0≤(1/(3*(N : ℝ)))*(512*(N : ℝ)):=mul_le_mul h3 (le_trans h1 h2) r.le (by positivity)
       _=512/3:=by field_simp
       _≤400:=by norm_num
 have h1 : φ (1/4)*W (1/4)≤(2/ω)*φ (1/4):=by
  rw [mul_comm];exact mul_le_mul_of_nonneg_right (j _) A.le
 have h2 : φ 0*W 0≤(2/ω)*φ 0:=by rw [mul_comm];exact mul_le_mul_of_nonneg_right (j _) r.le
 rw [M,abs_le]
 exact ⟨by
  linarith [mul_nonneg (i (1/4)) A.le],
  by
   linarith [mul_nonneg (i 0) r.le]⟩
private lemma c3_oa {N : ℕ} (H : (64 : ℝ) ≤ (N : ℝ)) {ε : ℝ} (Q : 0 < ε)
 (Z : ε < 1 / (512 * (N : ℝ))) (J : 0 < ((2 * N + 1 : ℕ) : ℝ) * pi)
 (O : 0 < (1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
 (o : 1 / (4 * (N : ℝ)) < (1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) - ε)
 (g : 0 < (1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) - ε)
 (e : 2 * ((1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) - ε < 1 / 4)
 (k : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 / 4 →
  v ^ (-(1 / 2 : ℝ)) * (sin (pi * (ε + v)))⁻¹ ≤ u ^ (-(1 / 2 : ℝ)) * (sin (pi * (ε + u)))⁻¹)
 (n : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 / 4 → IntervalIntegrable
  (fun u => (u ^ (-(1 / 2 : ℝ)) * (sin (pi * (ε + u)))⁻¹) *
   sin (((2 * N + 1 : ℕ) : ℝ) * pi * (ε + u))) volume p q) :
 sqrt (N : ℝ) / 64 ≤
  (∫ u in (0 : ℝ)..((1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) - ε),
   (u ^ (-(1 / 2 : ℝ)) * (sin (pi * (ε + u)))⁻¹) * sin (((2 * N + 1 : ℕ) : ℝ) * pi * (ε + u))) +
  ∫ u in ((1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ))..(2 * ((1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) - ε),
   (u ^ (-(1 / 2 : ℝ)) * (sin (pi * (ε + u)))⁻¹) *
    sin (((2 * N + 1 : ℕ) : ℝ) * pi * (ε + u)) := by
 let ω : ℝ := ((2 * N + 1 : ℕ) : ℝ) * pi
 let φ : ℝ → ℝ := fun u => (sin (pi * (ε + u)))⁻¹
 set d : ℝ := 1 / ((2 * N + 1 : ℕ) : ℝ)
 set u₀ : ℝ := d - ε; set u₁ : ℝ := 2 * d - ε
 let ψ : ℝ → ℝ := fun u => u ^ (-(1 / 2 : ℝ)) * φ u
 have ah : (∫ u in d..u₁,ψ u*sin (ω*(ε+u))) =∫ v in (0 : ℝ)..u₀,-(ψ (v+d)*sin (ω*(ε+v))):=by
  have hc:=intervalIntegral.integral_comp_add_right (fun u=>ψ u*sin (ω*(ε+u))) d (a:=0) (b:=u₀)
  rw [zero_add,show u₀+d=u₁ by simp [u₀,u₁];ring] at hc
  rw [←hc]
  refine integral_congr fun v _ => ?_
  have P : ω*(ε+(v+d))=ω*(ε+v)+pi:=by
   simp only [ω,d];have : ((2*N+1 : ℕ) : ℝ)≠0:=by positivity
   field_simp;ring
  rw [P,sin_add_pi,mul_neg]
 have a6 : IntervalIntegrable (fun v => -(ψ (v+d)*sin (ω*(ε+v)))) volume 0 u₀:=by
  have hc:=(n d u₁ O.le (by linarith) e.le).comp_add_right d
  rw [show d-d=0 by ring,show u₁-d=u₀ by simp [u₀,u₁];ring] at hc
  exact hc.congr fun v _=>by
   have P : ω*(ε+(v+d))=ω*(ε+v)+pi:=by
    simp only [ω,d];have : ((2*N+1 : ℕ) : ℝ)≠0:=by positivity
    field_simp;ring
   rw [P,sin_add_pi,mul_neg]
 rw [ah,←intervalIntegral.integral_add (n 0 u₀ le_rfl g.le (by linarith)) a6]
 have ai : ∀ v∈Ioc (0 : ℝ) u₀,0≤ψ v*sin (ω*(ε+v))+-(ψ (v+d)*sin (ω*(ε+v))):=by
  intro v hv
  have hs : 0≤sin (ω*(ε+v)):=sin_nonneg_of_nonneg_of_le_pi (by have:=hv.1;positivity) (by
    have : ω*(ε+u₀)=pi:=by
     simp only [ω,u₀,d];have : ((2*N+1 : ℕ) : ℝ)≠0:=by positivity
     field_simp;ring
    nlinarith only [this,J,O,hv.2])
  have a4:=k v (v+d) hv.1 (by linarith only [O]) (by linarith [hv.2])
  rw [← neg_mul, ← add_mul, ← sub_eq_add_neg]; exact mul_nonneg (sub_nonneg.mpr a4) hs
 set p : ℝ:=1/(8*(N : ℝ));set q : ℝ:=1/(4*(N : ℝ))
 have D : p≤q:=one_div_le_one_div_of_le (by positivity) (by linarith)
 have X : ∀ v∈Icc p q,(N : ℝ)*sqrt (N : ℝ)/8≤ψ v*sin (ω*(ε+v))+-(ψ (v+d)*sin (ω*(ε+v))):=by
  intro v hv;have aj:=c3_n H Q Z hv
  have M : (ψ v-ψ (v+d))*sin (ω*(ε+v)) =ψ v*sin (ω*(ε+v))+-(ψ (v+d)*sin (ω*(ε+v))):=by ring
  rw [←M];simpa only [ψ,φ,ω,d,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using aj
 have a7:=(intervalIntegrable_iff_integrableOn_Ioc_of_le g.le).mp
  ((n 0 u₀ le_rfl g.le (by linarith)).add a6)
 have E : Ioc p q⊆Ioc 0 u₀:=fun v hv =>
  ⟨lt_trans (by positivity) hv.1,le_trans hv.2 o.le⟩
 calc sqrt (N : ℝ)/64=(q-p)*((N : ℝ)*sqrt (N : ℝ)/8):=by
       simp only [p,q];field_simp;ring
      _=∫ _v in p..q,(N : ℝ)*sqrt (N : ℝ)/8:=by rw [intervalIntegral.integral_const,smul_eq_mul]
      _≤∫ v in p..q,(ψ v*sin (ω*(ε+v)) + -(ψ (v+d)*sin (ω*(ε+v)))):=
       integral_mono_on D intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le D).mpr (a7.mono_set E))
        X
      _≤_:=by
       rw [integral_of_le D,integral_of_le g.le]
       exact setIntegral_mono_set a7 ((ae_restrict_mem measurableSet_Ioc).mono ai)
        (Eventually.of_forall E)
private lemma c3_o {N : ℕ} (H : (64 : ℝ) ≤ (N : ℝ)) {ε : ℝ}
 (a8 : 1 / (1024 * (N : ℝ)) < ε) (Z : ε < 1 / (512 * (N : ℝ)))
 (a0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 (1 / 4)) :
 let ω : ℝ := ((2*N+1 : ℕ) : ℝ)*pi;let K : ℝ→ℝ:=fun v=>sin (ω*v)/sin (pi*v)
 |∫ u in (0 : ℝ)..(1/4),K (ε+u)|≤400∧
  sqrt (N : ℝ)/128≤∫ u in (0 : ℝ)..(1/4),u^(-(1/2 : ℝ))*K (ε+u):=by
 intro ω K
 have a1 : (0 : ℝ)<(N : ℝ):=by linarith
 have J : 0<ω:=by positivity
 have Q : 0<ε:=lt_trans (by positivity) a8
 have a9 : ε<1/32768:=lt_of_lt_of_le Z (one_div_le_one_div_of_le (by norm_num) (by linarith))
 let W : ℝ→ℝ:=fun u=>(1-cos (ω*(ε+u)))/ω
 have L : ∀ u : ℝ,HasDerivAt W (sin (ω*(ε+u))) u:=fun u=>by
  have h1 : HasDerivAt (fun x=>ω*(ε+x)) ω u:=by
   simpa using ((hasDerivAt_id u).const_add ε).const_mul ω
  have h2:=(h1.cos.const_sub 1).div_const ω
  exact h2.congr_deriv (by have:=J.ne';field_simp)
 have i : ∀ u : ℝ,0≤W u:=fun u =>
  div_nonneg (by linarith [(abs_le.mp (abs_cos_le_one (ω*(ε+u)))).2]) J.le
 have j : ∀ u : ℝ,W u≤2/ω:=fun u =>
  div_le_div_of_nonneg_right (by linarith [(abs_le.mp (abs_cos_le_one (ω*(ε+u)))).1]) J.le
 let φ : ℝ→ℝ:=fun u=>(sin (pi*(ε+u)))⁻¹
 let φ' : ℝ→ℝ:=fun u =>
  -(pi*cos (pi*(ε+u))/sin (pi*(ε+u))^2)
 have c : ∀ u∈Icc (0 : ℝ) (1/4),0<sin (pi*(ε+u)):=fun u hu =>
  sin_pos_of_pos_of_lt_pi (by nlinarith only [Q,a9,pi_pos,hu.1]) (by nlinarith only [Q,a9,pi_pos,
   hu.2])
 have y : ∀ u∈Icc (0 : ℝ) (1/4),HasDerivAt φ (φ' u) u:=fun u hu=>by
  have h1 : HasDerivAt (fun x=>pi*(ε+x)) pi u:=by
   simpa using ((hasDerivAt_id u).const_add ε).const_mul pi
  exact (h1.sin.inv (c u hu).ne').congr_deriv (by simp [φ'];ring)
 have h : ∀ u∈Icc (0 : ℝ) (1/4),φ' u≤0:=fun u hu =>
  neg_nonpos.mpr (div_nonneg (mul_nonneg pi_pos.le (cos_nonneg_of_mem_Icc ⟨by
    nlinarith only [Q,a9,pi_pos,hu.1], by nlinarith only [Q,a9,pi_pos,hu.2]⟩)) (sq_nonneg _))
 have R : |∫ u in (0 : ℝ)..(1 / 4), K (ε + u)| ≤ 400 := c3_o1 H a8 Z
 set d : ℝ:=1/((2*N+1 : ℕ) : ℝ)
 have O : 0<d:=by positivity
 have ac : d<1/(2*(N : ℝ)):=one_div_lt_one_div_of_lt (by positivity) (by push_cast;linarith)
 have ad : 1/(3*(N : ℝ))<d:=one_div_lt_one_div_of_lt (by positivity) (by push_cast;linarith)
 set u₀ : ℝ:=d-ε;set u₁ : ℝ:=2*d-ε
 have o : 1/(4*(N : ℝ))<u₀:=by
  have h1 : 1/(4*(N : ℝ))+1/(512*(N : ℝ))=129/(512*(N : ℝ)):=by field_simp;ring
  have h2 : 129/(512*(N : ℝ))<1/(3*(N : ℝ)):=by
   rw [div_lt_div_iff₀ (by positivity) (by positivity)];linarith
  linarith
 have g : 0<u₀:=lt_trans (by positivity) o
 have e : u₁<1/4:=by
  have : 1/(N : ℝ)≤1/64:=one_div_le_one_div_of_le (by norm_num) H
  have al : 2*(1/(2*(N : ℝ)))=1/(N : ℝ):=by field_simp
  have : 2*d<1/(N : ℝ):=by linarith
  linarith
 let ψ : ℝ→ℝ:=fun u=>u^(-(1/2 : ℝ))*φ u
 have B : ∀ u∈Ioc (0 : ℝ) (1/4),0≤ψ u:=fun u hu =>
  mul_nonneg (rpow_nonneg hu.1.le _) (inv_pos.mpr (c u ⟨hu.1.le,hu.2⟩)).le
 have k : ∀ u v : ℝ,0<u→u≤v→v≤1/4→ψ v≤ψ u:=fun u v hu huv hv=>by
  refine mul_le_mul (rpow_le_rpow_of_nonpos hu huv (by norm_num))
   (inv_anti₀ (c u ⟨hu.le,le_trans huv hv⟩)
    (sin_le_sin_of_le_of_le_pi_div_two (by nlinarith only [Q,hu,pi_pos])
     (by nlinarith only [a9,hv,pi_pos]) (by nlinarith only [huv,pi_pos])))
   (inv_pos.mpr (c v ⟨(lt_of_lt_of_le hu huv).le,hv⟩)).le (rpow_nonneg hu.le _)
 have n : ∀ p q : ℝ,0≤p→p≤q→q≤1/4→IntervalIntegrable (fun u=>ψ u*sin (ω*(ε+u))) volume p q:=by
  intro p q hp D hq
  have af : ContinuousOn (fun u=>K (ε+u)) (Icc 0 (1/4)):=
   (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
    fun u hu=>(c u hu).ne'
  refine ((c3_l a0 af).congr fun u _=>by dsimp only [ψ,φ,K];ring).mono_set ?_
  rw [uIcc_of_le D,uIcc_of_le (by norm_num)]
  exact fun x hx=>⟨hp.trans hx.1,hx.2.trans hq⟩
 have s : 0≤∫ u in u₁..(1/4),ψ u*sin (ω*(ε+u)):=by
  have l : 0<u₁:=by linarith
  let ψ' : ℝ→ℝ:=fun u =>
   (-(1/2 : ℝ)*u^(-(3/2 : ℝ)))*φ u+u^(-(1/2 : ℝ))*φ' u
  have ag : ∀ u∈Icc u₁ (1/4),HasDerivAt ψ (ψ' u) u:=fun u hu =>
   ((hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le l hu.1).ne')).congr_deriv
    (by norm_num)).mul (y u ⟨(lt_of_lt_of_le l hu.1).le,hu.2⟩)
  have U : ContinuousOn ψ' (Icc u₁ (1/4)):=by
   have a3 : ∀ u∈Icc u₁ (1/4),u≠0:=fun u hu=>(lt_of_lt_of_le l hu.1).ne'
   refine (((continuousOn_const.mul (continuousOn_id.rpow_const fun u hu=>Or.inl (a3 u
    hu)))).mul ((continuous_sin.comp (by fun_prop)).continuousOn.inv₀
     fun u hu=>(c u ⟨by linarith [hu.1],hu.2⟩).ne')).add
    ((continuousOn_id.rpow_const fun u hu=>Or.inl (a3 u hu)).mul
     (((continuousOn_const.mul (continuous_cos.comp (by fun_prop)).continuousOn).div
      ((continuous_sin.comp (by fun_prop)).pow 2).continuousOn
      fun u hu=>pow_ne_zero 2 (c u ⟨by linarith [hu.1],hu.2⟩).ne').neg))
  have z:=integral_mul_deriv_eq_deriv_mul (a:=u₁) (b:=1/4)
   (fun u hu=>ag u (by rwa [uIcc_of_le e.le] at hu))
   (fun u _=>L u)
   (U.mono (by rw [uIcc_of_le e.le])).intervalIntegrable
   ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
  have V : W u₁=0:=by
   have : ω*(ε+u₁)=2*pi:=by
    simp only [ω,u₁,d];have : ((2*N+1 : ℕ) : ℝ)≠0:=by positivity
    field_simp;ring
   simp [W,this]
  rw [z,V,mul_zero,sub_zero]
  have h1 : 0≤ψ (1/4)*W (1/4):=mul_nonneg (B (1/4) ⟨by norm_num,le_rfl⟩) (i _)
  have h2 : (∫ u in u₁..(1/4),ψ' u*W u)≤0:=by
   rw [←neg_nonneg,←intervalIntegral.integral_neg]
   refine intervalIntegral.integral_nonneg e.le fun u hu=>neg_nonneg.mpr ?_
   exact mul_nonpos_of_nonpos_of_nonneg (add_nonpos (mul_nonpos_of_nonpos_of_nonneg
     (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (rpow_nonneg (lt_of_lt_of_le l hu.1).le _))
     (inv_pos.mpr (c u ⟨by linarith [hu.1],hu.2⟩)).le)
    (mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg (lt_of_lt_of_le l hu.1).le _)
     (h u ⟨by linarith [hu.1],hu.2⟩))) (i u)
  linarith
 have t : -(sqrt (N : ℝ)/128)≤∫ u in u₀..d,ψ u*sin (ω*(ε+u)):=by
  have a4 : |∫ u in u₀..d,ψ u*sin (ω*(ε+u))|≤(d-u₀)*(4*(N : ℝ)*sqrt (N : ℝ)):=by
   have h1:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=u₀) (b:=d)
    (f:=fun u=>ψ u*sin (ω*(ε+u)))
    (C:=4*(N : ℝ)*sqrt (N : ℝ)) fun u hu=>by
     rw [Set.uIoc_of_le (by linarith : u₀≤d)] at hu
     rw [norm_eq_abs,abs_mul]
     refine le_trans (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) ?_
     rw [abs_of_nonneg (B u ⟨lt_trans g hu.1,by linarith [hu.2]⟩)]
     refine le_trans (k (1/(4*(N : ℝ))) u (by positivity)
      (by linarith [hu.1]) (by linarith [hu.2])) ?_
     have hs : 1/(2*(N : ℝ))≤sin (pi*(ε+1/(4*(N : ℝ)))):=(show 1/(2*(N : ℝ))≤2*(ε+1/(4*(N : ℝ))) by
       linarith [show 1/(2*(N : ℝ))=2*(1/(4*(N : ℝ))) by ring]).trans
       (sin_pi_ge_of_sym (by positivity) le_rfl (by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<256)
         (by linarith : (256 : ℝ)≤4*N)]))
     dsimp only [ψ];rw [c3_k]
     have : φ (1/(4*(N : ℝ)))≤2*(N : ℝ):=by simpa [φ] using inv_anti₀ (by positivity) hs
     nlinarith only [this,sqrt_nonneg N]
   rwa [norm_eq_abs,abs_of_pos (by linarith : 0<d-u₀),mul_comm] at h1
  have am : d-u₀=ε:=by simp [u₀]
  have an : ε*(4*(N : ℝ)*sqrt (N : ℝ))≤sqrt (N : ℝ)/128:=by
   calc _≤(1/(512*(N : ℝ)))*(4*(N : ℝ)*sqrt (N : ℝ)):=
         mul_le_mul_of_nonneg_right Z.le (by positivity)
        _=sqrt (N : ℝ)/128:=by field_simp;ring
  linarith [(abs_le.mp a4).1]
 have a5 := c3_oa H Q Z J O o g e k n
 have ak : sqrt (N : ℝ)/128≤∫ u in (0 : ℝ)..(1/4),u^(-(1/2 : ℝ))*K (ε+u):=by
  have M : (∫ u in (0 : ℝ)..(1/4),u^(-(1/2 : ℝ))*K (ε+u)) =∫ u in (0 : ℝ)..(1/4),ψ u*sin (ω*(ε+u)):=
   integral_congr fun u _=>by dsimp only [ψ,φ,K];ring
  clear R L i j y h c;have F : u₀≤d:=sub_le_self d Q.le
  have w : d≤u₁:=by change d≤2*d-ε;have h0 : 0<d-ε:=g;linarith only [h0]
  have Y : d≤1/4:=le_trans w e.le;have G : u₀≤1/4:=le_trans F Y
  have P:=integral_add_adjacent_intervals (n 0 u₀ le_rfl g.le G) (n u₀ (1/4) g.le G le_rfl)
  have ao:=integral_add_adjacent_intervals (n u₀ d g.le F Y) (n d (1/4) O.le Y le_rfl)
  have ap:=integral_add_adjacent_intervals
   (n d u₁ O.le w e.le) (n u₁ (1/4) (le_trans O.le w) e.le le_rfl)
  linarith
 exact ⟨R,ak⟩
private def c3_p : ℝ → ℝ :=(Ioo (0 : ℝ) (1/4)).indicator (fun u=>u^(-(1/2 : ℝ))-4)
private def c3_q (t : ℝ) : ℝ :=c3_p (1/4-t)+c3_p (t-3/4)
private lemma c3_r (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ) (hΩ : HasLocalL2Symbol a Ω s)
 (d : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 (1 / 4))
 (j : (∫ x in (0 : ℝ)..(1 / 4), x ^ (-(1 / 2 : ℝ))) = 1)
 (i : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 3 / 4 → c3_q t = 0)
 (e : ∀ N : ℕ, ∀ φ ∈ Ioo (0 : ℝ) 1, cosinePartialSum a N φ - c3_q φ =
  ∫ t : ℝ, ((c3_q t - c3_q φ) / sin (pi * (φ - t))) *
   sin (((2 * N + 1 : ℕ) : ℝ) * pi * (φ - t)) ∂c3_U)
 (p : volume (Ico (0 : ℝ) 1 \ Ω) = 0)
 (q : ∀ᵐ θ ∂volume.restrict Ω, s θ = c3_q θ) :
 ¬ IsClosed (operatorKernel a) := by
 intro hcl
 rcases (operatorKernel_isClosed_iff a Ω s hΩ).mp hcl with ⟨C,hC0,hCae⟩
 set N : ℕ:=max 64 (ceil ((256*(C+2000))^2));have r : (64 : ℝ)≤(N : ℝ):=mod_cast le_max_left 64 _
 have L : 256*(C+2000)≤sqrt (N : ℝ):=
  le_sqrt_of_sq_le ((le_ceil _).trans (by exact_mod_cast le_max_right 64 _))
 set J : Set ℝ:=Ioo (1/4+1/(1024*(N : ℝ))) (1/4+1/(512*(N : ℝ)))
 have k : 0<volume (J∩Ω):=by
  have l : volume (J \ Ω)=0:=measure_mono_null
   (Set.sdiff_subset_sdiff_left (show J⊆Ico 0 1 from fun θ hθ =>
    ⟨by
     linarith [hθ.1,show (0 : ℝ)<1/(1024*N) by positivity],
     by
      linarith [hθ.2,one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<512)
       (by linarith : (512 : ℝ)≤512*N)]⟩)) p
  have y:=measure_union_le (μ:=volume) (J∩Ω) (J \ Ω)
  rw [Set.inter_union_sdiff,l,add_zero,volume_Ioo] at y
  exact lt_of_lt_of_le (ofReal_pos.mpr (by
    linarith [one_div_lt_one_div_of_lt (show (0 : ℝ)<512*N by positivity)
     (by linarith : 512*(N : ℝ)<1024*N)])) y
 have w : ∀ᵐ θ ∂volume.restrict (J∩Ω),θ∈J∧s θ=c3_q θ∧(s θ=0→cosineMaximal a θ≤ofReal C):=by
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter hΩ.1),
   ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right q,
   ae_restrict_of_ae ((ae_restrict_iff'
    (hΩ.1.inter (measurableSet_eq_fun hΩ.2.2.1 measurable_const))).mp hCae)]
   with θ h1 h2 h3 using ⟨h1.1,h2,fun hs=>h3 ⟨h1.2,hs⟩⟩
 have : (ae (volume.restrict (J∩Ω))).NeBot:=ae_neBot.mpr (by simp [k.ne'])
 rcases w.exists with ⟨θ,hθJ,hsg,hbd⟩
 set ε : ℝ:=θ-1/4
 have z : 1/(1024*(N : ℝ))<ε:=by dsimp only [ε];linarith [hθJ.1]
 have A : ε<1/(512*(N : ℝ)):=by dsimp only [ε];linarith [hθJ.2]
 have U : 0<ε:=lt_trans (by positivity) z
 have M : ε<1/32768:=A.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
 have O : θ=1/4+ε:=by simp [ε]
 have m : |cosinePartialSum a N θ|≤C:=(ENNReal.ofReal_le_ofReal_iff hC0).mp
   (iSup_le_iff.mp (hbd (hsg.trans (i θ (by linarith) (by linarith)))) N)
 set ω : ℝ:=((2*N+1 : ℕ) : ℝ)*pi;set K : ℝ→ℝ:=fun v=>sin (ω*v)/sin (pi*v)
 have n : cosinePartialSum a N θ =(∫ u in (0 : ℝ)..(1/4),u^(-(1/2 : ℝ))*K (ε+u)) -
   4*(∫ u in (0 : ℝ)..(1/4),K (ε+u)) +
   ∫ u in (0 : ℝ)..(1/4),(u^(-(1/2 : ℝ))-4)*K (θ-3/4-u):=by
  have h0:=e N θ ⟨by linarith,by linarith⟩
  rw [i θ (by linarith) (by linarith),sub_zero] at h0
  have B : ContinuousOn (fun u=>K (ε+u)) (Icc 0 (1/4)):=
   (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
    fun u hu=>(c3_e ⟨by linarith [hu.1],by linarith [hu.2]⟩).ne'
  have P : ContinuousOn (fun u=>K (θ-3/4-u)) (Icc 0 (1/4)):=
   (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
    fun u hu=>(sin_neg_of_neg_of_neg_pi_lt
     (by nlinarith only [M,O,pi_pos,hu.1])
      (by nlinarith only [U,O,pi_pos,hu.2])).ne
  have D:=c3_l d B
  have E : IntervalIntegrable (fun u=>K (ε+u)) volume 0 (1/4):=
   (B.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  have Q:=c3_l (d.sub (intervalIntegrable_const (c:=4))) P
  let g1 (u : ℝ) : ℝ:=u^(-(1/2 : ℝ))*K (ε+u)-4*K (ε+u)
  let g2 (u : ℝ) : ℝ:=(u^(-(1/2 : ℝ))-4)*K (θ-3/4-u)
  have F:=c3_m (f:=fun t=>c3_p (1/4-t)*K (θ-t))
   (g:=fun t=>g1 (1/4-t)) (a:=0) (b:=1/4) le_rfl (by norm_num) (by norm_num)
   (by
    have h:=((D.sub (E.const_mul 4)).comp_sub_left (1/4)).symm;rwa [sub_self,sub_zero] at h)
   (fun t ht=>by
    have hm : 1/4-t∈Ioo (0 : ℝ) (1/4):=⟨by linarith [ht.2],by linarith [ht.1]⟩
    dsimp only [c3_p,g1]
    rw [indicator_of_mem hm,show ε+(1/4-t)=θ-t by linarith];ring)
   (fun t _ h=>by
    dsimp only [c3_p]
    rw [indicator_of_notMem fun hh : 1/4-t∈Ioo (0 : ℝ) (1/4) =>
     h ⟨by linarith [hh.2],by linarith [hh.1]⟩,zero_mul])
  have G:=c3_m (f:=fun t=>c3_p (t-3/4)*K (θ-t))
   (g:=fun t=>g2 (t-3/4)) (a:=3/4) (b:=1) (by norm_num) (by norm_num) le_rfl
   (by
    have h:=Q.comp_sub_right (3/4)
    rwa [zero_add,show (1/4 : ℝ)+3/4=1 by norm_num] at h)
   (fun t ht=>by
    have hm : t-3/4∈Ioo (0 : ℝ) (1/4):=⟨by linarith [ht.1],by linarith [ht.2]⟩
    dsimp only [c3_p,g2]
    rw [indicator_of_mem hm,show θ-3/4-(t-3/4)=θ-t by ring])
   (fun t _ h=>by
    dsimp only [c3_p]
    rw [indicator_of_notMem fun hh : t-3/4∈Ioo (0 : ℝ) (1/4) =>
     h ⟨by linarith [hh.1],by linarith [hh.2]⟩,zero_mul])
  have R : cosinePartialSum a N θ =(∫ t,c3_p (1/4-t)*K (θ-t) ∂c3_U) +
    ∫ t,c3_p (t-3/4)*K (θ-t) ∂c3_U:=by
   rw [←integral_add F.1 G.1,h0]
   exact integral_congr_ae (Eventually.of_forall fun t=>by simp only [c3_q,K];ring)
  rw [R,F.2,G.2,integral_comp_sub_left g1 (1/4),sub_self,sub_zero,
   intervalIntegral.integral_sub D (E.const_mul 4),intervalIntegral.integral_const_mul,
   intervalIntegral.integral_comp_sub_right g2 (3/4),sub_self,
   show (1 : ℝ)-3/4=1/4 by norm_num]
 have T : |∫ u in (0 : ℝ)..(1/4),(u^(-(1/2 : ℝ))-4)*K (θ-3/4-u)|≤8:=by
  rw [integral_of_le (by norm_num),←norm_eq_abs]
  have H : ∀ u∈Ioc (0 : ℝ) (1/4),‖(u^(-(1/2 : ℝ))-4)*K (θ-3/4-u)‖≤4*(u^(-(1/2 : ℝ))+4):=by
   intro u hu;rw [norm_mul,norm_eq_abs,norm_eq_abs,abs_div]
   have ha : |θ-3/4-u| = 3/4+u-θ:=by rw [abs_of_neg (by linarith [hu.1])];ring
   have hs : (1/4 : ℝ)≤|sin (pi*(θ-3/4-u))|:=(c3_d (by rw [ha];linarith [hu.1,hu.2])).trans' (by
      rw [ha];linarith [le_min (show 1/8≤3/4+u-θ by linarith [hu.1])
       (show 1/8≤1-(3/4+u-θ) by linarith [hu.2])])
   have hK : |sin (ω*(θ-3/4-u))|/|sin (pi*(θ-3/4-u))|≤4:=
    (div_le_div₀ zero_le_one (abs_sin_le_one _) (by norm_num) hs).trans (by norm_num)
   have V : |u^(-(1/2 : ℝ))-4|≤u^(-(1/2 : ℝ))+4:=abs_le.mpr ⟨by
     linarith [rpow_nonneg hu.1.le (-(1/2 : ℝ))],
     by
      linarith [rpow_nonneg hu.1.le (-(1/2 : ℝ))]⟩
   exact mul_comm (4 : ℝ) _ ▸ mul_le_mul V hK (by positivity) ((abs_nonneg _).trans V)
  have o:=(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
   ((d.add (intervalIntegrable_const (c:=4))).const_mul 4)
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (o.mono' (((measurable_id.pow_const _).sub measurable_const).mul
     ((continuous_sin.measurable.comp (by fun_prop)).div
      (continuous_sin.measurable.comp (by fun_prop)))).norm.aestronglyMeasurable
     ((ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      (norm_of_nonneg (norm_nonneg _)).trans_le (H u hu)))
    o measurableSet_Ioc H).trans (le_of_eq ?_))
  rw [←integral_of_le (by norm_num),intervalIntegral.integral_const_mul,
   intervalIntegral.integral_add d intervalIntegrable_const,j,
   intervalIntegral.integral_const,smul_eq_mul];norm_num
 rcases c3_o r z A d with ⟨hJ2,hJ1⟩
 linarith [(abs_le.mp m).2,(abs_le.mp hJ2).2,(abs_le.mp T).1]
private lemma c3_m1a : Measurable c3_q ∧
 IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 (1 / 4) ∧
 (∫ x in (0 : ℝ)..(1 / 4), x ^ (-(1 / 2 : ℝ))) = 1 ∧
 Integrable c3_q c3_U ∧ (∫ t : ℝ, c3_q t ∂c3_U) = 0 := by
 have Y : Measurable c3_p:=
  ((measurable_id.pow_const _).sub measurable_const).indicator measurableSet_Ioo
 have aa : Measurable c3_q:=(Y.comp (measurable_const.sub measurable_id)).add
   (Y.comp (measurable_id.sub measurable_const))
 have Z : (∫⁻ x in Ioc (0 : ℝ) (1/4),ofReal (x^(-(1/2 : ℝ))))=1:=by
  let fn (k : ℕ) : ℝ→ENNReal:=(Ioc (1/(4*((k+1 : ℕ) : ℝ))) (1/4)).indicator
   fun y=>ofReal (y^(-(1/2 : ℝ)))
  have aq : Monotone fn:=fun j k hjk=>Set.indicator_le_indicator_of_subset
   (Set.Ioc_subset_Ioc_left (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (by omega : 4*(j+1)≤4*(k+1))))) fun _=>bot_le
  have ab : ∀ x∈Ioc (0 : ℝ) (1/4),(⨆ k,fn k x)=ofReal (x^(-(1/2 : ℝ))):=fun x hx =>
   le_antisymm (iSup_le fun _=>Set.indicator_le_self' (fun _ _=>bot_le) x) (by
    rcases exists_nat_gt (1/(4*x)) with ⟨k,hk⟩
    have h1 : 1/(4*x)<((k+1 : ℕ) : ℝ):=hk.trans (by push_cast;linarith)
    have h2:=(div_lt_iff₀ (by linarith [hx.1] : 0<4*x)).mp h1
    have o : 1/(4*((k+1 : ℕ) : ℝ))<x:=by rw [div_lt_iff₀ (by positivity)];linarith
    have hm : x∈Ioc (1/(4*((k+1 : ℕ) : ℝ))) (1/4):=⟨o,hx.2⟩
    exact le_iSup_of_le k (by dsimp only [fn];rw [indicator_of_mem hm]))
  have b2 : ∀ k : ℕ,(∫⁻ x in Ioc (0 : ℝ) (1/4),fn k x) =
   ofReal (1-2*sqrt (1/(4*((k+1 : ℕ) : ℝ)))):=fun k=>by
   set δ : ℝ:=1/(4*((k+1 : ℕ) : ℝ))
   have hδ : 0<δ:=by positivity
   have X : δ≤1/4:=one_div_le_one_div_of_le (by norm_num) (by push_cast;linarith)
   have hc : ContinuousOn (fun y : ℝ => y^(-(1/2 : ℝ))) (Icc δ (1/4)):=
    continuousOn_id.rpow_const fun y hy=>Or.inl (lt_of_lt_of_le hδ hy.1).ne'
   have hd : ∀ y∈Set.uIcc δ (1/4),HasDerivAt (fun z=>2*sqrt z) (y^(-(1/2 : ℝ))) y:=fun y hy=>by
    have hp : 0<y:=lt_of_lt_of_le hδ ((uIcc_of_le X▸hy).1)
    exact ((hasDerivAt_sqrt hp.ne').const_mul 2).congr_deriv (by rw [c3_j hp.le];field_simp)
   rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_left hδ.le),
    ←ofReal_integral_eq_lintegral_ofReal
     ((hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
     ((ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
      rpow_nonneg (lt_trans hδ hy.1).le _),
    ←integral_of_le X,
    integral_eq_sub_of_hasDerivAt hd (uIcc_of_le X▸hc).intervalIntegrable,
    show (1/4 : ℝ)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)];congr 1;ring
  have ac : Tendsto (fun k=>∫⁻ x in Ioc (0 : ℝ) (1/4),fn k x) atTop
   (nhds (∫⁻ x in Ioc (0 : ℝ) (1/4),ofReal (x^(-(1/2 : ℝ))))):=by
   have b3 : ∀ k,Measurable (fn k):=fun k=>(measurable_ofReal.comp
    (measurable_id.pow_const _)).indicator measurableSet_Ioc
   rw [←setLIntegral_congr_fun measurableSet_Ioc ab,lintegral_iSup b3 aq]
   exact tendsto_atTop_iSup fun _ _ h=>lintegral_mono (aq h)
  have h0 : Tendsto (fun k : ℕ => 1/(4*((k+1 : ℕ) : ℝ))) atTop (nhds 0):=
   tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
    (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
  have h2:=(ENNReal.continuous_ofReal.tendsto _).comp
   (tendsto_const_nhds.sub (((continuous_sqrt.tendsto 0).comp h0).const_mul 2) :
    Tendsto _ _ (nhds ((1 : ℝ)-2*sqrt 0)))
  rw [sqrt_zero,mul_zero,sub_zero,ENNReal.ofReal_one] at h2
  exact tendsto_nhds_unique ac (h2.congr fun k=>(b2 k).symm)
 have G : IntervalIntegrable (fun x : ℝ => x^(-(1/2 : ℝ))) volume 0 (1/4):=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine ⟨(measurable_id.pow_const _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  exact (setLIntegral_congr_fun measurableSet_Ioc fun x hx=>by
   rw [norm_of_nonneg (rpow_nonneg hx.1.le _)]).trans_lt (Z▸one_lt_top)
 have p : (∫ x in (0 : ℝ)..(1/4),x^(-(1/2 : ℝ)))=1:=by
  have h:=congrArg toReal (ofReal_integral_eq_lintegral_ofReal
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp G)
   ((ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
    rpow_nonneg hx.1.le _))
  rwa [Z,←integral_of_le (by norm_num),ENNReal.toReal_one,
   toReal_ofReal (intervalIntegral.integral_nonneg (by norm_num) fun x hx=>rpow_nonneg hx.1 _)] at h
 have H : Integrable c3_p:=(integrable_indicator_iff measurableSet_Ioo).mpr
   (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp G).sub
    (integrableOn_const (by simp)))
 have J : (∫ u : ℝ,c3_p u)=0:=by
  rw [c3_p,integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,
   ←integral_of_le (by norm_num : (0 : ℝ)≤1/4),
   intervalIntegral.integral_sub G intervalIntegrable_const,p,
   intervalIntegral.integral_const,smul_eq_mul];norm_num
 have e : MeasurePreserving (fun t : ℝ => (1/4 : ℝ)-t) volume volume:=
  (measurePreserving_add_left volume (1/4)).comp mp_neg
 have d : Integrable c3_q c3_U:=
  ((e.integrable_comp_of_integrable H).add (H.comp_sub_right (3/4))).restrict
 have Q : (∫ t : ℝ,c3_q t ∂c3_U)=0:=by
  have b4 : Integrable (fun t=>c3_p (1/4-t)):=e.integrable_comp_of_integrable H
  rw [←integral_indicator measurableSet_unitIco,
   show unitIco.indicator c3_q=c3_q from funext fun t=>by
    by_cases ht : t∈unitIco
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht];dsimp only [c3_q,c3_p]
      rw [indicator_of_notMem fun h : 1/4-t∈Ioo (0 : ℝ) (1/4) =>
       ht ⟨by linarith [h.2],by linarith [h.1]⟩,
       indicator_of_notMem fun h : t-3/4∈Ioo (0 : ℝ) (1/4) =>
        ht ⟨by linarith [h.1],by linarith [h.2]⟩,add_zero],
   show (∫ t,c3_q t)=∫ t,(c3_p (1/4-t)+c3_p (t-3/4)) from rfl,
   integral_add b4 (H.comp_sub_right (3/4)),
   e.integral_comp (Homeomorph.subLeft (1/4 : ℝ)).measurableEmbedding c3_p,
   integral_sub_right_eq_self c3_p (3/4),J,add_zero]
 exact ⟨aa, G, p, d, Q⟩
private lemma c3_m1b (aa : Measurable c3_q) (d : Integrable c3_q c3_U)
 (v : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 3 / 4 → c3_q t = 0) (a : ℕ → ℝ)
 (i : ∀ N : ℕ, ∀ φ ∈ Ioo (0 : ℝ) 1, cosinePartialSum a N φ - c3_q φ =
  ∫ t : ℝ, ((c3_q t - c3_q φ) / sin (pi * (φ - t))) *
   sin (((2 * N + 1 : ℕ) : ℝ) * pi * (φ - t)) ∂c3_U)
 (φ : ℝ) (hφ : φ ∈ Ioo (0 : ℝ) (3 / 4)) (hφ1 : φ ≠ 1 / 4) :
 Tendsto (fun N => cosinePartialSum a N φ) atTop (nhds (c3_q φ)) := by
 have ba : Integrable (fun t=>(c3_q t-c3_q φ)/sin (pi*(φ-t))) c3_U:=by
  have av : AEStronglyMeasurable (fun t=>(c3_q t-c3_q φ)/sin (pi*(φ-t))) c3_U:=
   ((aa.sub measurable_const).div (by fun_prop)).aestronglyMeasurable
  rcases lt_or_gt_of_ne hφ1 with o | a9
  · set η : ℝ:=min φ (1/4-φ)/2
    have hη : 0<η:=half_pos (lt_min hφ.1 (by linarith))
    have bh : 2*η≤φ:=by dsimp only [η];linarith [min_le_left φ (1/4-φ)]
    have bi : 2*η≤1/4-φ:=by dsimp only [η];linarith [min_le_right φ (1/4-φ)]
    have O : ∀ r : ℝ,r∈Ioo (0 : ℝ) (1/4)→c3_q r=(sqrt (1/4-r))⁻¹ - 4:=fun r hr=>by
      have hr' : 1/4-r∈Ioo (0 : ℝ) (1/4):=⟨by linarith [hr.2],by linarith [hr.1]⟩
      dsimp only [c3_q,c3_q,c3_p];rw [indicator_of_mem hr',
       indicator_of_notMem fun h : r-3/4∈Ioo (0 : ℝ) (1/4) =>
        by
         linarith [h.1,hr.2],add_zero,c3_j hr'.1.le]
    refine (((d.abs.add (integrable_const |c3_q φ|)).div_const (2*η)).add
     (integrable_const (1/η^2))).mono' av
     ((ae_restrict_mem measurableSet_unitIco).mono fun t ht => ?_)
    rw [norm_eq_abs,abs_div]
    have a7 : |φ-t| < 1:=abs_lt.mpr ⟨by linarith [hφ.1,ht.2],by linarith [hφ.2,ht.1]⟩
    change _≤(|c3_q t|+|c3_q φ|)/(2*η)+1/η^2
    by_cases a4 : |φ-t| < η
    · rcases eq_or_ne t φ with rfl | a2
      · simp only [sub_self,zero_div,abs_zero];positivity
      · have a8 : 0<sqrt η:=sqrt_pos.mpr hη
        have ha : sqrt η≤sqrt (1/4-t):=sqrt_le_sqrt (by linarith [(abs_lt.mp a4).1])
        have hb : sqrt η≤sqrt (1/4-φ):=sqrt_le_sqrt (by linarith)
        have p1 : 0<sqrt (1/4-t):=a8.trans_le ha;have p2 : 0<sqrt (1/4-φ):=a8.trans_le hb
        have aw : 0<sqrt (1/4-t)*sqrt (1/4-φ) * (sqrt (1/4-t)+sqrt (1/4-φ)):=
         mul_pos (mul_pos p1 p2) (add_pos p1 p2)
        have ah : c3_q t-c3_q φ=(t-φ)/(sqrt (1/4-t)*sqrt (1/4-φ) * (sqrt (1/4-t)+sqrt (1/4-φ))):=by
         have hd : (sqrt (1/4-φ)-sqrt (1/4-t)) * (sqrt (1/4-t)+sqrt (1/4-φ))=t-φ:=by
          linarith [sq_sub_sq (sqrt (1/4-φ)) (sqrt (1/4-t)),
           sq_sqrt (show 0≤1/4-t by linarith [(abs_lt.mp a4).1]),
           sq_sqrt (show 0≤1/4-φ by linarith)]
         rw [O t ⟨by linarith [(abs_lt.mp a4).2],by linarith [(abs_lt.mp a4).1]⟩,
          O φ ⟨hφ.1,o⟩,sub_sub_sub_cancel_right,inv_eq_one_div,inv_eq_one_div,
          div_sub_div 1 1 p1.ne' p2.ne',div_eq_div_iff (mul_ne_zero p1.ne' p2.ne') aw.ne',
          ←hd];ring
        have ai : |c3_q t-c3_q φ|≤|φ-t|/(2*sqrt η^3):=by
         rw [ah,abs_div,abs_sub_comm,abs_of_pos aw]
         have h3:=mul_le_mul (mul_le_mul ha hb a8.le p1.le) (add_le_add ha hb)
          (by positivity) (by positivity)
         exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        have bb : 2 * |φ-t|≤|sin (pi*(φ-t))|:=by
         simpa [min_eq_left (by linarith : |φ-t|≤1 - |φ-t|)] using c3_d a7
        have bj : 0 < |φ-t|:=abs_pos.mpr (sub_ne_zero.mpr a2.symm)
        have bk : |c3_q t-c3_q φ|/|sin (pi*(φ-t))|≤1/η^2:=
         (div_le_div₀ (by positivity) ai (by positivity) bb).trans
          ((show _=1/(4*sqrt η^3) by field_simp;ring).trans_le
           (one_div_le_one_div_of_le (by positivity) (by
             have hq1:=sqrt_le_one.mpr (by linarith : η≤1)
             nlinarith only [hη,hq1,sq_sqrt hη.le,sqrt_nonneg η])))
        linarith [show (0 : ℝ)≤(|c3_q t|+|c3_q φ|)/(2*η) by positivity]
    · have bc : η≤min |φ-t| (1 - |φ-t|):=le_min (le_of_not_gt a4)
       (by cases abs_cases (φ-t) <;> linarith [hφ.1,hφ.2,ht.1,ht.2])
      have : |c3_q t-c3_q φ|/|sin (pi*(φ-t))|≤(|c3_q t|+|c3_q φ|)/(2*η):=
       div_le_div₀ (by positivity) (abs_sub _ _) (by positivity)
        ((by linarith : 2*η≤_).trans (c3_d a7))
      linarith [show (0 : ℝ)≤1/η^2 by positivity]
  · set η : ℝ:=min (φ-1/4) (3/4-φ)
    have hη : 0<η:=lt_min (by linarith) (by linarith [hφ.2])
    have bl : η≤φ-1/4:=min_le_left _ _;have bm : η≤3/4-φ:=min_le_right _ _
    refine (d.abs.div_const (2*η)).mono' av
     ((ae_restrict_mem measurableSet_unitIco).mono fun t ht => ?_)
    rw [norm_eq_abs,v φ a9.le hφ.2.le,sub_zero,abs_div]
    by_cases R : 1/4≤t∧t≤3/4
    · rw [v t R.1 R.2,abs_zero,zero_div];positivity
    · have a7 : |φ-t| < 1:=abs_lt.mpr ⟨by linarith [hφ.1,ht.2],by linarith [hφ.2,ht.1]⟩
      have bc : η≤min |φ-t| (1 - |φ-t|):=le_min (by
        by_cases h1 : t<1/4
        · rw [abs_of_pos (by linarith)];linarith
        · have : 3/4<t:=lt_of_not_ge fun h=>R ⟨le_of_not_gt h1,h⟩
          rw [abs_of_neg (by linarith)];linarith)
       (by cases abs_cases (φ-t) <;> linarith [ht.1,ht.2])
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
       ((by linarith : 2*η≤_).trans (c3_d a7))
 have h1:=(c3_f ba φ).congr fun N=>(i N φ ⟨hφ.1,by
  linarith
  [hφ.2]⟩).symm
 simpa using h1.add_const (c3_q φ)
private lemma c3_m1c (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ) (hΩ : HasLocalL2Symbol a Ω s)
 (A : volume (Ico (0 : ℝ) 1 \ Ω) = 0) (B : ∀ᵐ θ ∂volume.restrict Ω, s θ = c3_q θ) :
 ¬ Summable (fun n : ℕ => (a (n + 1)) ^ 2) := by
 let g := c3_q; have L := localL2Symbol_and_density a
 intro hl2
 rcases l2_summable_localL2Set hl2 with ⟨_,_,s₂,hs₂m,hs₂t⟩
 have bf : HasLocalL2Symbol a unitIco s₂:=
  ⟨measurableSet_unitIco,subset_rfl,hs₂m,⟨fun _=>unitIco,fun _=>⟨measurableSet_unitIco,
   subset_rfl,hs₂t⟩,(Set.iUnion_const unitIco).symm⟩,
   fun F hF=>measure_mono_null (fun θ ⟨h1,h2⟩=>False.elim (h2 (hF.2.1 h1))) measure_empty⟩
 rcases (((tendsto_order.mp hs₂t).2 1 zero_lt_one).mono fun _ h =>
  lt_trans h one_lt_top).exists with ⟨N₀,hN₀⟩
 have am : MemLp s₂ 2 c3_U:=by
  have hd : MemLp (fun θ=>cosinePartialSum a N₀ θ-s₂ θ) 2 c3_U:=(memLp_two_iff_integrable_sq
    (((continuous_cosinePartialSum a N₀).measurable.sub hs₂m).aestronglyMeasurable)).mpr
    ⟨(((continuous_cosinePartialSum a N₀).measurable.sub hs₂m).pow_const 2).aestronglyMeasurable,by
     rw [hasFiniteIntegral_iff_norm]
     refine lt_of_le_of_lt (lintegral_mono fun θ => ?_) hN₀
     dsimp only [Pi.sub_apply];rw [norm_of_nonneg (sq_nonneg _)]⟩
  have hc : MemLp (cosinePartialSum a N₀) 2 c3_U:=
   (memLp_top_of_bound (continuous_cosinePartialSum a N₀).aestronglyMeasurable
    (2*∑ n∈Finset.Icc 1 N₀,|a n|) (Eventually.of_forall fun θ=>by
     rw [norm_eq_abs,cosinePartialSum,abs_mul,abs_of_pos zero_lt_two]
     exact mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun _ _=>by
       rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
      zero_le_two)).mono_exponent le_top
  exact (hc.sub hd).ae_eq (Eventually.of_forall fun θ=>by simp)
 have an : ∀ᵐ θ ∂c3_U,s₂ θ=g θ:=by
  have az:=(L.2.1 Ω s unitIco s₂ hΩ bf).2.2;rw [ae_restrict_iff' hΩ.1] at az B
  rw [ae_restrict_iff' measurableSet_unitIco]
  filter_upwards [az,B,compl_mem_ae_iff.mpr A] with θ e1 e2 e3 hu
  have hθ : θ∈Ω:=by_contra fun hn=>e3 ⟨hu,hn⟩;exact (e1 hθ).symm.trans (e2 hθ)
 have c : Integrable (fun t=>g t^2) c3_U:=
  am.integrable_sq.congr (an.mono fun θ h=>by dsimp only;rw [h])
 set S : ℝ:=∫ θ,g θ^2 ∂c3_U;have bn : 0≤S:=integral_nonneg fun _=>sq_nonneg _
 set δ : ℝ:=exp (-(2*S+36));have b0 : 0<δ:=exp_pos _
 have b1 : (4 : ℝ)≤exp 2:=by
  rw [show (2 : ℝ)=(2 : ℕ)*(1 : ℝ) by norm_num,exp_nat_mul]
  nlinarith only [add_one_le_exp (1 : ℝ)]
 have X : δ<1/4:=(exp_lt_exp.mpr (by linarith : -(2*S+36) < -2)).trans_le
  (by rw [exp_neg,one_div];exact inv_anti₀ (by norm_num) b1)
 have W : Ioc (0 : ℝ) (1/4-δ)⊆unitIco:=fun t ht=>⟨ht.1.le,by linarith [ht.2]⟩
 have ao : IntegrableOn (fun t=>2*g t^2+32) (Ioc 0 (1/4-δ)):=
  ((c.const_mul 2).mono_measure (restrict_mono W le_rfl)).add (integrableOn_const (by simp))
 have bg : IntegrableOn (fun t : ℝ => (1/4-t)⁻¹) (Ioc 0 (1/4-δ)):=
  (((continuousOn_const.sub continuousOn_id).inv₀ fun t ht =>
   by
    change (1/4 : ℝ)-t≠0;linarith [ht.2]).integrableOn_compact isCompact_Icc).mono_set
   Set.Ioc_subset_Icc_self
 have ap : (∫ u in δ..(1/4),u⁻¹)≤2*S+32:=by
  have hc:=integral_comp_sub_left (fun u=>u⁻¹) (1/4) (a:=0) (b:=1/4-δ)
  rw [sub_sub_cancel,sub_zero] at hc;rw [←hc,integral_of_le (by linarith)]
  refine (setIntegral_mono_on bg ao measurableSet_Ioc fun t ht => ?_).trans ?_
  · have hu : 1/4-t∈Ioo (0 : ℝ) (1/4):=⟨by linarith [ht.2],by linarith [ht.1]⟩
    have a9 : g t=(sqrt (1/4-t))⁻¹ - 4:=by
     dsimp only [g,c3_q,c3_p];rw [indicator_of_mem hu,
      indicator_of_notMem fun h : t-3/4∈Ioo (0 : ℝ) (1/4) =>
       by
        linarith [h.1,ht.2],add_zero,c3_j hu.1.le]
    have bo : ((sqrt (1/4-t))⁻¹)^2=(1/4-t)⁻¹:=by rw [inv_pow,sq_sqrt hu.1.le]
    rw [a9];linarith only [bo,sq_nonneg ((sqrt (1/4-t))⁻¹ - 8)]
  · rw [integral_add ((c.const_mul 2).mono_measure (restrict_mono W le_rfl))
     (integrableOn_const (by simp)),
     integral_const_mul,setIntegral_const,smul_eq_mul,
     measureReal_def,volume_Ioc,
     toReal_ofReal (by linarith)]
    have : (∫ t in Ioc (0 : ℝ) (1/4-δ),g t^2)≤S:=integral_mono_measure (restrict_mono W le_rfl)
      (Eventually.of_forall fun _=>sq_nonneg _) c
    linarith
 rw [integral_eq_sub_of_hasDerivAt
  (fun u hu=>hasDerivAt_log (lt_of_lt_of_le b0 ((uIcc_of_le X.le▸hu).1)).ne')
  (continuousOn_inv₀.mono fun u hu =>
   (lt_of_lt_of_le b0 ((uIcc_of_le X.le▸hu).1)).ne').intervalIntegrable,
  log_exp] at ap
 have : -(2 : ℝ)≤log (1/4):=by
  rw [le_log_iff_exp_le (by norm_num),exp_neg,one_div]
  exact inv_anti₀ (by norm_num) b1
 linarith
private lemma c3_m1 : ∃ a : ℕ → ℝ, ¬ Summable (fun n : ℕ => (a (n + 1)) ^ 2) ∧
   Dense (operatorDomain a) ∧
   ¬ IsClosed (operatorKernel a) ∧
   ¬ IsClosed (operatorGraph a) := by
 rcases c3_m1a with ⟨aa, G, p, d, Q⟩
 let g := c3_q
 have q : ∀ t : ℝ,g (1-t)=g t:=fun t=>by
  simp only [g,c3_q,show (1/4 : ℝ)-(1-t)=t-3/4 by ring,show 1-t-(3/4 : ℝ)=1/4-t by ring,add_comm]
 have v : ∀ t : ℝ,1/4≤t→t≤3/4→g t=0:=fun t h1 h2=>by
  dsimp only [g,c3_q,c3_p]
  rw [indicator_of_notMem fun h : 1/4-t∈Ioo (0 : ℝ) (1/4)=>by linarith [h.1],
   indicator_of_notMem fun h : t-3/4∈Ioo (0 : ℝ) (1/4)=>by linarith [h.1],
   add_zero]
 let a : ℕ→ℝ:=fun n =>
  if n=0 then 0 else ∫ t : ℝ,g t*cos (2*pi*(n : ℝ)*t) ∂c3_U
 have K : ∀ N : ℕ,∀ θ : ℝ,cosinePartialSum a N θ =∫ t : ℝ,g t*(1+2*∑ n∈Finset.Icc 1 N,
   cos (2*pi*(n : ℝ)*(θ-t))) ∂c3_U:=fun N θ=>by
  have ar : ∀ (s : ℝ) (n : ℕ),Integrable (fun t=>g t*cos (2*pi*(n : ℝ)*(θ+s*t))) c3_U:=fun s n =>
   d.norm.mono' (aa.aestronglyMeasurable.mul
    (continuous_cos.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun t=>by
     rw [norm_mul,norm_eq_abs,norm_eq_abs]
     exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have ad : ∀ n : ℕ,Integrable (fun t=>g t*cos (2*pi*(n : ℝ)*(θ-t))) c3_U:=fun n=>by
   simpa [sub_eq_add_neg] using ar (-1) n
  have a0 : ∀ n : ℕ,1≤n→2*(a n*cos (2*pi*(n : ℝ)*θ)) =
   2*∫ t : ℝ,g t*cos (2*pi*(n : ℝ)*(θ-t)) ∂c3_U:=fun n hn=>by
   have b5 : Integrable (fun t=>g t*cos (2*pi*(n : ℝ)*(θ+t))) c3_U:=by simpa using ar 1 n
   have af : (∫ t : ℝ,g t*cos (2*pi*(n : ℝ)*(θ+t)) ∂c3_U) =
    ∫ t : ℝ,g t*cos (2*pi*(n : ℝ)*(θ-t)) ∂c3_U:=by
    have a1 : ∀ fn : ℝ→ℝ,(∫ t : ℝ,fn t ∂c3_U)=∫ t in (0 : ℝ)..1,fn t:=fun fn =>
     by
     rw [integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];exact integral_Ico_eq_integral_Ioo
    rw [a1,a1]
    have au:=integral_comp_sub_left (fun t=>g t*cos (2*pi*(n : ℝ)*(θ+t))) (1 : ℝ) (a:=0) (b:=1)
    rw [sub_self,sub_zero] at au;rw [←au]
    refine integral_congr fun t _ => ?_
    rw [q t,show 2*pi*(n : ℝ)*(θ+(1-t)) =2*pi*(n : ℝ)*(θ-t)+(n : ℕ)*(2*pi) by ring,
     cos_add_nat_mul_two_pi]
   simp only [a,if_neg (by omega : n≠0)]
   rw [←integral_mul_const]
   change 2*(∫ t : ℝ,g t*cos (2*pi*(n : ℝ)*t) * cos (2*pi*(n : ℝ)*θ) ∂c3_U)=_
   have b6 : (∫ t : ℝ,g t*cos (2*pi*(n : ℝ)*t) * cos (2*pi*(n : ℝ)*θ) ∂c3_U) =
    (1/2 : ℝ)*((∫ t : ℝ,g t*cos (2*pi*(n : ℝ)*(θ-t)) ∂c3_U) +
     ∫ t : ℝ,g t*cos (2*pi*(n : ℝ)*(θ+t)) ∂c3_U):=by
    rw [←integral_add (ad n) b5,←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [show 2*pi*(n : ℝ)*(θ-t) =2*pi*(n : ℝ)*θ-2*pi*(n : ℝ)*t by ring,show 2*pi*(n : ℝ)*(θ+t) =
      2*pi*(n : ℝ)*θ+2*pi*(n : ℝ)*t by ring,
     cos_sub,cos_add];ring
   linarith [b6,af]
  have ag : (fun t : ℝ => g t*(1+2*∑ n∈Finset.Icc 1 N,cos (2*pi*(n : ℝ)*(θ-t))))=fun t=>g t +
   2*∑ n∈Finset.Icc 1 N,g t*cos (2*pi*(n : ℝ)*(θ-t)):=by
   funext t;rw [mul_add,mul_one,←mul_assoc,mul_comm (g t) 2,mul_assoc,mul_sum]
  rw [ag,integral_add d ((integrable_finsetSum _ fun n _=>ad n).const_mul 2),
   Q,zero_add,integral_const_mul,
   integral_finsetSum _ fun n _=>ad n,mul_sum,
   cosinePartialSum,mul_sum]
  exact sum_congr rfl fun n hn=>a0 n (Finset.mem_Icc.mp hn).1
 have i : ∀ N : ℕ,∀ φ∈Ioo (0 : ℝ) 1,cosinePartialSum a N φ-g φ =∫ t : ℝ,((g t-g φ)/sin (pi*(φ-t))) *
   sin (((2*N+1 : ℕ) : ℝ)*pi*(φ-t)) ∂c3_U:=fun N φ hφ=>by
  let D (t : ℝ) : ℝ:=1+2*∑ n∈Finset.Icc 1 N,cos (2*pi*(n : ℝ)*(φ-t))
  have b7 : Integrable (fun t=>g t*D t) c3_U:=(d.norm.const_mul (1+2*(N : ℝ))).mono'
    (aa.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (Eventually.of_forall fun t=>by
     rw [norm_mul,norm_eq_abs,norm_eq_abs,mul_comm]
     refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
     have : |∑ n∈Finset.Icc 1 N,cos (2*pi*(n : ℝ)*(φ-t))|≤N:=(abs_sum_le_sum_abs _ _).trans
       ((sum_le_sum fun _ _=>abs_cos_le_one _).trans (by simp))
     rw [abs_one,abs_mul,abs_of_pos zero_lt_two];linarith)
  have b8 : Integrable (fun t=>g φ*D t) c3_U:=
   (((Continuous.continuousOn (f:=D) (by fun_prop)).integrableOn_compact
    isCompact_Icc).mono_set Set.Ico_subset_Icc_self).const_mul (g φ)
  rw [K N φ]
  conv_lhs=>rhs;rw [show g φ=∫ t,g φ*D t ∂c3_U by
   rw [integral_const_mul,c3_h,mul_one]]
  rw [←integral_sub b7 b8]
  have a2 : ∀ᵐ t ∂c3_U,t≠φ:=ae_restrict_of_ae (ae_iff.mpr ((show {t : ℝ | ¬t≠φ}={φ} by ext;simp)▸
    measure_singleton φ))
  refine integral_congr_ae ((ae_restrict_mem measurableSet_unitIco).mp (a2.mono fun t a2 ht => ?_))
  have o : |φ-t| < 1:=abs_lt.mpr ⟨by linarith [hφ.1,ht.2],by linarith [hφ.2,ht.1]⟩
  have b9 : sin (pi*(φ-t))≠0:=fun hz=>by
   have hs:=c3_d o;rw [hz,abs_zero] at hs
   linarith [lt_min (abs_pos.mpr (sub_ne_zero.mpr a2.symm)) (sub_pos.mpr o)]
  dsimp only [D];rw [←sub_mul,c3_g N (φ-t) b9];ring
 have a3 := c3_m1b aa d v a i
 have ax : ∀ θ∈Ioo (0 : ℝ) 1,θ≠1/4→θ≠3/4→
  Tendsto (fun N=>cosinePartialSum a N θ) atTop (nhds (g θ)):=by
  intro θ hθ h1 h3
  by_cases o : θ<3/4
  · exact a3 θ ⟨hθ.1,o⟩ h1
  · have a9 : 3/4<θ:=lt_of_le_of_ne (le_of_not_gt o) h3.symm
    have h0:=a3 (1-θ) ⟨by linarith [hθ.2],by linarith⟩ (by linarith)
    rw [show c3_q (1 - θ) = g θ from q θ] at h0
    exact h0.congr fun N => cosinePartialSum_one_sub a N θ
 let w : Set ℝ:=({0,1/4,3/4} : Set ℝ);have P : volume w=0:=(Set.toFinite w).measure_zero volume
 have L:=localL2Symbol_and_density a
 rcases L.1 with ⟨Ω,s,hΩ⟩
 have T : Ico (0 : ℝ) 1 \ w⊆pointwiseConvSet a:=fun θ ⟨hθ,a5⟩ =>
  ⟨hθ,g θ,ax θ ⟨lt_of_le_of_ne hθ.1 (fun h=>a5 (by simp [w,←h])),hθ.2⟩
   (fun h=>a5 (by simp [w,h])) (fun h=>a5 (by simp [w,h]))⟩
 have A : volume (Ico (0 : ℝ) 1 \ Ω)=0:=measure_mono_null (fun θ ⟨h1,h2⟩=>by
    by_cases hb : θ∈w
    · exact Or.inl hb
    · exact Or.inr ⟨T ⟨h1,hb⟩,h2⟩)
   (measure_union_null P (L.2.2.1 Ω s hΩ).1)
 have U : Dense (operatorDomain a):=(L.2.2.1 Ω s hΩ).2.2.mpr A
 have B : ∀ᵐ θ ∂volume.restrict Ω,s θ=g θ:=by
  have a5 : ∀ᵐ θ ∂volume.restrict Ω,θ∉w:=ae_restrict_of_ae (compl_mem_ae_iff.mpr P)
  have a6 : ∀ᵐ θ ∂volume.restrict Ω,Tendsto (fun N=>cosinePartialSum a N θ) atTop (nhds (g θ)):=by
   filter_upwards [a5,ae_restrict_mem hΩ.1] with θ h1 h2
   have hI:=hΩ.2.1 h2
   exact ax θ ⟨lt_of_le_of_ne hI.1 (fun h=>h1 (by simp [w,←h])),hI.2⟩
    (fun h=>h1 (by simp [w,h])) (fun h=>h1 (by simp [w,h]))
  rcases hΩ.2.2.2.1 with ⟨E,hE,rfl⟩
  refine (ae_restrict_iUnion_iff _ _).mpr fun k => ?_
  have aj:=ae_restrict_of_ae_restrict_of_subset (hE k).2.1 a6
  have C : ∀ (r M : ℕ),∃ N : ℕ,M<N∧(∫⁻ θ in E k,
   ofReal ((cosinePartialSum a N θ-s θ)^2))≤(1/4 : ENNReal)^r:=
   fun r M=>((Filter.eventually_gt_atTop M).and
    (((tendsto_order.mp (hE k).2.2).2 ((1/2 : ENNReal)^(2*r+1))
     (ENNReal.pow_pos (by norm_num) _)).mono fun N hN=>le_trans hN.le (by
      have bd : ((1/2 : ENNReal)^2)=1/4:=by
       rw [sq,one_div,one_div,←ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num))];norm_num
      rw [pow_succ,pow_mul,bd]
      exact mul_le_of_le_one_right bot_le (ENNReal.div_le_of_le_mul (by norm_num))))).exists
  let ns : ℕ→ℕ:=fun r =>
   Nat.rec (C 0 0).choose (fun m prev=>(C (m+1) prev).choose) r
  have ak : StrictMono ns:=strictMono_nat_of_lt_succ fun r=>(C (r+1) (ns r)).choose_spec.1
  have be : ∀ r,(∫⁻ θ in E k,ofReal ((cosinePartialSum a (ns r) θ-s θ)^2))≤
   (1/4 : ENNReal)^r:=fun r=>by
   cases r with
   | zero=>exact (C 0 0).choose_spec.2
   | succ m=>exact (C (m+1) (ns m)).choose_spec.2
  have ay : ∀ r,AEMeasurable (fun θ=>ofReal ((cosinePartialSum a (ns r) θ-s θ)^2))
   (volume.restrict (E k)):=fun r =>
   (measurable_ofReal.comp
    (((continuous_cosinePartialSum a (ns r)).measurable.sub hΩ.2.2.1).pow_const 2)).aemeasurable
  have al : (∫⁻ θ in E k,∑' r : ℕ,ofReal ((cosinePartialSum a (ns r) θ-s θ)^2))<⊤:=by
   rw [lintegral_tsum ay]
   exact lt_of_le_of_lt (ENNReal.tsum_le_tsum be) (by rw [ENNReal.tsum_geometric];norm_num)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum ay) al.ne,aj] with θ o htg
  have h0:=((ENNReal.summable_toReal o.ne).congr fun r =>
   toReal_ofReal (sq_nonneg _)).tendsto_atTop_zero
  have h1:=((htg.comp ak.tendsto_atTop).sub_const (s θ)).pow 2
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique h1 h0))).symm
 have V := c3_m1c a Ω s hΩ A B
 have l : ¬ IsClosed (operatorKernel a):=c3_r a Ω s hΩ G p v i A B
 exact ⟨a,V,U,l,fun h=>l ((operatorGraph_symmetric_and_closable a).2.2.2.2.2.2.2.2.1 h)⟩
private def c3_s (n : ℕ) : ℝ :=if n % 4=1 then 1/((n/4+1 : ℕ) : ℝ)
 else if n % 4=3 then -(1/((n/4+1 : ℕ) : ℝ))
 else 0
private def c3_t (n : ℕ) : ℝ :=if n % 4=0∧0<n then (-1 : ℝ)^(n/4)*((n/4 : ℕ) : ℝ)^(-(1/2 : ℝ))
 else 0
private lemma c3_u (n : ℕ) : sepSplitSeq n = c3_s n + c3_t n := by
 unfold sepSplitSeq c3_s c3_t
 by_cases h1 : n % 4=1
 · simp [h1]
 · by_cases h3 : n % 4=3
   · simp [h3]
   · simp [h1,h3]
private abbrev c3_v : ℝ → ℝ := fun x=>x-(⌊x⌋ : ℝ)
private abbrev c3_w : ℝ → ℝ := fun θ=>c3_v (4*θ)
private abbrev c3_x : ℝ → ℝ := fun θ=>c3_v (4*θ+1/2)
private abbrev c3_y : Set ℝ :={θ∈Ioo (0 : ℝ) 1 | c3_w θ∈Ioo (0 : ℝ) 1∧c3_x θ∈Ioo (0 : ℝ) 1}
private abbrev c3_z : ℝ → ℂ :=fun θ => -2*I*(sin (2*pi*θ) : ℂ)*eChar (-2) θ
private lemma c3_A (θ : ℝ) : ‖c3_z θ‖ = 2 * |sin (2 * pi * θ)| := by
 rw [norm_mul,eChar_norm,mul_one,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,
  norm_I,mul_one,norm_real,norm_eq_abs]
private lemma c3_B (a : ℕ → ℝ) (M : ℕ) (w : ℝ) :
 (expPartialSum a M w).re = ∑ k ∈ Finset.Icc 1 M, a k * cos (2 * pi * (k : ℝ) * w) := by
 simp only [expPartialSum,re_sum];refine sum_congr rfl fun k _ => ?_
 rw [show (2 : ℂ)*↑pi*↑(k : ℝ)*↑w*I =((2*pi*(k : ℝ)*w : ℝ) : ℂ)*I by push_cast;ring]
 rw [mul_re,ofReal_re,ofReal_im,exp_mul_I_re,zero_mul,sub_zero]
private lemma c3_C (M : ℕ) (w : ℝ) : (expPartialSum (powerSeq 1) M w).im =
  ∑ k ∈ Finset.Icc 1 M, sin ((k : ℝ) * (2 * pi * w)) / (k : ℝ) := by
 simp only [expPartialSum,im_sum];refine sum_congr rfl fun k hk => ?_
 rw [show (2 : ℂ)*↑pi*↑(k : ℝ)*↑w*I =(((k : ℝ)*(2*pi*w) : ℝ) : ℂ)*I by push_cast;ring]
 rw [mul_im,ofReal_re,ofReal_im,exp_mul_I_im,zero_mul,add_zero,
  powerSeq,if_neg (by have:=(Finset.mem_Icc.mp hk).1;omega),rpow_neg_one,inv_mul_eq_div]
private lemma c3_D (R : ℕ) (u : ℝ) : ‖expPartialSum (powerSeq 1) R u‖ ≤ R :=
 ((norm_sum_le _ _).trans (sum_le_sum (g:=fun _=>(1 : ℝ)) fun k hk=>by
  have a:=(Finset.mem_Icc.mp hk).1
  rw [norm_mul,show (2 : ℂ)*↑pi*↑(k : ℝ)*↑u*I =((2*pi*(k : ℝ)*u : ℝ) : ℂ)*I by push_cast;ring,
   norm_exp_ofReal_mul_I,mul_one,norm_real,powerSeq,if_neg (by omega),
   rpow_neg_one,norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast a))).trans (by simp)
private lemma c3_F {k : ℕ} (hk : 1 ≤ k) : powerSeq (1 / 2) k = 1 / sqrt (k : ℝ) := by
 rw [powerSeq,if_neg (by omega),c3_j (Nat.cast_nonneg k),one_div]
private lemma c3_G : Tendsto (fun N : ℕ => N / 4) atTop atTop :=
 Filter.tendsto_atTop.mpr fun b=>Filter.eventually_atTop.mpr ⟨4*b,fun _ h=>by omega⟩
private lemma c3_H {a : ℕ → ℝ} {ep : ℝ → ℂ} (hc : IsConvexNullSeq a) {u : ℝ}
 (hu : u ∈ Ioo (0 : ℝ) 1)
 (hpt : Tendsto (fun N => expPartialSum a N u) atTop (nhds (ep u))) (M : ℕ) :
 ‖expPartialSum a M u - ep u‖ ≤ a (M + 1) / sin (pi * u) :=
 le_of_tendsto ((tendsto_const_nhds.sub hpt).norm) ((Filter.eventually_ge_atTop M).mono fun N hN=>by
   rw [norm_sub_rev];exact convexNull_exp_cauchy hc hu hN)
private lemma c3_J (θ : ℝ) : |c3_x θ - 1 / 2| = min (c3_w θ) (1 - c3_w θ) := by
 have a : 0≤c3_w θ:=fract_nonneg (4*θ);have b : c3_w θ<1:=fract_lt_one (4*θ)
 rcases lt_or_ge (c3_w θ) (1/2) with h | h
 · have hf : ⌊4*θ+1/2⌋ = ⌊4*θ⌋:=floor_eq_iff.mpr
    ⟨by linarith [Int.floor_le (4*θ)],by dsimp only [c3_w,c3_v] at h;linarith⟩
   rw [min_eq_left (by linarith),show c3_x θ-1/2=c3_w θ by dsimp only [c3_w,c3_x,c3_v];rw [hf];ring,
    abs_of_nonneg a]
 · have hf : ⌊4*θ+1/2⌋ = ⌊4*θ⌋+1:=floor_eq_iff.mpr ⟨by
     push_cast;dsimp only [c3_w,c3_v] at h;linarith,
     by
      push_cast;linarith [Int.lt_floor_add_one (4*θ)]⟩
   rw [min_eq_right (by linarith),show c3_x θ-1/2 = -(1-c3_w θ) by
    dsimp only [c3_w,c3_x,c3_v];rw [hf];push_cast;ring,abs_neg,abs_of_pos (by linarith)]
private lemma c3_K (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) (m : ℤ) :
 expPartialSum a N (θ - (m : ℝ)) = expPartialSum a N θ := by
 simp only [expPartialSum_eq_sum_eChar];refine sum_congr rfl fun n _ => ?_
 congr 1;simp only [eChar,show (2 : ℂ)*↑pi*↑((n : ℤ) : ℝ)*↑(θ-(m : ℝ))*I =
  (2 : ℂ)*↑pi*↑((n : ℤ) : ℝ)*↑θ*I + (-(n : ℤ)*m : ℤ)*((2 : ℂ)*↑pi*I) by push_cast;ring,
  Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
private lemma c3_L (M : ℕ) (θ : ℝ) :
 expPartialSum c3_s (4 * M) θ = c3_z θ * expPartialSum (powerSeq 1) M (c3_w θ) := by
 rw [c3_K];induction M with
 | zero=>simp [expPartialSum]
 | succ m ih =>
  have a : expPartialSum c3_s (4*(m+1)) θ=expPartialSum c3_s (4*m) θ + (1/((m+1 : ℕ) : ℝ) : ℂ) *
    (eChar ((4*m+1 : ℕ) : ℤ) θ-eChar ((4*m+3 : ℕ) : ℤ) θ):=by
   have hu : Finset.Icc 1 (4*(m+1))=insert (4*m+4) (insert (4*m+3)
    (insert (4*m+2) (insert (4*m+1) (Finset.Icc 1 (4*m))))):=by
    ext;simp only [Finset.mem_Icc,Finset.mem_insert];omega
   rw [expPartialSum_eq_sum_eChar,expPartialSum_eq_sum_eChar,hu,
    sum_insert (by simp),sum_insert (by simp),
    sum_insert (by simp),sum_insert (by simp)]
   dsimp only [c3_s]
   rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
    if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (4*m+3)/4=m by omega,show (4*m+1)/4=m by omega]
   push_cast;ring
  have b : expPartialSum (powerSeq 1) (m+1) (4*θ) =expPartialSum (powerSeq 1) m (4*θ) +
    (1/((m+1 : ℕ) : ℝ) : ℂ)*eChar (4*((m+1 : ℕ) : ℤ)) θ:=by
   rw [expPartialSum_eq_sum_eChar,expPartialSum_eq_sum_eChar,c3_a,
    sum_insert (by simp),add_comm,powerSeq,if_neg (by omega),rpow_neg_one,
    ←one_div,show eChar ((m+1 : ℕ) : ℤ) (4*θ)=eChar (4*((m+1 : ℕ) : ℤ)) θ by
     unfold eChar;congr 1;push_cast;ring];push_cast;rfl
  rw [a,ih,b,mul_add];congr 1
  have hd : eChar ((4*m+1 : ℕ) : ℤ) θ-eChar ((4*m+3 : ℕ) : ℤ) θ =
   (eChar (-1) θ-eChar 1 θ)*eChar (-2) θ*eChar (4*((m+1 : ℕ) : ℤ)) θ:=by
   simp only [sub_mul,←eChar_add];congr 2 <;> omega
  have c : eChar (-1) θ-eChar 1 θ = -2*I*(sin (2*pi*θ) : ℂ):=by
   simp only [eChar,show (2 : ℂ)*↑pi*↑((-1 : ℤ) : ℝ)*↑θ*I =
    ((-(2*pi*θ) : ℝ) : ℂ)*I by push_cast;ring,
    show (2 : ℂ)*↑pi*↑((1 : ℤ) : ℝ)*↑θ*I =((2*pi*θ : ℝ) : ℂ)*I by push_cast;ring,
    exp_ofReal_mul_I,cos_neg,sin_neg];push_cast;ring
  rw [hd,c];simp only [c3_z];ring
private lemma c3_M (N : ℕ) (θ : ℝ) : ‖expPartialSum c3_s N θ - expPartialSum c3_s (4 * (N / 4)) θ‖ ≤
  2 / ((N / 4 + 1 : ℕ) : ℝ) := by
 set M:=N/4
 rcases c3_b (r:=4*M) (m:=N) with ⟨hu,hdj⟩
 rw [max_eq_right (Nat.mul_div_le N 4)] at hu
 simp only [expPartialSum_eq_sum_eChar,←hu,sum_union hdj,add_sub_cancel_left]
 have a : Finset.Icc (4*M+1) N⊆{4*M+1,4*M+2,4*M+3}:=fun n hn=>by
  simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton] at hn ⊢;omega
 have hb : ∀ n,n/4=M→|c3_s n|≤1/((M+1 : ℕ) : ℝ):=fun n hn=>by
  unfold c3_s;rw [hn];split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_neg,abs_of_nonneg (by positivity)]
  · rw [abs_zero];positivity
 have b : c3_s (4*M+2)=0:=by unfold c3_s;rw [if_neg (by omega),if_neg (by omega)]
 refine ((norm_sum_le _ _).trans ((sum_le_sum (g:=fun n => |c3_s n|)
  fun n _=>by simp [eChar_norm]).trans
  (Finset.sum_le_sum_of_subset_of_nonneg a fun _ _ _=>abs_nonneg _))).trans ?_
 rw [sum_insert (by simp),sum_insert (by simp),Finset.sum_singleton,b,abs_zero]
 linarith [hb (4*M+1) (by omega),hb (4*M+3) (by omega),
  show 1/((M+1 : ℕ) : ℝ)+1/((M+1 : ℕ) : ℝ)=2/((M+1 : ℕ) : ℝ) by ring]
private lemma c3_N (N : ℕ) (θ : ℝ) :
 ‖expPartialSum c3_s N θ - expPartialSum c3_s (4 * (N / 4)) θ‖ ≤ 2 :=
 (c3_M N θ).trans (div_le_self zero_le_two (by exact_mod_cast Nat.succ_pos _))
private lemma c3_O (N : ℕ) (θ : ℝ) : ‖expPartialSum c3_s N θ‖ ≤
  2 + ‖c3_z θ‖ * ‖expPartialSum (powerSeq 1) (N / 4) (c3_w θ)‖ := by
 have h:=(norm_sub_norm_le (expPartialSum c3_s N θ)
  (expPartialSum c3_s (4*(N/4)) θ)).trans (c3_N N θ)
 rw [c3_L,norm_mul] at h;linarith
private lemma c3_P (N : ℕ) (θ : ℝ) :
 expPartialSum c3_t N θ = expPartialSum (powerSeq (1 / 2)) (N / 4) (c3_x θ) := by
 rw [c3_K];simp only [expPartialSum_eq_sum_eChar];symm
 refine Finset.sum_bij_ne_zero (fun k _ _=>4*k)
  (fun k hk _=>by have:=Finset.mem_Icc.mp hk;exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  (fun _ _ _ _ _ _ h=>by omega)
  (fun n hn hne=>by
   have hb : c3_t n≠0:=fun h0=>hne (by simp [h0])
   have h4 : n % 4=0∧0<n:=by by_contra hc;exact hb (by simp [c3_t,hc])
   refine ⟨n/4,Finset.mem_Icc.mpr ⟨by omega,Nat.div_le_div_right (Finset.mem_Icc.mp hn).2⟩,
    fun h0 => ?_,by omega⟩
   have hm:=congrArg norm h0
   rw [norm_mul,eChar_norm,mul_one,norm_real,powerSeq,if_neg (by omega),
    norm_zero,norm_eq_abs,abs_eq_zero] at hm
   exact (rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne' hm)
  fun k hk _ => ?_
 have a:=(Finset.mem_Icc.mp hk).1
 have he : eChar (k : ℤ) (4*θ+1/2)=((-1 : ℝ)^k : ℂ)*eChar ((4*k : ℕ) : ℤ) θ:=by
  simp only [eChar,show (2 : ℂ)*↑pi*↑((k : ℤ) : ℝ)*↑(4*θ+1/2)*I =(k : ℕ)*(↑pi*I) +
    (2 : ℂ)*↑pi*↑(((4*k : ℕ) : ℤ) : ℝ)*↑θ*I by push_cast;ring,
   Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I];push_cast;rfl
 rw [c3_t,if_pos ⟨by omega,by omega⟩,show 4*k/4=k by omega,
  powerSeq,if_neg (by omega),he];push_cast;ring
private lemma c3_Q (N : ℕ) (θ : ℝ) : |cosinePartialSum c3_s N θ| ≤ 32 := by
 have g : |cosinePartialSum c3_s N θ-cosinePartialSum c3_s (4*(N/4)) θ|≤4:=by
  rw [cosinePartialSum_re_exp,cosinePartialSum_re_exp,←mul_sub,←sub_re,
   abs_mul,abs_of_pos zero_lt_two]
  linarith [(abs_re_le_norm _).trans (c3_N N θ)]
 set M:=N/4;set u:=c3_w θ;set z:=expPartialSum (powerSeq 1) M u
 have h4 : |cosinePartialSum c3_s (4*M) θ|≤28:=by
  rw [cosinePartialSum_re_exp,c3_L]
  have c : c3_z θ=(-2*sin (2*pi*θ) : ℝ) * ((sin (4*pi*θ) : ℂ)+(cos (4*pi*θ) : ℂ)*I):=by
   simp only [c3_z,eChar,show (2 : ℂ)*↑pi*↑((-2 : ℤ) : ℝ)*↑θ*I =
    ((-(4*pi*θ) : ℝ) : ℂ)*I by push_cast;ring,
    exp_ofReal_mul_I,cos_neg,sin_neg]
   apply Complex.ext <;> simp <;> ring
  have h : (2 : ℝ)*(c3_z θ*z).re = -4*sin (2*pi*θ) * (sin (4*pi*θ)*z.re-cos (4*pi*θ)*z.im):=by
   rw [c,mul_assoc];simp only [mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im];ring
  have i : |z.im|≤1+pi:=by simpa only [z,c3_C] using abs_sum_sin_div_le M (2*pi*u)
  have j : |sin (4*pi*θ)*z.re|≤2:=by
   have k : 0≤u:=fract_nonneg (4*θ);have d : u<1:=fract_lt_one (4*θ)
   have a : |sin (4*pi*θ)| = sin (pi*u):=by
    rw [show 4*pi*θ=pi*u+(⌊4*θ⌋ : ℝ)*pi by dsimp only [u,c3_w,c3_v];ring,
     sin_add_int_mul_pi,abs_mul,show |(-1 : ℝ)^⌊4*θ⌋| = 1 by simp [abs_zpow],
     one_mul,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]))]
   rw [abs_mul,a]
   rcases eq_or_lt_of_le k with hup | hup
   · simp [←hup]
   · have b:=c3_e ⟨hup,d⟩
     set K : ℕ:=floor (1/sin (pi*u))
     have e : ∀ R≤K,sin (pi*u)*‖expPartialSum (powerSeq 1) R u‖≤1:=fun R hR=>by
       have h1 : ‖expPartialSum (powerSeq 1) R u‖≤K:=(c3_D R u).trans (by exact_mod_cast hR)
       exact (mul_le_mul_of_nonneg_left (h1.trans (floor_le (by positivity)))
        b.le).trans_eq (mul_one_div_cancel b.ne')
     refine (mul_le_mul_of_nonneg_left (abs_re_le_norm _) b.le).trans ?_
     by_cases l : M≤K
     · linarith [e M l]
     · have f:=mul_le_mul_of_nonneg_left (convexNull_exp_cauchy
        (powerSeq_classification 1 zero_lt_one).1 ⟨hup,d⟩ (by omega : K≤M)) b.le
       rw [mul_div_cancel₀ _ b.ne',powerSeq,if_neg (by omega),rpow_neg_one] at f
       have h1 : (((K+1 : ℕ) : ℝ))⁻¹≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos K)
       linarith [e K le_rfl,f.trans h1,mul_le_mul_of_nonneg_left
        (norm_sub_norm_le (expPartialSum (powerSeq 1) M u) (expPartialSum (powerSeq 1) K u))
        b.le]
  have hc : |cos (4*pi*θ)*z.im|≤1+pi:=by
   rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans i
  have h7 : |sin (4*pi*θ)*z.re-cos (4*pi*θ)*z.im|≤7:=by
   linarith [abs_sub (sin (4*pi*θ)*z.re) (cos (4*pi*θ)*z.im),pi_lt_four_aux]
  rw [h,abs_mul,abs_mul,show |(-4 : ℝ)| = 4 by norm_num]
  nlinarith only [h7,abs_sin_le_one (2*pi*θ),abs_nonneg (sin (2*pi*θ)),
   abs_nonneg (sin (4*pi*θ)*z.re-cos (4*pi*θ)*z.im)]
 linarith [abs_sub_abs_le_abs_sub (cosinePartialSum c3_s N θ) (cosinePartialSum c3_s (4*M) θ)]
private lemma c3_R {t : ℝ} (a : 0 < t) (q : t ≤ 1 / 200) {M : ℕ} (hM : floor (pi / t) ≤ M) :
 (7 : ℝ) / 10 ≤ ∑ k ∈ Finset.Icc 1 M, sin ((k : ℝ) * t) / (k : ℝ) := by
 set K:=floor (2/t);set R:=floor (pi/t);have o:=c3_i
 have g : K≤R:=Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) a.le)
 have p : (K : ℝ)*t≤2:=(le_div_iff₀ a).mp (floor_le (by positivity))
 have h : 2-t<(K : ℝ)*t:=by linarith [(div_lt_iff₀ a).mp (Nat.lt_floor_add_one (2/t))]
 have i : (R : ℝ)*t≤pi:=(le_div_iff₀ a).mp (floor_le (by positivity))
 have j : pi<((R+1 : ℕ) : ℝ)*t:=(div_lt_iff₀ a).mp (by exact_mod_cast Nat.lt_floor_add_one (pi/t))
 have d : ∀ n : ℕ,(∑ k∈Finset.Icc 1 n,(k : ℝ)^2)≤((n+1 : ℕ) : ℝ)^3/3:=by
  intro n;induction n with
  | zero=>simp
  | succ m ih =>
   rw [c3_a,sum_insert (by simp)];push_cast at ih ⊢
   nlinarith only [ih,sq_nonneg (m : ℝ),Nat.cast_nonneg (α:=ℝ) m]
 have e : (7 : ℝ)/5≤∑ k∈Finset.Icc 1 R,sin ((k : ℝ)*t)/(k : ℝ):=by
  have h1 : (∑ k∈Finset.Icc 1 K,(t-t^3/6*(k : ℝ)^2))≤∑ k∈Finset.Icc 1 R,sin ((k : ℝ)*t)/(k : ℝ):=
   (sum_le_sum fun k hk=>by
    have f : (0 : ℝ)<k:=mod_cast (Finset.mem_Icc.mp hk).1
    rw [le_div_iff₀ f];nlinarith only [f,sin_gt_sub_cube (mul_pos f a)]).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right g) fun k hk _ =>
     div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hk).2)
       a.le).trans i)) (by positivity))
  rw [Finset.sum_sub_distrib,←mul_sum,show ∑ _k∈Finset.Icc 1 K,t=(K : ℝ)*t by
   simp] at h1
  have : (((K+1 : ℕ) : ℝ)*t)^3≤(21/10 : ℝ)^3:=
   pow_le_pow_left₀ (by positivity) (by push_cast;linarith) 3
  linarith [mul_le_mul_of_nonneg_left (d K) (show 0≤t^3/6 by positivity),
   show t^3/6*(((K+1 : ℕ) : ℝ)^3/3)=(((K+1 : ℕ) : ℝ)*t)^3/18 by ring]
 rcases c3_b (r:=R) (m:=M) with ⟨hu,hdj⟩;rw [max_eq_right hM] at hu
 have b : |∑ k∈Finset.Icc (R+1) M,sin ((k : ℝ)*t)/(k : ℝ)|≤2/3:=by
  have l : (∑ k∈Finset.Icc (R+1) M,sin ((k : ℝ)*t)/(k : ℝ)) =
   (expPartialSum (powerSeq 1) M (t/(2*pi)) - expPartialSum (powerSeq 1) R (t/(2*pi))).im:=by
   simp only [sub_im,c3_C,mul_div_cancel₀ _ (mul_pos zero_lt_two pi_pos).ne',
    ←hu,sum_union hdj,add_sub_cancel_left]
  have hc:=convexNull_exp_cauchy (powerSeq_classification 1 zero_lt_one).1
   ⟨by positivity,(div_lt_one (show 0<2*pi by positivity)).mpr (by linarith)⟩ hM
  rw [show pi*(t/(2*pi))=t/2 by field_simp,
   show powerSeq 1 (R+1)=1/((R+1 : ℕ) : ℝ) by simp [powerSeq,rpow_neg_one]] at hc
  have c : (49/100 : ℝ)*t≤sin (t/2):=by nlinarith [sin_gt_sub_cube (half_pos a),sq_nonneg t]
  rw [l];refine (abs_im_le_norm _).trans (hc.trans ?_)
  have : 0<sin (t/2):=lt_of_lt_of_le (by positivity) c
  rw [div_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (R+1))]
 rw [←hu,sum_union hdj];linarith [(abs_le.mp b).1]
private lemma c3_S (M : ℕ) (hM : 1 ≤ M) :
 log (M : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
 have a : ∀ m : ℕ,1≤m→log (m : ℝ)≤∑ k∈Finset.Ico 1 m,(1 : ℝ)/(k : ℝ):=fun m hm=>by
  induction m with
  | zero=>omega
  | succ n ih =>
   rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
   · simp
   · rw [Finset.sum_Ico_succ_top (show 1≤n by omega)]
     have b : (0 : ℝ)<(n : ℝ):=Nat.cast_pos.mpr hn
     have c : log ((n+1 : ℕ) : ℝ)-log (n : ℝ)≤1/(n : ℝ):=by
      rw [←log_div (by positivity) b.ne']
      refine le_trans (log_le_sub_one_of_pos (by positivity)) ?_
      push_cast;field_simp;linarith
     linarith [ih hn]
 exact le_trans (a M hM) (Finset.sum_le_sum_of_subset_of_nonneg
  (fun k hk=>Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2.le⟩)
  fun _ _ _=>by positivity)
private lemma c3_Tc {ep1 ep2 : ℝ → ℂ}
 (o : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ N, ‖expPartialSum (powerSeq 1) N u‖ ≤ powerSeq 1 1 / sin (pi * u))
 (d : ∀ N θ, expPartialSum sepSplitSeq N θ = expPartialSum c3_s N θ + expPartialSum c3_t N θ)
 (m : HasSepLocalL2Symbol sepSplitSeq c3_y (fun θ => c3_z θ * ep1 (c3_w θ) + ep2 (c3_x θ)))
 (b : ∀ θ ∈ c3_y, |2 * (c3_z θ * ep1 (c3_w θ)).re| ≤ 32)
 (h : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ N, ‖expPartialSum (powerSeq 1) N u‖ ≤ 10000 * (1 + ‖ep1 u‖))
 (i : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ N,
  ‖expPartialSum (powerSeq (1 / 2)) N u‖ ≤ 160 * (1 + |2 * (ep2 u).re|))
 (r : ∀ θ, ‖c3_z θ‖ ≤ 2)
 (f : ∀ θ ∈ c3_y, min (c3_w θ) (1 - c3_w θ) ≤ 1 / 4 →
  (∀ K, ‖expPartialSum c3_t K θ‖ ≤ 2) ∧ ‖ep2 (c3_x θ)‖ ≤ 2) :
 IsClosed (leftOperatorGraph sepSplitSeq) := by
 let e (θ : ℝ) : ℂ := c3_z θ * ep1 (c3_w θ) + ep2 (c3_x θ)
 have a := (sep_and_oneSided_isClosed_iff sepSplitSeq).2 c3_y e m
 refine a.2.2.2.2.mpr ⟨50000,by
  norm_num,
  (ae_restrict_iff' m.1).mpr (Eventually.of_forall fun θ hθ =>
   iSup_le fun N=>ofReal_le_ofReal ?_)⟩
 have s : ‖expPartialSum sepSplitSeq N θ‖≤
  ‖expPartialSum c3_s N θ‖+‖expPartialSum c3_t N θ‖:=d N θ▸norm_add_le _ _
 by_cases h1 : (1/4 : ℝ)<min (c3_w θ) (1-c3_w θ)
 · have hp : ‖expPartialSum (powerSeq 1) (N/4) (c3_w θ)‖≤2:=(o _ hθ.2.1 (N/4)).trans (by
     rw [show powerSeq 1 1=1 by simp [powerSeq]]
     exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<1/2)
      ((by linarith : (1/2 : ℝ)≤2*min (c3_w θ) (1-c3_w θ)).trans
       (c3_c hθ.2.1))).trans (by norm_num))
   have B : ‖expPartialSum c3_s N θ‖≤6:=(c3_O N θ).trans
    (by nlinarith only [hp,r θ,norm_nonneg (expPartialSum (powerSeq 1) (N/4) (c3_w θ))])
   have O : ‖expPartialSum c3_t N θ‖≤160*(1+|2*(ep2 (c3_x θ)).re|):=by rw [c3_P];exact i _ hθ.2.2 _
   have : |2*(ep2 (c3_x θ)).re|≤2*‖e θ‖+32:=by
    have D : 2*(ep2 (c3_x θ)).re=2*(e θ).re-2*(c3_z θ*ep1 (c3_w θ)).re:=by simp [e];ring
    have E : |2*(e θ).re|≤2*‖e θ‖:=by
     rw [abs_mul,abs_of_pos zero_lt_two];linarith [abs_re_le_norm (e θ)]
    linarith [D▸abs_sub (2*(e θ).re) (2*(c3_z θ*ep1 (c3_w θ)).re),E,b θ hθ]
   linarith [norm_nonneg (e θ)]
 · rcases f θ hθ (le_of_not_gt h1) with ⟨hb2K,he2b⟩
   have B : ‖expPartialSum c3_s N θ‖≤20002+10000*‖c3_z θ*ep1 (c3_w θ)‖:=(c3_O N θ).trans (by
     rw [norm_mul (c3_z θ)]
     nlinarith only [r θ,h _ hθ.2.1 (N/4),norm_nonneg (c3_z θ),norm_nonneg (ep1 (c3_w θ))])
   have : ‖c3_z θ*ep1 (c3_w θ)‖≤‖e θ‖+2:=by
    have he : c3_z θ*ep1 (c3_w θ)=e θ-ep2 (c3_x θ):=by simp [e]
    linarith [he▸norm_sub_le (e θ) (ep2 (c3_x θ))]
   linarith [hb2K N,norm_nonneg (e θ)]
private lemma c3_T (ep1 ep2 : ℝ → ℂ) (o : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ N,
  ‖expPartialSum (powerSeq 1) N u‖ ≤ powerSeq 1 1 / sin (pi * u))
 (p : ∀ u ∈ Ioo (0 : ℝ) 1,
  Tendsto (fun N => expPartialSum (powerSeq (1 / 2)) N u) atTop (nhds (ep2 u)))
 (q : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ N,
  ‖expPartialSum (powerSeq (1 / 2)) N u‖ ≤ powerSeq (1 / 2) 1 / sin (pi * u))
 (d : ∀ N θ, expPartialSum sepSplitSeq N θ = expPartialSum c3_s N θ + expPartialSum c3_t N θ)
 (m : HasSepLocalL2Symbol sepSplitSeq c3_y (fun θ => c3_z θ * ep1 (c3_w θ) + ep2 (c3_x θ)))
 (b : ∀ θ ∈ c3_y, |2 * (c3_z θ * ep1 (c3_w θ)).re| ≤ 32)
 (h : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ M, ‖expPartialSum (powerSeq 1) M u‖ ≤ 10000 * (1 + ‖ep1 u‖))
 (i : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ M,
  ‖expPartialSum (powerSeq (1 / 2)) M u‖ ≤ 160 * (1 + |2 * (ep2 u).re|)) :
 IsClosed (leftOperatorGraph sepSplitSeq) ∧ IsClosed (rightOperatorGraph sepSplitSeq) ∧
  ¬ IsClosed (sepOperatorGraph sepSplitSeq) := by
 let e (θ : ℝ) : ℂ:=c3_z θ*ep1 (c3_w θ)+ep2 (c3_x θ)
 have a:=(sep_and_oneSided_isClosed_iff sepSplitSeq).2 c3_y e m
 have r : ∀ θ,‖c3_z θ‖≤2:=fun θ=>by rw [c3_A];linarith [abs_sin_le_one (2*pi*θ)]
 have f : ∀ θ∈c3_y,min (c3_w θ) (1-c3_w θ)≤1/4→
  (∀ K,‖expPartialSum c3_t K θ‖≤2)∧‖ep2 (c3_x θ)‖≤2:=fun θ hθ hm=>by
  have hd:=abs_le.mp ((c3_J θ).trans_le hm)
  have A : (1/2 : ℝ)≤sin (pi*c3_x θ):=by
   linarith [c3_c hθ.2.2,le_min (by linarith : 1/4≤c3_x θ) (by linarith : 1/4≤1-c3_x θ)]
  have hK : ∀ K,‖expPartialSum c3_t K θ‖≤2:=fun K=>by
   rw [c3_P];refine (q _ hθ.2.2 _).trans ?_
   rw [show powerSeq (1/2) 1=1 by simp [powerSeq]]
   exact (one_div_le_one_div_of_le (by norm_num) A).trans (by norm_num)
  exact ⟨hK,le_of_tendsto (((p _ hθ.2.2).comp c3_G).congr
   fun K=>(c3_P K θ).symm).norm (Eventually.of_forall hK)⟩
 have c := c3_Tc o d m b h i r f
 refine ⟨c,a.2.2.2.1.mp c,fun hcl => ?_⟩
 rcases a.2.1.mp hcl with ⟨C,hC0,hae⟩
 set M : ℕ:=ceil (exp (74*C+10))+16
 have t : (0 : ℝ)<M:=by positivity
 have F : (16 : ℝ)≤M:=mod_cast (by omega : 16≤M)
 have hd : 1/(128*(M : ℝ))≤1/2048:=one_div_le_one_div_of_le (by norm_num) (by linarith)
 have P : (0 : ℝ)<1/(256*(M : ℝ)):=by positivity
 set J:=Ioo (1/4+1/(256*(M : ℝ))) (1/4+1/(128*(M : ℝ)))
 have j : 0<volume J:=by
  rw [volume_Ioo];exact ofReal_pos.mpr (by
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ)<128*M)
     (by linarith : 128*(M : ℝ)<256*M)])
 have v : ∀ θ∈J,⌊4*θ⌋ = 1∧⌊4*θ+1/2⌋ = 1:=fun θ hθ =>
  ⟨floor_eq_iff.mpr ⟨by push_cast;linarith [hθ.1],by push_cast;linarith [hθ.2]⟩,
   floor_eq_iff.mpr ⟨by push_cast;linarith [hθ.1],by push_cast;linarith [hθ.2]⟩⟩
 have g : J⊆c3_y:=fun θ hθ=>by
  rcases v θ hθ with ⟨f1,f2⟩
  exact ⟨⟨by linarith [hθ.1],by linarith [hθ.2]⟩,⟨by
    simp only [c3_w,c3_v,f1];push_cast;linarith [hθ.1],
    by
     simp only [c3_w,c3_v,f1];push_cast;linarith [hθ.2]⟩,
   ⟨by
    simp only [c3_x,c3_v,f2];push_cast;linarith [hθ.1],
    by
     simp only [c3_x,c3_v,f2];push_cast;linarith [hθ.2]⟩⟩
 have : (ae (volume.restrict J)).NeBot:=ae_neBot.mpr (by simp [j.ne'])
 rcases ((ae_restrict_of_ae_restrict_of_subset g hae).and
  (ae_restrict_mem measurableSet_Ioo)).exists with ⟨θ,hmax,hθJ⟩
 have n:=g hθJ
 have G : c3_w θ=4*(θ-1/4):=by simp only [c3_w,c3_v,(v θ hθJ).1];push_cast;ring
 rcases f θ n ((min_le_left _ _).trans (by linarith [hθJ.2])) with ⟨hb2K,he2b⟩
 have w : |2*(e θ).re|≤36:=by
  have : 2*(e θ).re=2*(c3_z θ*ep1 (c3_w θ)).re+2*(ep2 (c3_x θ)).re:=by simp [e];ring
  have H : |2*(ep2 (c3_x θ)).re|≤2*‖ep2 (c3_x θ)‖:=by
   rw [abs_mul,abs_of_pos zero_lt_two];linarith [abs_re_le_norm (ep2 (c3_x θ))]
  linarith [this▸abs_add_le (2*(c3_z θ*ep1 (c3_w θ)).re) (2*(ep2 (c3_x θ)).re),b θ n,H]
 have Q : ‖expPartialSum sepSplitSeq (4*M) θ‖≤C*37:=
  ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
   ((le_iSup (fun N=>ofReal ‖expPartialSum sepSplitSeq N θ‖) (4*M)).trans
    hmax)).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
 have x : (1/2 : ℝ)≤sin (2*pi*θ):=by
  rw [show 2*pi*θ=2*pi*(θ-1/4)+pi/2 by ring,sin_add_pi_div_two,←cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity)
   (sub_nonneg.mpr ((le_add_of_nonneg_right (by positivity)).trans hθJ.1.le)))
   (by linarith only [pi_pos]) (by
    have h8 : (1 : ℝ)/(128*M)≤1/128:=one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith only [hθJ.2,h8,pi_pos])
 have l : log (M : ℝ)/2≤(expPartialSum (powerSeq 1) M (c3_w θ)).re:=by
  rw [c3_B]
  refine ((by
   linarith [c3_S M (by omega)] : log M/2≤
   (1/2 : ℝ)*∑ k∈Finset.Icc 1 M,1/(k : ℝ))).trans ?_
  rw [mul_sum];refine sum_le_sum fun k hk => ?_;have L:=Finset.mem_Icc.mp hk
  rw [powerSeq,if_neg (by omega),rpow_neg_one,mul_one_div]
  rw [inv_mul_eq_div];refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [←cos_pi_div_three]
  have R : (k : ℝ)*c3_w θ≤1/32:=(mul_le_mul (by exact_mod_cast L.2 : (k : ℝ)≤M) (by
     rw [G,show (4 : ℝ)/(128*M)=4*(1/(128*M)) by ring];linarith [hθJ.2] :
     c3_w θ≤4/(128*(M : ℝ)))
    n.2.1.1.le t.le).trans_eq (by field_simp;ring)
  exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) n.2.1.1.le)
   (by linarith only [pi_pos]) (by nlinarith only [R,pi_pos,pi_lt_four_aux])
 have y : log (M : ℝ)/2≤‖expPartialSum c3_s (4*M) θ‖:=by
  rw [c3_L,norm_mul,c3_A,abs_of_pos (by linarith)]
  nlinarith only [x,l.trans ((le_abs_self _).trans (abs_re_le_norm _)),
   log_nonneg (by linarith : (1 : ℝ)≤M)]
 have z : 74*C+10≤log (M : ℝ):=(le_log_iff_exp_le t).mpr
  ((le_ceil _).trans (by exact_mod_cast (by omega : ceil _≤M)))
 have s:=norm_sub_norm_le (expPartialSum c3_s (4*M) θ) (-expPartialSum c3_t (4*M) θ)
 rw [sub_neg_eq_add,norm_neg,←d] at s;linarith [hb2K (4*M)]
private lemma c3_V (K : ℕ) :
 2 * sqrt ((K + 1 : ℕ) : ℝ) - 2 ≤ (∑ k ∈ Finset.Icc 1 K, powerSeq (1 / 2) k) ∧
  (∑ k ∈ Finset.Icc 1 K, powerSeq (1 / 2) k) ≤ 2 * sqrt (K : ℝ) := by
 have hd : ∀ a : ℕ,(sqrt (a+1 : ℝ)-sqrt (a : ℝ)) * (sqrt (a+1 : ℝ)+sqrt (a : ℝ))=1:=fun a=>by
  rw [mul_comm,←sq_sub_sq,sq_sqrt (by positivity),sq_sqrt (by positivity)];ring
 induction K with
 | zero=>simp
 | succ m ih =>
  rw [c3_a,sum_insert (by simp),c3_F (by omega)]
  have b : 0<sqrt ((m+1 : ℕ) : ℝ):=sqrt_pos.mpr (by positivity)
  have c : 2*(sqrt ((m+1+1 : ℕ) : ℝ)-sqrt ((m+1 : ℕ) : ℝ))≤1/sqrt ((m+1 : ℕ) : ℝ):=by
   have h1:=hd (m+1);rw [le_div_iff₀ b];push_cast at h1 ⊢
   nlinarith only [h1,sqrt_le_sqrt (show (m : ℝ)+1≤m+1+1 by linarith only)]
  have d : 1/sqrt ((m+1 : ℕ) : ℝ)≤2*(sqrt ((m+1 : ℕ) : ℝ)-sqrt (m : ℝ)):=by
   rw [div_le_iff₀ b];push_cast
   nlinarith only [hd m,sqrt_le_sqrt (show (m : ℝ)≤m+1 by linarith only)]
  exact ⟨by linarith [ih.1],by linarith [ih.2]⟩
private lemma c3_Wb {ep2 : ℝ → ℂ}
 (p : ∀ θ ∈ c3_y, ∀ N, ‖expPartialSum c3_t N θ - ep2 (c3_x θ)‖ ≤
  powerSeq (1 / 2) (N / 4 + 1) / sin (pi * c3_x θ))
 (a : IsConvexNullSeq (powerSeq (1 / 2)))
 (b : ∀ x : ℝ, |x| ≤ 1 / 40000 → (99 / 100 : ℝ) ≤ cos x)
 {θ : ℝ} (hθ : θ ∈ c3_y) (F : |c3_x θ - 1 / 2| ≤ 1 / 160000) :
 |2 * (ep2 (c3_x θ)).re| ≤ 51 / 20 := by
 let e₂ (u : ℝ) : ℂ := ep2 (c3_x u)
 have l : (99/100 : ℝ)≤sin (pi*c3_x θ):=by
  rw [show pi*c3_x θ=pi*(c3_x θ-1/2)+pi/2 by ring,sin_add_pi_div_two]
  exact b _ (by
   rw [abs_mul,abs_of_pos pi_pos];nlinarith only [F,pi_lt_four_aux,abs_nonneg (c3_x θ-1/2)])
 have a2 : |(e₂ θ).re-(expPartialSum (powerSeq (1/2)) 36 (c3_x θ)).re|≤5/27:=by
  have h1:=p θ hθ (4*36)
  rw [c3_P,show 4*36/4=36 by omega,norm_sub_rev] at h1
  have G : powerSeq (1/2) 37≤1/6:=by
   rw [c3_F (by omega)];exact one_div_le_one_div_of_le (by norm_num)
    (le_sqrt_of_sq_le (by norm_num))
  exact (sub_re _ _▸abs_re_le_norm _).trans
   (h1.trans ((div_le_div₀ (by norm_num) G (by norm_num) l).trans (by norm_num)))
 have H : |(expPartialSum (powerSeq (1/2)) 36 (c3_x θ)).re -
  (expPartialSum (powerSeq (1/2)) 36 (1/2)).re|≤1/12:=by
  simp only [c3_B,←Finset.sum_sub_distrib,←mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => ?_).trans (by
    norm_num :
    (∑ _k∈Finset.Icc (1 : ℕ) 36,(36*8/160000 : ℝ))≤1/12))
  have J:=Finset.mem_Icc.mp hk
  rw [abs_mul,abs_of_nonneg (convexNull_nonneg a J.1)]
  refine (mul_le_of_le_one_left (abs_nonneg _)
   (by simpa [powerSeq] using convexNull_le a le_rfl J.1)).trans
   ((abs_cos_sub_cos_le _ _).trans ?_)
  rw [show 2*pi*k*c3_x θ-2*pi*k*(1/2) =
   (2*pi*k)*(c3_x θ-1/2) by ring,abs_mul,abs_of_nonneg (by positivity)]
  nlinarith only [pi_lt_four_aux,pi_pos,abs_nonneg (c3_x θ-1/2),mul_le_mul
   (by exact_mod_cast J.2 : (k : ℝ)≤36) F (abs_nonneg _) (by norm_num)]
 have c : ∀ m : ℕ,(expPartialSum (powerSeq (1/2)) (2*(m+1)) (1/2)).re =
  (expPartialSum (powerSeq (1/2)) (2*m) (1/2)).re -
   powerSeq (1/2) (2*m+1)+powerSeq (1/2) (2*m+2):=fun m=>by
  have hu : Finset.Icc 1 (2*(m+1)) =insert (2*m+2) (insert (2*m+1) (Finset.Icc 1 (2*m))):=by
   ext;simp only [Finset.mem_Icc,Finset.mem_insert];omega
  rw [c3_B,c3_B,hu,sum_insert (by simp),sum_insert (by simp)]
  have hc : ∀ k : ℕ,cos (2*pi*(k : ℝ)*(1/2))=(-1 : ℝ)^k:=fun k=>by
   rw [show 2*pi*(k : ℝ)*(1/2)=(k : ℝ)*pi by ring,cos_nat_mul_pi]
  rw [hc,hc,Even.neg_one_pow ⟨m+1,by omega⟩,Odd.neg_one_pow ⟨m,by omega⟩];ring
 have a3 : ∀ m,(expPartialSum (powerSeq (1/2)) (2*m) (1/2)).re≤0:=fun m=>by
  induction m with
  | zero=>simp [expPartialSum]
  | succ j ih=>rw [c];linarith [convexNull_le a (by omega) (by omega : 2*j+1≤2*j+2)]
 have D : ∀ j,-1+powerSeq (1/2) (2*(j+1))≤
  (expPartialSum (powerSeq (1/2)) (2*(j+1)) (1/2)).re:=fun j=>by
  induction j with
  | zero=>rw [c 0];simp [expPartialSum,powerSeq]
  | succ i ih =>
   rw [c (i+1),show 2*(i+1+1)=2*(i+1)+2 by omega]
   linarith [convexNull_le a (by omega : 1≤2*(i+1)) (by omega : 2*(i+1)≤2*(i+1)+1)]
 have ad : |(expPartialSum (powerSeq (1/2)) 36 (1/2)).re|≤1:=abs_le.mpr
  ⟨by linarith [D 17,convexNull_nonneg a (by omega : 1≤36)],by linarith [a3 18]⟩
 have t1:=abs_sub_le (e₂ θ).re (expPartialSum (powerSeq (1/2)) 36 (c3_x θ)).re
  (expPartialSum (powerSeq (1/2)) 36 (1/2)).re
 have t2:=abs_sub_le (e₂ θ).re (expPartialSum (powerSeq (1/2)) 36 (1/2)).re 0
 rw [sub_zero,sub_zero] at t2;rw [abs_mul,abs_of_pos zero_lt_two];linarith
private lemma c3_Wo {ep1 ep2 : ℝ → ℂ}
 (A : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun N => expPartialSum (powerSeq 1) N u) atTop (nhds (ep1 u)))
 (g : ∀ u ∈ Ioo (0 : ℝ) 1, ep1 (1 - u) = star (ep1 u))
 (p : ∀ θ ∈ c3_y, ∀ N, ‖expPartialSum c3_t N θ - ep2 (c3_x θ)‖ ≤
  powerSeq (1 / 2) (N / 4 + 1) / sin (pi * c3_x θ))
 (C : IsConvexNullSeq (powerSeq 1)) (a : IsConvexNullSeq (powerSeq (1 / 2)))
 {θ : ℝ} (hθ : θ ∈ c3_y) (hz' : 2 * (c3_z θ * ep1 (c3_w θ)).re + 2 * (ep2 (c3_x θ)).re = 0)
 (t : 0 < min (c3_w θ) (1 - c3_w θ)) (E : min (c3_w θ) (1 - c3_w θ) ≤ 1 / 160000)
 (q : ℤ) (hq : |4 * θ - (q : ℝ)| = min (c3_w θ) (1 - c3_w θ))
 (r : ℤ) (hr : q = 2 * r + 1) : False := by
 let e₁ (u : ℝ) : ℂ := c3_z u * ep1 (c3_w u); let e₂ (u : ℝ) : ℂ := ep2 (c3_x u)
 set m₁ := min (c3_w θ) (1 - c3_w θ)
 have W : ∀ k : ℤ, |(-1 : ℝ) ^ k| = 1 := fun k => by simp [abs_zpow]
 have b : ∀ x : ℝ, |x| ≤ 1 / 40000 → (99 / 100 : ℝ) ≤ cos x := fun x hx => by
  linarith [one_sub_sq_div_two_le_cos (x := x), sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) hx 2]
 have F : |c3_x θ-1/2|≤1/160000:=(c3_J θ).trans_le E
 have B : |2 * (e₂ θ).re| ≤ 51 / 20 := c3_Wb p a b hθ F
 set δ : ℝ:=4*θ-q
 have y : (99/100 : ℝ)≤|sin (2*pi*θ)|:=by
  rw [show 2*pi*θ=((pi/2)*δ+pi/2)+r*pi by
   dsimp only [δ];rw [hr];push_cast;ring,
   sin_add_int_mul_pi,abs_mul,W,one_mul,sin_add_pi_div_two]
  exact (b _ (by
   rw [abs_mul,abs_of_pos (by positivity),hq]
   nlinarith only [E,pi_lt_four_aux,show 0≤m₁ from (abs_nonneg _).trans_eq hq])).trans
   (le_abs_self _)
 have L : (e₁ θ).re = -2*sin (2*pi*θ) * (-sin (pi*δ)*(ep1 (c3_w θ)).re +
   cos (pi*δ)*(ep1 (c3_w θ)).im):=by
  have a4 : eChar (-2) θ=(-cos (pi*δ) : ℝ) + (sin (pi*δ) : ℂ)*I:=by
   rw [eChar,show (2 : ℂ)*↑pi*↑((-2 : ℤ) : ℝ)*↑θ*I =((-(pi*δ)-pi : ℝ) : ℂ)*I +
     (-r : ℤ)*((2 : ℂ)*↑pi*I) by
     dsimp only [δ];rw [hr];push_cast;ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,exp_ofReal_mul_I,
    cos_sub_pi,sin_sub_pi,cos_neg,sin_neg];push_cast;ring
  simp only [e₁,c3_z,a4,mul_re,mul_im,add_re,add_im,neg_re,neg_im,ofReal_re,ofReal_im,I_re,
   I_im,Complex.re_ofNat,Complex.im_ofNat];ring
 have z : ∀ w,0<w→w≤1/160000→(7/10 : ℝ)≤(ep1 w).im:=fun w hw0 hw1 =>
  ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (A w ⟨hw0,by linarith⟩))
   ((Filter.eventually_ge_atTop (floor (pi/(2*pi*w)))).mono fun M hM=>by
     change _≤(expPartialSum (powerSeq 1) M w).im;rw [c3_C]
     exact c3_R (by positivity) (by nlinarith only [hw0,hw1,pi_lt_four_aux]) hM)
 have X : (7/10 : ℝ)≤|(ep1 (c3_w θ)).im|:=by
  rcases le_total (c3_w θ) (1-c3_w θ) with h | h
  · exact (z _ hθ.2.1.1 (min_eq_left h▸E)).trans (le_abs_self _)
  · have h1:=z _ (sub_pos.mpr hθ.2.1.2) (min_eq_right h▸E)
    rw [g _ hθ.2.1,Complex.star_def,Complex.conj_im] at h1
    exact abs_neg (ep1 (c3_w θ)).im▸h1.trans (le_abs_self _)
 have Y : (99/100 : ℝ)≤cos (pi*δ):=
  b _ (by rw [abs_mul,abs_of_pos pi_pos,hq];nlinarith only [E,pi_lt_four_aux,show 0≤m₁ from
   (abs_nonneg _).trans_eq hq])
 have O : |sin (pi*δ)*(ep1 (c3_w θ)).re|≤1/35:=by
  set s:=sqrt m₁;have Z : 0<s:=sqrt_pos.mpr t;have P : s^2=m₁:=sq_sqrt t.le
  have a5 : s≤1/400:=le_of_sq_le_sq (by rw [P];linarith) (by norm_num)
  set K:=floor (1/s)
  have af : ‖expPartialSum (powerSeq 1) K (c3_w θ)‖≤1/s:=
   (c3_D K _).trans (floor_le (by positivity))
  have a2 : ‖expPartialSum (powerSeq 1) K (c3_w θ)-ep1 (c3_w θ)‖≤1/(2*s):=by
   refine (c3_H C hθ.2.1 (A _ hθ.2.1) K).trans ?_
   have a6 : powerSeq 1 (K+1)≤s:=by
    simp only [powerSeq,Nat.add_one_ne_zero,↓reduceIte,rpow_neg_one,←one_div]
    exact (one_div_le (by positivity) Z).mpr (by exact_mod_cast (Nat.lt_floor_add_one (1/s)).le)
   exact (div_le_div₀ Z.le a6 (by positivity) (c3_c hθ.2.1)).trans_eq
    (by change s/(2*m₁)=_;rw [←P];field_simp)
  have Q : |(ep1 (c3_w θ)).re|≤3/(2*s):=(abs_re_le_norm _).trans (by
    have h:=norm_sub_norm_le (ep1 (c3_w θ)) (expPartialSum (powerSeq 1) K (c3_w θ))
    rw [norm_sub_rev] at h
    linarith [show 1/s+1/(2*s)=3/(2*s) by field_simp;ring])
  have a7 : |sin (pi*δ)|≤4*s^2:=by
   have hs:=abs_sin_le_abs (x:=pi*δ)
   rw [abs_mul,abs_of_pos pi_pos,hq,←P] at hs;nlinarith only [hs,sq_nonneg s,pi_lt_four_aux]
  rw [abs_mul]
  exact ((mul_le_mul a7 Q (abs_nonneg _) (by positivity)).trans_eq
   (by field_simp;ring : 4*s^2*(3/(2*s))=6*s)).trans (by linarith)
 have R : (66/100 : ℝ)≤
  |-sin (pi*δ)*(ep1 (c3_w θ)).re + cos (pi*δ)*(ep1 (c3_w θ)).im|:=by
  have h1 : (693/1000 : ℝ)≤|cos (pi*δ)*(ep1 (c3_w θ)).im|:=by
   rw [abs_mul,abs_of_pos (by linarith only [Y])];nlinarith only [Y,X]
  have h2:=abs_add_le (-sin (pi*δ)*(ep1 (c3_w θ)).re +
   cos (pi*δ)*(ep1 (c3_w θ)).im) (sin (pi*δ)*(ep1 (c3_w θ)).re)
  rw [neg_mul] at h2 ⊢;rw [neg_add_cancel_comm] at h2;linarith
 have a8 : (26/10 : ℝ) < |2*(e₁ θ).re|:=by
  rw [abs_mul,abs_of_pos zero_lt_two,L,abs_mul,abs_mul,show |(-2 : ℝ)| = 2 by norm_num]
  linarith only [mul_le_mul y R (by norm_num) (abs_nonneg (sin (2*pi*θ)))]
 linarith [show |2*(e₁ θ).re| = |2*(e₂ θ).re| by
  rw [show 2*(e₁ θ).re = -(2*(e₂ θ).re) by linarith,abs_neg]]
private lemma c3_W (ep1 ep2 : ℝ → ℂ) (A : ∀ u ∈ Ioo (0 : ℝ) 1,
  Tendsto (fun N => expPartialSum (powerSeq 1) N u) atTop (nhds (ep1 u)))
 (T : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ N, ‖expPartialSum (powerSeq 1) N u‖ ≤ powerSeq 1 1 / sin (pi * u))
 (U : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ N,
  ‖expPartialSum (powerSeq (1 / 2)) N u‖ ≤ powerSeq (1 / 2) 1 / sin (pi * u))
 (f : ∀ N θ, expPartialSum sepSplitSeq N θ = expPartialSum c3_s N θ + expPartialSum c3_t N θ)
 (n : HasSepLocalL2Symbol sepSplitSeq c3_y (fun θ => c3_z θ * ep1 (c3_w θ) + ep2 (c3_x θ)))
 (d : ∀ θ ∈ c3_y, |2 * (c3_z θ * ep1 (c3_w θ)).re| ≤ 32)
 (g : ∀ u ∈ Ioo (0 : ℝ) 1, ep1 (1 - u) = star (ep1 u))
 (o : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ K : ℕ, 1 ≤ K → min u (1 - u) ≤ 1 / (4 * (K : ℝ)) →
  sqrt ((K + 1 : ℕ) : ℝ) / 4 - 4 ≤ 2 * (ep2 u).re)
 (p : ∀ θ ∈ c3_y, ∀ N, ‖expPartialSum c3_t N θ - ep2 (c3_x θ)‖ ≤
  powerSeq (1 / 2) (N / 4 + 1) / sin (pi * c3_x θ)) :
 IsClosed (sepOperatorKernel sepSplitSeq) := by
 have C : IsConvexNullSeq (powerSeq 1):=(powerSeq_classification 1 one_pos).1
 have a : IsConvexNullSeq (powerSeq (1/2)):=(powerSeq_classification (1/2) (by norm_num)).1
 let e₁ (θ : ℝ) : ℂ:=c3_z θ*ep1 (c3_w θ);let e₂ (θ : ℝ) : ℂ:=ep2 (c3_x θ)
 let e (θ : ℝ) : ℂ:=e₁ θ+e₂ θ
 refine ((sep_and_oneSided_isClosed_iff sepSplitSeq).2 c3_y e n).2.2.1.mpr ⟨600000,by
   norm_num,(ae_restrict_iff' (n.1.inter
    (measurableSet_eq_fun (Complex.measurable_re.comp n.2.2.1) measurable_const))).mpr
    (Eventually.of_forall fun θ ⟨hθ,hz⟩ =>
     iSup_le fun N=>ofReal_le_ofReal ?_)⟩
 have a9 : ‖expPartialSum sepSplitSeq N θ‖≤
  ‖expPartialSum c3_s N θ‖+‖expPartialSum c3_t N θ‖:=f N θ▸norm_add_le _ _
 have hz' : 2*(e₁ θ).re+2*(e₂ θ).re=0:=by have : (e₁ θ).re+(e₂ θ).re=0:=hz;linarith
 have V : (1/90000 : ℝ)<min (c3_x θ) (1-c3_x θ):=by
  by_contra a0
  have D:=o _ hθ.2.2 22500 (by omega)
   (by simpa only [show (4 : ℝ)*((22500 : ℕ) : ℝ)=90000 by norm_num] using le_of_not_gt a0)
  have hs : (67/2 : ℝ)≤2*(ep2 (c3_x θ)).re:=
   ((by norm_num : (67/2 : ℝ)≤150/4-4).trans (sub_le_sub_right
    (div_le_div_of_nonneg_right (le_sqrt_of_sq_le (by norm_num)) (by norm_num)) 4)).trans D
  have hb:=(abs_le.mp (d θ hθ)).1;dsimp only [e₁,e₂] at hz';linarith only [hz',hs,hb]
 have aa : ‖expPartialSum c3_t N θ‖≤45000:=by
  rw [c3_P];refine (U _ hθ.2.2 _).trans ?_
  rw [show powerSeq (1/2) 1=1 by simp [powerSeq]]
  exact (one_div_le_one_div_of_le (by norm_num)
   ((by linarith : (1/45000 : ℝ)≤_).trans (c3_c hθ.2.2))).trans (by norm_num)
 set m₁:=min (c3_w θ) (1-c3_w θ);have t : 0<m₁:=lt_min hθ.2.1.1 (sub_pos.mpr hθ.2.1.2)
 have v : ‖expPartialSum (powerSeq 1) (N/4) (c3_w θ)‖≤1/(2*m₁):=by
  refine (T _ hθ.2.1 _).trans ?_;rw [show powerSeq 1 1=1 by simp [powerSeq]]
  exact one_div_le_one_div_of_le (by positivity) (c3_c hθ.2.1)
 by_cases h1 : (1/160000 : ℝ)<m₁
 · have : ‖expPartialSum (powerSeq 1) (N/4) (c3_w θ)‖≤80000:=
    v.trans ((one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<1/80000)
     (by linarith)).trans (by norm_num))
   have ab : ‖c3_z θ‖≤2:=by rw [c3_A];linarith [abs_sin_le_one (2*pi*θ)]
   linarith only [a9, aa, c3_O N θ, mul_le_mul ab this
     (norm_nonneg (expPartialSum (powerSeq 1) (N/4) (c3_w θ))) zero_le_two]
 · have E : m₁≤1/160000:=le_of_not_gt h1
   obtain ⟨q,hq⟩ : ∃ q : ℤ,|4*θ-(q : ℝ)| = m₁:=by
    rcases le_total (c3_w θ) (1-c3_w θ) with h | h
    · exact ⟨⌊4*θ⌋,(abs_of_pos hθ.2.1.1).trans (min_eq_left h).symm⟩
    · exact ⟨⌊4*θ⌋+1,by
       change _=min _ _;rw [min_eq_right h,show 4*θ-((⌊4*θ⌋+1 : ℤ) : ℝ) = -(1-c3_w θ) by
        dsimp only [c3_w,c3_v];push_cast;ring,abs_neg,abs_of_pos (sub_pos.mpr hθ.2.1.2)]⟩
   have W : ∀ r : ℤ,|(-1 : ℝ)^r| = 1:=fun r=>by simp [abs_zpow]
   have b : ∀ x : ℝ,|x|≤1/40000→(99/100 : ℝ)≤cos x:=fun x hx=>by
    linarith [one_sub_sq_div_two_le_cos (x:=x),sq_abs x▸pow_le_pow_left₀ (abs_nonneg x) hx 2]
   rcases Int.even_or_odd q with ⟨r,hr⟩ | ⟨r,hr⟩
   · have ac : |sin (2*pi*θ)|≤2*m₁:=by
      rw [show 2*pi*θ=(pi/2)*(4*θ-q)+r*pi by
       rw [hr];push_cast;ring,
       sin_add_int_mul_pi,abs_mul,W,one_mul]
      have hs:=abs_sin_le_abs (x:=(pi/2)*(4*θ-q))
      rw [abs_mul,abs_of_pos (half_pos pi_pos),hq] at hs
      nlinarith only [hs,pi_lt_four_aux,show 0≤m₁ from (abs_nonneg _).trans_eq hq]
     have a1:=c3_O N θ;rw [c3_A] at a1
     have : 2 * |sin (2*pi*θ)| * ‖expPartialSum (powerSeq 1) (N/4) (c3_w θ)‖≤2:=
      (mul_le_mul (by linarith : 2 * |sin (2*pi*θ)|≤4*m₁) v
       (norm_nonneg _) (by positivity)).trans_eq (by field_simp;ring)
     linarith
   · exact (c3_Wo A g p C a hθ hz' t E q hq r hr).elim
private lemma c3_Y (d : ℝ → ℂ) (b : IsConvexNullSeq (powerSeq (1 / 2))) (n : ∀ u ∈ Ioo (0 : ℝ) 1,
  Tendsto (fun N => expPartialSum (powerSeq (1 / 2)) N u) atTop (nhds (d u)))
 (o : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ N,
  ‖expPartialSum (powerSeq (1 / 2)) N u‖ ≤ powerSeq (1 / 2) 1 / sin (pi * u))
 (f : ∀ u ∈ Ioo (0 : ℝ) 1, d (1 - u) = star (d u))
 (g : ∀ (a : ℕ → ℝ) M u, expPartialSum a M (1 - u) = star (expPartialSum a M u)) :
 (∀ u ∈ Ioo (0 : ℝ) 1, ∀ K : ℕ, 1 ≤ K → min u (1 - u) ≤ 1 / (4 * (K : ℝ)) →
  sqrt ((K + 1 : ℕ) : ℝ) / 4 - 4 ≤ 2 * (d u).re) ∧
 (∀ u ∈ Ioo (0 : ℝ) 1, ∀ M,
  ‖expPartialSum (powerSeq (1 / 2)) M u‖ ≤ 160 * (1 + |2 * (d u).re|)) := by
 have e : powerSeq (1/2) 1=1:=by simp [powerSeq]
 have c : ∀ u∈Ioo (0 : ℝ) 1,∀ K : ℕ,1≤K→min u (1-u)≤1/(4*(K : ℝ))→
  sqrt ((K+1 : ℕ) : ℝ)/4-4≤2*(d u).re:=fun u hu K hK hm=>by
  set v:=min u (1-u)
  have p : v∈Ioo (0 : ℝ) 1:=⟨lt_min hu.1 (sub_pos.mpr hu.2),(min_le_left _ _).trans_lt hu.2⟩
  have j : (d v).re=(d u).re:=by
   rcases le_total u (1-u) with h | h
   · rw [show v=u from min_eq_left h]
   · simp [show v=1-u from min_eq_right h,f u hu]
  have r:=convexNull_fejer_lower b p ((((continuous_re.tendsto _).comp (n v p)).const_mul 2).congr
    fun N=>(cosinePartialSum_re_exp (a:=powerSeq (1/2)) (N:=N) (θ:=v)).symm) hK hm
  have h1:=mul_le_mul_of_nonneg_right (show (1/4 : ℝ)≤4/pi^2 by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)];nlinarith only [pi_lt_four_aux,pi_pos])
   (Finset.sum_nonneg (s:=Finset.Icc 1 K) fun k hk=>mul_nonneg (sq_nonneg ((k+1 : ℕ) : ℝ))
    (b.2.1 k (Finset.mem_Icc.mp hk).1))
  have t:=sq_diff2_identity (powerSeq (1/2)) hK
  set s1:=sqrt ((K+1 : ℕ) : ℝ);set s2:=sqrt ((K+2 : ℕ) : ℝ)
  have i : 0<s1:=sqrt_pos.mpr (by positivity)
  have q : 0<s2:=sqrt_pos.mpr (by positivity)
  have w : ((K+1 : ℕ) : ℝ)^2 * (powerSeq (1/2) (K+1)-powerSeq (1/2) (K+2))≤s1:=by
   rw [c3_F (by omega),c3_F (by omega),div_sub_div _ _ i.ne' q.ne',one_mul,mul_one,
    mul_div_assoc',div_le_iff₀ (mul_pos i q)]
   have hd : (s2-s1)*(s2+s1)=1:=by
    rw [mul_comm,←sq_sub_sq,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    push_cast;ring
   have A : s1≤s2:=sqrt_le_sqrt (by exact_mod_cast (by omega : K+1≤K+2))
   have : (s2-s1)*(2*s1)≤1:=by nlinarith only [hd,A,i]
   rw [←sq_sqrt (Nat.cast_nonneg (K+1))];change (s1^2)^2*(s2-s1)≤_
   nlinarith only [this,A,i,q,mul_pos i (sq_pos_of_pos i)]
  have x : (K : ℝ)*powerSeq (1/2) (K+1)≤s1:=by
   rw [c3_F (by omega),mul_one_div,div_le_iff₀ i,←sq,sq_sqrt (by positivity)]
   push_cast;linarith
  rw [e] at r t;rw [←j]
  linarith [cesaroExcess_sum_eq (powerSeq (1/2)) K,(c3_V K).1,
   convexNull_nonneg b (by omega : 1≤2),
   e▸convexNull_le b le_rfl (by omega : 1≤2),
   e▸convexNull_le b le_rfl (by omega : 1≤K+1),i.le]
 refine ⟨c,fun u hu M => ?_⟩
 set v:=min u (1-u);have y : 0<v:=lt_min hu.1 (sub_pos.mpr hu.2)
 by_cases l : (1/8 : ℝ)<v
 · have hb : ‖expPartialSum (powerSeq (1/2)) M u‖≤4:=(e▸o u hu M).trans
    ((one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<1/4)
     ((by linarith : (1/4 : ℝ)≤2*v).trans (c3_c hu))).trans (by norm_num))
   linarith [abs_nonneg (2*(d u).re)]
 · set K:=floor (1/(4*v))
   have B : 2≤K:=Nat.le_floor (by push_cast;rw [le_div_iff₀ (by positivity)];linarith)
   have z : v≤1/(4*(K : ℝ)):=(le_div_iff₀ (by positivity)).mpr
    (by linarith [(le_div_iff₀ (by positivity : 0<4*v)).mp (floor_le (by positivity : 0≤1/(4*v)))])
   have m : ‖expPartialSum (powerSeq (1/2)) M u‖=‖expPartialSum (powerSeq (1/2)) M v‖:=by
    rcases le_total u (1-u) with h | h
    · rw [show v=u from min_eq_left h]
    · rw [show v=1-u from min_eq_right h,g,norm_star]
   rw [m]
   linarith [convexNull_exp_le_partial b y (le_of_not_gt l) rfl M,(c3_V K).2,c u hu K (by omega) z,
    sqrt_le_sqrt (show (K : ℝ)≤((K+1 : ℕ) : ℝ) by push_cast;linarith),
    le_sqrt_of_sq_le (show (1 : ℝ)^2≤((K+1 : ℕ) : ℝ) by push_cast;linarith),
    le_abs_self (2*(d u).re),abs_nonneg (2*(d u).re)]
private lemma c3_m2 : ¬ Summable (fun n : ℕ => (sepSplitSeq (n + 1)) ^ 2) ∧
  Dense (operatorDomain sepSplitSeq) ∧
  Dense (sepOperatorDomain sepSplitSeq) ∧
  IsClosed (operatorGraph sepSplitSeq) ∧
  IsClosed (operatorKernel sepSplitSeq) ∧
  IsClosed (sepOperatorKernel sepSplitSeq) ∧
  IsClosed (leftOperatorGraph sepSplitSeq) ∧
  IsClosed (rightOperatorGraph sepSplitSeq) ∧
  ¬ IsClosed (sepOperatorGraph sepSplitSeq) := by
 have s : ¬ Summable (fun n : ℕ => (sepSplitSeq (n+1))^2):=fun hs=>by
  have hc : Summable (fun m : ℕ => (sepSplitSeq (4*m+3+1))^2):=hs.comp_injective fun _ _ h=>by omega
  have he : (fun m : ℕ => (sepSplitSeq (4*m+3+1))^2) =
   fun m : ℕ => ((m+1 : ℕ) : ℝ)⁻¹:=funext fun m=>by
   rw [show 4*m+3+1=4*(m+1) by omega];unfold sepSplitSeq
   rw [if_neg (by omega),if_neg (by omega),if_pos ⟨by omega,by omega⟩,
    show 4*(m+1)/4=m+1 by omega,mul_pow,←pow_mul,mul_comm _ 2,pow_mul,
    neg_one_sq,one_pow,one_mul,←rpow_natCast _ 2,
    ←rpow_mul (Nat.cast_nonneg _),
    show -(1/2 : ℝ)*((2 : ℕ) : ℝ) = -1 by norm_num,rpow_neg_one]
  rw [he,summable_nat_add_iff (f:=fun n : ℕ => (n : ℝ)⁻¹) 1] at hc;exact not_summable_natCast_inv hc
 have b : ∀ N θ,expPartialSum sepSplitSeq N θ =
  expPartialSum c3_s N θ+expPartialSum c3_t N θ:=fun N θ=>by
  simp only [expPartialSum,←Finset.sum_add_distrib]
  exact sum_congr rfl fun n _=>by rw [c3_u];push_cast;ring
 have v : IsConvexNullSeq (powerSeq 1):=(powerSeq_classification 1 zero_lt_one).1
 have j : IsConvexNullSeq (powerSeq (1/2)):=(powerSeq_classification (1/2) (by norm_num)).1
 rcases convexNull_hasSymbols v with ⟨ep1,hsp1,_,hpt1,hpt1C,_,hbd1⟩
 rcases convexNull_hasSymbols j with ⟨ep2,hsp2,_,hpt2,_,_,hbd2⟩
 have C : Measurable c3_v:=measurable_id.sub
  ((measurable_of_countable fun k : ℤ => (k : ℝ)).comp (measurable_to_countable' fun k=>by
   rw [show (fun x : ℝ => ⌊x⌋) ⁻¹' {k}=Ico (k : ℝ) (k+1) by ext;simp]
   exact measurableSet_Ico))
 have y : Measurable c3_w:=C.comp (by fun_prop)
 have z : Measurable c3_x:=C.comp (by fun_prop)
 have J : MeasurableSet c3_y:=measurableSet_Ioo.inter
  ((measurableSet_Ioo.preimage y).inter (measurableSet_Ioo.preimage z))
 have g : volume (Ico (0 : ℝ) 1 \ c3_y)=0:=
  measure_mono_null (t:=(fun k : ℤ => (k : ℝ)/8) '' Ico 0 8) (fun θ ⟨h1,h2⟩=>by
    by_contra U;apply h2
    have K : ∀ k : ℤ,8*θ≠k:=fun k hk=>U ⟨k,⟨by
      exact_mod_cast (by linarith [h1.1] : (0 : ℝ)≤k),
      by
       exact_mod_cast (by linarith [h1.2] : (k : ℝ)<8)⟩,by linarith⟩
    exact ⟨⟨lt_of_le_of_ne h1.1 fun h=>K 0 (by push_cast;linarith),h1.2⟩,
     ⟨lt_of_le_of_ne (fract_nonneg _) fun h =>
      K (2*⌊4*θ⌋) (by push_cast;linarith [sub_eq_zero.mp h.symm]),fract_lt_one _⟩,
     ⟨lt_of_le_of_ne (fract_nonneg _) fun h =>
      K (2*⌊4*θ+1/2⌋ - 1) (by push_cast;linarith [sub_eq_zero.mp h.symm]),
      fract_lt_one _⟩⟩)
   (((Set.finite_Ico (0 : ℤ) 8).image _).measure_zero _)
 let e₁ (θ : ℝ) : ℂ:=c3_z θ*ep1 (c3_w θ);let e₂ (θ : ℝ) : ℂ:=ep2 (c3_x θ)
 let e (θ : ℝ) : ℂ:=e₁ θ+e₂ θ
 have L : Measurable e:=
  (((Continuous.measurable (by unfold c3_z;have:=eChar_continuous (-2);fun_prop)).mul
   (hsp1.2.2.1.comp y)).add (hsp2.2.2.1.comp z))
 have l : ∀ θ∈c3_y,∀ N,‖expPartialSum c3_s N θ-e₁ θ‖≤2/(((N/4+1 : ℕ) : ℝ)*sin (pi*c3_w θ)) +
   2/((N/4+1 : ℕ) : ℝ):=fun θ hθ N=>by
  have h4 : ‖expPartialSum c3_s (4*(N/4)) θ-e₁ θ‖≤2/(((N/4+1 : ℕ) : ℝ)*sin (pi*c3_w θ)):=by
   rw [c3_L,←mul_sub,norm_mul,c3_A];have ht:=c3_H v hθ.2.1 (hpt1 _ hθ.2.1) (N/4)
   rw [show powerSeq 1 (N/4+1)=1/((N/4+1 : ℕ) : ℝ) by
    simp [powerSeq,rpow_neg_one],div_div] at ht
   have:=c3_e hθ.2.1
   exact (mul_le_mul (by linarith [abs_sin_le_one (2*pi*θ)]) ht
    (norm_nonneg _) zero_le_two).trans_eq (by ring)
  have P:=norm_add_le (expPartialSum c3_s N θ-expPartialSum c3_s (4*(N/4)) θ)
   (expPartialSum c3_s (4*(N/4)) θ-e₁ θ)
  rw [sub_add_sub_cancel] at P;linarith [c3_M N θ]
 have o : ∀ θ∈c3_y,∀ N,‖expPartialSum c3_t N θ-e₂ θ‖≤
  powerSeq (1/2) (N/4+1)/sin (pi*c3_x θ):=fun θ hθ N=>by
  rw [c3_P];exact c3_H j hθ.2.2 (hpt2 _ hθ.2.2) (N/4)
 have O : Tendsto (fun N : ℕ => 1/((N/4+1 : ℕ) : ℝ)) atTop (nhds 0):=by
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one]
   using tendsto_one_div_add_atTop_nhds_zero_nat.comp c3_G
 have D : ∀ θ∈c3_y,Tendsto (fun N=>expPartialSum c3_s N θ) atTop (nhds (e₁ θ)):=fun θ hθ =>
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) (l θ hθ) (by
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
    (O.const_mul (2/sin (pi*c3_w θ))).add (O.const_mul 2)))
 have p : HasSepLocalL2Symbol sepSplitSeq c3_y e:=by
  let E (k : ℕ) : Set ℝ:={θ∈c3_y | 1/((k+3 : ℕ) : ℝ)≤sin (pi*c3_w θ)∧
    1/((k+3 : ℕ) : ℝ)≤sin (pi*c3_x θ)}
  have Q : ∀ k,MeasurableSet (E k):=fun k=>J.inter
   ((measurableSet_le measurable_const (continuous_sin.measurable.comp
    (measurable_const.mul y))).inter
    (measurableSet_le measurable_const (continuous_sin.measurable.comp (measurable_const.mul z))))
  refine ⟨J,fun _ h=>Set.Ioo_subset_Ico_self h.1,L,
   ⟨E,fun k=>⟨Q k,fun _ h=>h.1,?_⟩,Set.ext fun θ=>⟨fun hθ => ?_,fun h=>by
    rcases Set.mem_iUnion.mp h with ⟨_,hθ,_⟩;exact hθ⟩⟩,
   fun F hF=>measure_mono_null (Set.sdiff_subset_sdiff_left hF.2.1) g⟩
  · set c : ℝ:=((k+3 : ℕ) : ℝ)
    let r (N : ℕ) : ℝ:=(2*c+2)*(1/((N/4+1 : ℕ) : ℝ)) + c*powerSeq (1/2) (N/4+1)
    have V : Tendsto (fun N=>ofReal (r N^2)) atTop (nhds 0):=by
     rw [←ENNReal.ofReal_zero];refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
     simpa [r] using ((O.const_mul (2*c+2)).add
      (((j.2.2.comp (Filter.tendsto_add_atTop_nat 1)).comp c3_G).const_mul c)).pow 2
    refine ennreal_squeeze (fun N=>(setLIntegral_mono' (Q k) fun θ ⟨hθ,hs1,hs2⟩ =>
     ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (?_ : _≤r N) 2)).trans
     (by
      rw [lintegral_const]
      have hv : volume (E k)≤1:=
       (measure_mono fun _ h=>Set.Ioo_subset_Ico_self h.1.1).trans (by simp)
      simpa using mul_le_mul_right hv (ofReal (r N^2)))) V
    have P : ‖expPartialSum sepSplitSeq N θ-e θ‖≤
     ‖expPartialSum c3_s N θ-e₁ θ‖+‖expPartialSum c3_t N θ-e₂ θ‖:=by
     simpa only [b,e,add_sub_add_comm] using norm_add_le
      (expPartialSum c3_s N θ-e₁ θ) (expPartialSum c3_t N θ-e₂ θ)
    have b1 : 2/(((N/4+1 : ℕ) : ℝ)*sin (pi*c3_w θ))≤2*c*(1/((N/4+1 : ℕ) : ℝ)):=
     (div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul_of_nonneg_left hs1 (by positivity))).trans_eq (by dsimp only [c];field_simp)
    have b2 : ‖expPartialSum c3_t N θ-e₂ θ‖≤c*powerSeq (1/2) (N/4+1):=
     (o θ hθ N).trans ((div_le_div_of_nonneg_left (convexNull_nonneg j (by omega))
      (by positivity) hs2).trans_eq (by dsimp only [c];field_simp))
    dsimp only [r];linarith [l θ hθ N,show 2*c*(1/((N/4+1 : ℕ) : ℝ)) +
     2/((N/4+1 : ℕ) : ℝ)=(2*c+2)*(1/((N/4+1 : ℕ) : ℝ)) by ring]
  · obtain ⟨k,hk⟩:=exists_nat_one_div_lt (lt_min (c3_e hθ.2.1) (c3_e hθ.2.2))
    have R : 1/((k+3 : ℕ) : ℝ)≤min (sin (pi*c3_w θ)) (sin (pi*c3_x θ)):=
     (one_div_le_one_div_of_le (by positivity : (0 : ℝ)<((k+1 : ℕ) : ℝ))
      (by exact_mod_cast (by omega : k+1≤k+3))).trans (by simpa using hk.le)
    exact Set.mem_iUnion.mpr ⟨k,hθ,R.trans (min_le_left _ _),R.trans (min_le_right _ _)⟩
 have G : HasLocalL2Symbol sepSplitSeq c3_y (fun θ=>2*(e θ).re):=by
  rcases p.2.2.2.1 with ⟨E,hE,hEun⟩
  refine ⟨J,p.2.1,measurable_const.mul (continuous_re.measurable.comp L),
   ⟨E,fun k=>⟨(hE k).1,(hE k).2.1,ennreal_squeeze (fun N => ?_) (by
     simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hE k).2.2
      (Or.inr (ENNReal.ofNat_ne_top : (4 : ENNReal)≠⊤)))⟩,hEun⟩,
   fun F hF=>measure_mono_null (Set.sdiff_subset_sdiff_left hF.2.1) g⟩
  rw [←lintegral_const_mul (4 : ENNReal) (f:=fun θ=>ofReal (‖expPartialSum sepSplitSeq N θ-e θ‖^2))
   (measurable_ofReal.comp (((continuous_expPartialSum _ N).measurable.sub L).norm.pow_const 2))]
  refine lintegral_mono fun θ => ?_
  rw [show (4 : ENNReal)=ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num),
   cosinePartialSum_re_exp]
  refine ofReal_le_ofReal ?_
  have hr:=abs_re_le_norm (expPartialSum sepSplitSeq N θ-e θ);rw [sub_re] at hr
  have h2:=pow_le_pow_left₀ (abs_nonneg _) hr 2;rw [sq_abs] at h2;linarith
 have d : ∀ θ∈c3_y,|2*(e₁ θ).re|≤32:=fun θ hθ =>
  le_of_tendsto ((((continuous_re.tendsto _).comp (D θ hθ)).const_mul 2).abs)
   (Eventually.of_forall fun N=>by
    change |2*(expPartialSum c3_s N θ).re|≤32;rw [←cosinePartialSum_re_exp];exact c3_Q N θ)
 have i : ∀ (a : ℕ→ℝ) M u,expPartialSum a M (1-u)=star (expPartialSum a M u):=fun a M u=>by
   simp only [expPartialSum_eq_sum_eChar,star_sum,star_mul]
   exact sum_congr rfl fun k _=>by
    rw [show star (a k : ℂ)=a k from Complex.conj_ofReal _,eChar_one_sub,eChar_neg,mul_comm]
 have A : ∀ {a : ℕ→ℝ} {ep : ℝ→ℂ},
  (∀ u∈Ioo (0 : ℝ) 1,Tendsto (fun N=>expPartialSum a N u) atTop (nhds (ep u)))→
  ∀ u∈Ioo (0 : ℝ) 1,ep (1-u)=star (ep u):=fun hp u hu =>
  tendsto_nhds_unique (hp _ ⟨sub_pos.mpr hu.2,by linarith [hu.1]⟩)
   (((continuous_star.tendsto _).comp (hp u hu)).congr fun M=>(i _ M u).symm)
 rcases c3_Y ep2 j hpt2 hbd2 (A hpt2) i with ⟨hp2Low,hp2Max⟩
 have q : IsClosed (operatorGraph sepSplitSeq):=
  (operatorGraph_isClosed_iff sepSplitSeq c3_y _ G).mpr ⟨12000,by
   norm_num,
   (ae_restrict_iff' J).mpr (Eventually.of_forall fun θ hθ =>
    iSup_le fun N=>ofReal_le_ofReal (by
     have W : cosinePartialSum sepSplitSeq N θ =
      cosinePartialSum c3_s N θ+2*(expPartialSum (powerSeq (1/2)) (N/4) (c3_x θ)).re:=by
      simp only [cosinePartialSum_re_exp,b,add_re,c3_P];ring
     have X : |2*(e₂ θ).re|≤|2*(e θ).re|+32:=by
      rw [show 2*(e₂ θ).re=2*(e θ).re+-(2*(e₁ θ).re) by
       dsimp only [e];rw [add_re];ring]
      linarith [abs_add_le (2*(e θ).re) (-(2*(e₁ θ).re)),abs_neg (2*(e₁ θ).re),d θ hθ]
     rw [W];linarith [abs_add_le (cosinePartialSum c3_s N θ)
      (2*(expPartialSum (powerSeq (1/2)) (N/4) (c3_x θ)).re),
      c3_Q N θ,hp2Max _ hθ.2.2 (N/4),
      show |2*(expPartialSum (powerSeq (1/2)) (N/4) (c3_x θ)).re|≤
       2*‖expPartialSum (powerSeq (1/2)) (N/4) (c3_x θ)‖ by
       rw [abs_mul,abs_of_pos zero_lt_two]
       linarith [abs_re_le_norm (expPartialSum (powerSeq (1/2)) (N/4) (c3_x θ))],
      X,abs_nonneg (2*(e θ).re)]))⟩
 have B : ∀ u∈Ioo (0 : ℝ) 1,∀ M,‖expPartialSum (powerSeq 1) M u‖≤10000*(1+‖ep1 u‖):=fun u hu M=>by
  have H : powerSeq 1 1=1:=by simp [powerSeq]
  have T : ∀ w : ℝ,0<w→w≤1/8→‖expPartialSum (powerSeq 1) M w‖≤10000*(1+‖ep1 w‖):=fun w hw0 hw1=>by
   linarith [H▸convexNull_oneSided_near v hpt1 hpt1C hw0 hw1 M,norm_nonneg (ep1 w)]
  by_cases h1 : u≤1/8
  · exact T u hu.1 h1
  · by_cases h2 : 7/8≤u
    · simpa [i,A hpt1 u hu] using T (1-u) (by linarith [hu.2]) (by linarith)
    · have hb : ‖expPartialSum (powerSeq 1) M u‖≤4:=(H▸hbd1 u hu M).trans
       ((one_div_le_one_div_of_le (by norm_num)
        (sin_pi_ge_of_sym (by norm_num : (0 : ℝ)<1/8) (by linarith) (by linarith))).trans
        (by norm_num))
      linarith [norm_nonneg (ep1 u)]
 rcases c3_T ep1 ep2 hbd1 hpt2 hbd2 b p d B hp2Max with ⟨hclL,hclR,hnotS⟩
 exact ⟨s,((localL2Symbol_and_density sepSplitSeq).2.2.1 c3_y _ G).2.2.mpr g,
  ((sep_and_oneSided_isClosed_iff sepSplitSeq).2 c3_y e p).1.mpr g,q,
  (operatorGraph_symmetric_and_closable sepSplitSeq).2.2.2.2.2.2.2.2.1 q,
  c3_W ep1 ep2 hpt1 hbd1 hbd2 b p d (A hpt1) hp2Low o,hclL,hclR,hnotS⟩
end
/-- Existence of a real sequence `a` outside `l^2` whose symmetric averaging operator `A_a` is
densely defined in `L^2(R)` while both `operatorKernel a` and `operatorGraph a` fail to be closed,
confirming that the closed-kernel hypothesis in MathOverflow 471145 is genuinely nontrivial. -/
theorem exists_dense_nonL2_nonClosed_kernel :
    ∃ a : ℕ → ℝ,
      ¬ Summable (fun n : ℕ => (a (n + 1)) ^ 2) ∧
        Dense (operatorDomain a) ∧
        ¬ IsClosed (operatorKernel a) ∧
        ¬ IsClosed (operatorGraph a) := by exact c3_m1
/-- The explicit signed sequence `sepSplitSeq` lies outside `l^2`, has dense symmetric and separate
two-series domains `operatorDomain sepSplitSeq` and `sepOperatorDomain sepSplitSeq`, has closed
symmetric graph `operatorGraph sepSplitSeq`, closed kernels `operatorKernel sepSplitSeq` and
`sepOperatorKernel sepSplitSeq`, and closed one-sided graphs `leftOperatorGraph sepSplitSeq` and
`rightOperatorGraph sepSplitSeq`, yet its separate two-series graph `sepOperatorGraph sepSplitSeq`
is not closed in `L^2(R) x L^2(R)`. -/
theorem sepSplitSeq_separates_sym_and_sep :
    ¬ Summable (fun n : ℕ => (sepSplitSeq (n + 1)) ^ 2) ∧
      Dense (operatorDomain sepSplitSeq) ∧
      Dense (sepOperatorDomain sepSplitSeq) ∧
      IsClosed (operatorGraph sepSplitSeq) ∧
      IsClosed (operatorKernel sepSplitSeq) ∧
      IsClosed (sepOperatorKernel sepSplitSeq) ∧
      IsClosed (leftOperatorGraph sepSplitSeq) ∧
      IsClosed (rightOperatorGraph sepSplitSeq) ∧
      ¬ IsClosed (sepOperatorGraph sepSplitSeq) := by exact c3_m2

noncomputable section
open MeasureTheory Filter Finset Real ENNReal
private abbrev c4_f := fejerBoundedClosureSeq
private abbrev c4_cp := cosinePartialSum
private lemma c4_rga {α : Type*} [AddCommMonoid α] (g : ℕ → α) (p m : ℕ) :
  ∑ n ∈ Icc (p + 1) (p + m), g n = ∑ i ∈ range m, g (i + p + 1) :=
 (sum_bij (fun i _ => i + p + 1) (fun _ h => mem_Icc.mpr ⟨by omega,
   by have := mem_range.mp h; omega⟩) (fun _ _ _ _ _ => by omega)
  (fun n h => ⟨n - p - 1, mem_range.mpr (by have := mem_Icc.mp h; omega),
   by have := (mem_Icc.mp h).1; omega⟩) fun _ _ => rfl).symm
private lemma c4_rg {α : Type*} [AddCommMonoid α] (g : ℕ → α) (N : ℕ) :
  ∑ n ∈ Icc 1 N, g n = ∑ n ∈ range N, g (n + 1) := by simpa using c4_rga g 0 N
private lemma c4_dyad (p : ℕ) : (p : ℝ) / 2 ≤ ∑ r ∈ Icc (1 : ℕ) (2 ^ p), (1 : ℝ) / r := by
 induction p with
 | zero => simp
 | succ q ih =>
  set m := 2 ^ q
  have hm : 2 ^ (q + 1) = 2 * m := by change 2 ^ (q + 1) = 2 * 2 ^ q; ring
  have : 1 ≤ m := Nat.one_le_pow q 2 (by omega)
  have hu : Icc 1 m ∪ Icc (m + 1) (2 * m) = Icc 1 (2 * m) := by
   ext; simp only [mem_union, mem_Icc]; omega
  have ht : (1 : ℝ) / 2 ≤ ∑ r ∈ Icc (m + 1) (2 * m), (1 : ℝ) / r := by
   have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
   calc (1 : ℝ) / 2 = (m : ℝ) * (1 / ((2 * m : ℕ) : ℝ)) := by push_cast; field_simp
    _ = ∑ _ ∈ Icc (m + 1) (2 * m), (1 : ℝ) / ((2 * m : ℕ) : ℝ) := by
     rw [sum_const, Nat.card_Icc, show 2 * m + 1 - (m + 1) = m by omega, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun r hr => one_div_le_one_div_of_le
     (Nat.cast_pos.mpr (by have := (mem_Icc.mp hr).1; omega)) (Nat.cast_le.mpr (mem_Icc.mp hr).2)
  rw [hm, ← hu, sum_union (disjoint_left.mpr fun _ a b => by simp only [mem_Icc] at a b; omega)]
  push_cast; linarith
private def c4_ft (k n : ℕ) : ℝ :=
 if 3 * 2 ^ (k ^ 3) ≤ n ∧ n < 4 * 2 ^ (k ^ 3) then
  1 / ((k : ℝ) ^ 2 * ((4 * 2 ^ (k ^ 3) - n : ℕ) : ℝ))
 else if 4 * 2 ^ (k ^ 3) < n ∧ n ≤ 5 * 2 ^ (k ^ 3) then
  -(1 / ((k : ℝ) ^ 2 * ((n - 4 * 2 ^ (k ^ 3) : ℕ) : ℝ)))
 else 0
private lemma c4_sep {a b : ℕ} (h : a < b) : 5 * 2 ^ (a ^ 3) < 3 * 2 ^ (b ^ 3) := by
 rcases eq_or_ne a 0 with rfl | _
 · have : 2 ^ 1 ≤ 2 ^ (b ^ 3) := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow 3 b (by omega))
   omega
 · have hc : a ^ 3 + 3 ≤ b ^ 3 := le_trans (by
    have : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
    have : 1 ≤ a := by omega
    nlinarith) (Nat.pow_le_pow_left h 3)
   have : 1 ≤ 2 ^ (a ^ 3) := Nat.one_le_pow _ 2 (by omega)
   calc 5 * 2 ^ (a ^ 3) < 3 * 8 * 2 ^ (a ^ 3) := by omega
    _ = 3 * 2 ^ (a ^ 3 + 3) := by ring
    _ ≤ 3 * 2 ^ (b ^ 3) := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) hc)
private lemma c4_k2 (k : ℕ) : k ≤ 2 ^ (k ^ 3) :=
 le_trans (Nat.le_self_pow (by omega) k) Nat.lt_two_pow_self.le
private lemma c4_sing {k n : ℕ} (hk : 1 ≤ k) (h1 : 3 * 2 ^ (k ^ 3) ≤ n)
  (h2 : n ≤ 5 * 2 ^ (k ^ 3)) : c4_f n = c4_ft k n := by
 have hkn : k ≤ n := by have := c4_k2 k; omega
 unfold c4_f fejerBoundedClosureSeq
 refine sum_eq_single k (fun j _ hj => ?_) fun h => (h (mem_Icc.mpr ⟨hk, hkn⟩)).elim
 have : 5 * 2 ^ (j ^ 3) < n ∨ n < 3 * 2 ^ (j ^ 3) :=
  (lt_or_gt_of_ne hj).imp (fun l => by have := c4_sep l; omega)
   fun g => by have := c4_sep g; omega
 rw [if_neg (by omega), if_neg (by omega)]
private lemma c4_flo {k r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2 ^ (k ^ 3)) :
  c4_ft k (4 * 2 ^ (k ^ 3) - r) = 1 / ((k : ℝ) ^ 2 * r) := by
 rw [c4_ft, if_pos (by omega), show 4 * 2 ^ (k ^ 3) - (4 * 2 ^ (k ^ 3) - r) = r by omega]
private lemma c4_fhi {k r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2 ^ (k ^ 3)) :
  c4_ft k (4 * 2 ^ (k ^ 3) + r) = -(1 / ((k : ℝ) ^ 2 * r)) := by
 rw [c4_ft, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
private lemma c4_slo {m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℝ) :
  ∑ n ∈ Icc (3 * m) (4 * m - 1), g n = ∑ r ∈ Icc 1 m, g (4 * m - r) :=
 (sum_bij (fun r _ => 4 * m - r) (fun _ h => by simp only [mem_Icc] at h ⊢; omega)
  (fun _ a _ b _ => by simp only [mem_Icc] at a b; omega)
  (fun n h => ⟨4 * m - n, by simp only [mem_Icc] at h ⊢; omega,
   by simp only [mem_Icc] at h; omega⟩) fun _ _ => rfl).symm
private lemma c4_bsp (k : ℕ) (g : ℕ → ℝ) (h0 : g (4 * 2 ^ (k ^ 3)) = 0) :
  ∑ n ∈ Icc (3 * 2 ^ (k ^ 3)) (5 * 2 ^ (k ^ 3)), g n =
   (∑ r ∈ Icc 1 (2 ^ (k ^ 3)), g (4 * 2 ^ (k ^ 3) - r)) +
    ∑ r ∈ Icc 1 (2 ^ (k ^ 3)), g (4 * 2 ^ (k ^ 3) + r) := by
 set m := 2 ^ (k ^ 3); have hm : 1 ≤ m := Nat.one_le_pow _ 2 (by omega)
 have hu : Icc (3 * m) (5 * m) = insert (4 * m) (Icc (3 * m) (4 * m - 1) ∪ Icc (4 * m + 1) (5 * m))
  := by ext; simp only [mem_Icc, mem_insert, mem_union]; omega
 have hhi : ∑ n ∈ Icc (4 * m + 1) (5 * m), g n = ∑ r ∈ Icc 1 m, g (4 * m + r) :=
  (sum_bij (fun r _ => 4 * m + r) (fun _ h => by simp only [mem_Icc] at h ⊢; omega)
   (fun _ _ _ _ _ => by omega) (fun n h => ⟨n - 4 * m, by simp only [mem_Icc] at h ⊢; omega,
    by simp only [mem_Icc] at h; omega⟩) fun _ _ => rfl).symm
 rw [hu, sum_insert (by simp only [mem_union, mem_Icc]; omega), h0, zero_add,
  sum_union (disjoint_left.mpr fun _ a b => by simp only [mem_Icc] at a b; omega), c4_slo hm, hhi]
private lemma c4_gap (j N : ℕ) (hN : 3 * 2 ^ ((j + 1) ^ 3) ≤ N) (θ : ℝ) :
  c4_cp c4_f N θ = c4_cp c4_f (5 * 2 ^ (j ^ 3)) θ +
   2 * ∑ n ∈ Icc (3 * 2 ^ ((j + 1) ^ 3)) N, c4_f n * cos (2 * Real.pi * n * θ) := by
 set A := 5 * 2 ^ (j ^ 3); set B := 3 * 2 ^ ((j + 1) ^ 3)
 have : A < B := c4_sep (Nat.lt_succ_self j)
 have hu : Icc 1 N = (Icc 1 A ∪ Icc (A + 1) (B - 1)) ∪ Icc B N := by
  ext; simp only [mem_union, mem_Icc]; omega
 have hz : ∑ n ∈ Icc (A + 1) (B - 1), c4_f n * cos (2 * Real.pi * n * θ) = 0 :=
  sum_eq_zero fun n hn => by
   rcases mem_Icc.mp hn with ⟨_, _⟩
   suffices c4_f n = 0 by rw [this, zero_mul]
   exact sum_eq_zero fun k _ => by
    by_cases h : k ≤ j
    · have : 5 * 2 ^ (k ^ 3) ≤ A :=
       Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left h 3))
      rw [if_neg (by omega), if_neg (by omega)]
    · have : B ≤ 3 * 2 ^ (k ^ 3) := Nat.mul_le_mul_left 3
       (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by omega : j + 1 ≤ k) 3))
      rw [if_neg (by omega), if_neg (by omega)]
 unfold c4_cp cosinePartialSum
 rw [hu, sum_union (disjoint_left.mpr fun _ a b => by simp only [mem_union, mem_Icc] at a b; omega),
  sum_union (disjoint_left.mpr fun _ a b => by simp only [mem_Icc] at a b; omega), hz, add_zero,
  mul_add]
private lemma c4_bcos (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) :
  2 * ∑ n ∈ Icc (3 * 2 ^ (k ^ 3)) (5 * 2 ^ (k ^ 3)), c4_f n * cos (2 * Real.pi * n * θ) =
   4 / (k : ℝ) ^ 2 * sin (8 * Real.pi * ((2 ^ (k ^ 3) : ℕ) : ℝ) * θ) *
    ∑ r ∈ Icc (1 : ℕ) (2 ^ (k ^ 3)), sin (2 * Real.pi * r * θ) / r := by
 rw [sum_congr rfl fun n hn => by
   rw [c4_sing hk (mem_Icc.mp hn).1 (mem_Icc.mp hn).2],
  c4_bsp k (fun n => c4_ft k n * cos (2 * Real.pi * n * θ)) (by simp [c4_ft]),
  ← sum_add_distrib, mul_sum, mul_sum]
 refine sum_congr rfl fun r hr => ?_
 rcases mem_Icc.mp hr with ⟨h1, h2⟩
 set m := 2 ^ (k ^ 3)
 rw [c4_flo h1 h2, c4_fhi h1 h2]
 have ht : cos (2 * Real.pi * ((4 * m - r : ℕ) : ℝ) * θ) -
   cos (2 * Real.pi * ((4 * m + r : ℕ) : ℝ) * θ) =
   2 * sin (8 * Real.pi * (m : ℝ) * θ) * sin (2 * Real.pi * r * θ) := by
  rw [Nat.cast_sub (by omega : r ≤ 4 * m),
   show 2 * Real.pi * (((4 * m : ℕ) : ℝ) - r) * θ =
    8 * Real.pi * m * θ - 2 * Real.pi * r * θ by push_cast; ring,
   show 2 * Real.pi * ((4 * m + r : ℕ) : ℝ) * θ =
    8 * Real.pi * m * θ + 2 * Real.pi * r * θ by push_cast; ring, cos_sub, cos_add]; ring
 calc 2 * (1 / ((k : ℝ) ^ 2 * r) * cos (2 * Real.pi * ((4 * m - r : ℕ) : ℝ) * θ) +
    -(1 / ((k : ℝ) ^ 2 * r)) * cos (2 * Real.pi * ((4 * m + r : ℕ) : ℝ) * θ))
  = 2 / ((k : ℝ) ^ 2 * r) * (cos (2 * Real.pi * ((4 * m - r : ℕ) : ℝ) * θ) -
    cos (2 * Real.pi * ((4 * m + r : ℕ) : ℝ) * θ)) := by ring
  _ = _ := by rw [ht]; ring
private lemma c4_pfull (K : ℕ) (θ : ℝ) :
  c4_cp c4_f (5 * 2 ^ (K ^ 3)) θ = ∑ k ∈ Icc 1 K,
   4 / (k : ℝ) ^ 2 * sin (8 * Real.pi * ((2 ^ (k ^ 3) : ℕ) : ℝ) * θ) *
    ∑ r ∈ Icc (1 : ℕ) (2 ^ (k ^ 3)), sin (2 * Real.pi * r * θ) / r := by
 induction K with
 | zero =>
  simp only [zero_pow (by omega : 3 ≠ 0), pow_zero, mul_one, show Icc 1 0 = ∅ by simp, sum_empty,
   c4_cp, cosinePartialSum]
  convert mul_zero (2 : ℝ); refine sum_eq_zero fun n hn => ?_
  have : n ≤ 5 := (mem_Icc.mp hn).2
  suffices c4_f n = 0 by rw [this, zero_mul]
  refine sum_eq_zero fun k hk => ?_
  have : 2 ^ 1 ≤ 2 ^ (k ^ 3) := Nat.pow_le_pow_right (by omega)
   (Nat.one_le_pow 3 k (mem_Icc.mp hk).1)
  rw [if_neg (by omega), if_neg (by omega)]
 | succ j ih =>
  have hs : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
   ext; simp only [mem_Icc, mem_insert]; omega
  rw [c4_gap j _ (by omega), ih, c4_bcos (j + 1) (by omega), hs, sum_insert (by simp), add_comm]
private lemma c4_t1a {S : ℝ} (hS0 : 0 ≤ S)
 (hleS : ∀ M : ℕ, ∑ r ∈ Icc 1 M, (1 : ℝ) / (r : ℝ) ^ 2 ≤ S) :
 Summable (fun n : ℕ => c4_f (n + 1) ^ 2) ∧ ¬ Summable (fun n : ℕ => |c4_f (n + 1)|) := by
 have hl2 : Summable (fun n : ℕ => c4_f (n + 1) ^ 2) := by
  refine summable_of_sum_range_le (c := 2 * S ^ 2) (fun _ => sq_nonneg _) fun N => ?_
  have hpw : Set.PairwiseDisjoint (↑(Icc 1 N) : Set ℕ)
    (fun k => Icc (3 * 2 ^ (k ^ 3)) (5 * 2 ^ (k ^ 3))) := fun _ _ _ _ h =>
   disjoint_left.mpr fun _ a b => by
    simp only [mem_Icc] at a b
    rcases lt_or_gt_of_ne h with l | l <;> (have := c4_sep l; omega)
  have hsub : ∑ n ∈ range N, c4_f (n + 1) ^ 2 ≤
    ∑ k ∈ Icc 1 N, ∑ n ∈ Icc (3 * 2 ^ (k ^ 3)) (5 * 2 ^ (k ^ 3)), c4_ft k n ^ 2 := by
   rw [← c4_rg (fun m => c4_f m ^ 2), ← sum_filter_ne_zero (s := Icc 1 N)]
   refine le_trans (sum_le_sum_of_subset_of_nonneg
    (t := (Icc 1 N).biUnion fun k => Icc (3 * 2 ^ (k ^ 3)) (5 * 2 ^ (k ^ 3)))
    (fun m hm => ?_) fun _ _ _ => sq_nonneg _) ?_
   · rcases mem_filter.mp hm with ⟨hm, hne⟩
     have h0 : c4_f m ≠ 0 := fun z => hne (by simp [z])
     unfold c4_f fejerBoundedClosureSeq at h0
     rcases exists_ne_zero_of_sum_ne_zero h0 with ⟨k, hk, hkn⟩
     rcases mem_Icc.mp hk with ⟨hk1, hkm⟩
     refine mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk1, le_trans hkm (mem_Icc.mp hm).2⟩,
      mem_Icc.mpr ⟨?_, ?_⟩⟩ <;>
      (by_contra; exact hkn (by rw [if_neg (by omega), if_neg (by omega)]))
   · rw [sum_biUnion hpw]; exact le_of_eq (sum_congr rfl fun k hk => sum_congr rfl fun n hn => by
      rw [c4_sing (mem_Icc.mp hk).1 (mem_Icc.mp hn).1 (mem_Icc.mp hn).2])
  have hbk : ∀ k, 1 ≤ k → ∑ n ∈ Icc (3 * 2 ^ (k ^ 3)) (5 * 2 ^ (k ^ 3)), c4_ft k n ^ 2 ≤
    2 * S * (1 / (k : ℝ) ^ 2) := fun k hk => by
   rw [c4_bsp k (fun n => c4_ft k n ^ 2) (by simp [c4_ft])]
   have he1 : ∑ r ∈ Icc 1 (2 ^ (k ^ 3)), c4_ft k (4 * 2 ^ (k ^ 3) - r) ^ 2 =
     1 / (k : ℝ) ^ 4 * ∑ r ∈ Icc (1 : ℕ) (2 ^ (k ^ 3)), (1 : ℝ) / r ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun r hr => by
     rw [c4_flo (mem_Icc.mp hr).1 (mem_Icc.mp hr).2]; ring
   have he2 : ∑ r ∈ Icc 1 (2 ^ (k ^ 3)), c4_ft k (4 * 2 ^ (k ^ 3) + r) ^ 2 =
     1 / (k : ℝ) ^ 4 * ∑ r ∈ Icc (1 : ℕ) (2 ^ (k ^ 3)), (1 : ℝ) / r ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun r hr => by
     rw [c4_fhi (mem_Icc.mp hr).1 (mem_Icc.mp hr).2]; ring
   have hk4 : 1 / (k : ℝ) ^ 4 ≤ 1 / (k : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hk) (by omega))
   rw [he1, he2, show ∀ x : ℝ, 1 / (k : ℝ) ^ 4 * x + 1 / (k : ℝ) ^ 4 * x =
    2 * x * (1 / (k : ℝ) ^ 4) from fun _ => by ring]
   exact mul_le_mul (mul_le_mul_of_nonneg_left (hleS _) zero_le_two) hk4
    (by positivity) (by positivity)
  calc
   ∑ n ∈ range N, c4_f (n + 1) ^ 2 ≤ ∑ k ∈ Icc 1 N, 2 * S * (1 / (k : ℝ) ^ 2) :=
    le_trans hsub (sum_le_sum fun k hk => hbk k (mem_Icc.mp hk).1)
   _ = 2 * S * ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← mul_sum]
   _ ≤ 2 * S * S := mul_le_mul_of_nonneg_left (hleS N) (by positivity)
   _ = 2 * S ^ 2 := by ring
 have hnl1 : ¬ Summable (fun n : ℕ => |c4_f (n + 1)|) := fun hs => by
  set T := ∑' n : ℕ, |c4_f (n + 1)|
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 (2 * T + 1))
  have hk1 : 1 ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hk
  have hkT : 2 * T + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk1
  set m := 2 ^ (k ^ 3)
  have h1 : ∑ r ∈ Icc 1 m, 1 / ((k : ℝ) ^ 2 * r) ≤ T := by
   have hi : ∑ r ∈ Icc 1 m, 1 / ((k : ℝ) ^ 2 * r) =
     ∑ n ∈ (Icc 1 m).image (fun r => 4 * m - r - 1), |c4_f (n + 1)| := by
    rw [sum_image fun _ a _ b _ => by have := mem_Icc.mp a; have := mem_Icc.mp b; omega]
    refine sum_congr rfl fun r hr => ?_
    rcases mem_Icc.mp hr with ⟨r1, rm⟩
    have : (0 : ℝ) < r := by exact_mod_cast r1
    rw [show 4 * m - r - 1 + 1 = 4 * m - r by omega,
     c4_sing hk1 (by change 3 * m ≤ _; omega) (by change _ ≤ 5 * m; omega),
     c4_flo r1 rm, abs_of_pos (by positivity)]
   rw [hi]; exact hs.sum_le_tsum _ fun _ _ => abs_nonneg _
  have h2 : (k : ℝ) / 2 ≤ ∑ r ∈ Icc 1 m, 1 / ((k : ℝ) ^ 2 * r) := by
   rw [show (∑ r ∈ Icc 1 m, 1 / ((k : ℝ) ^ 2 * r)) =
    1 / (k : ℝ) ^ 2 * ∑ r ∈ Icc 1 m, (1 : ℝ) / (r : ℝ)
    by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
   calc (k : ℝ) / 2 = 1 / (k : ℝ) ^ 2 * (((k ^ 3 : ℕ) : ℝ) / 2) := by push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (c4_dyad (k ^ 3)) (by positivity)
  linarith
 exact ⟨hl2, hnl1⟩
private lemma c4_t1 :
  Summable (fun n : ℕ => c4_f (n + 1) ^ 2) ∧ ¬ Summable (fun n : ℕ => |c4_f (n + 1)|) ∧
   Dense (operatorDomain c4_f) ∧ IsBoundedEverywhereGraph (closure (operatorGraph c4_f)) ∧
   ¬ IsClosed (operatorGraph c4_f) ∧ ¬ IsBoundedEverywhereGraph (operatorGraph c4_f) := by
 have hp2 : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
  ((summable_nat_pow_inv.mpr one_lt_two).comp_injective fun _ _ => Nat.succ.inj).congr
   fun _ => by simp
 set S : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
 have hS0 : 0 ≤ S := tsum_nonneg fun _ => by positivity
 have hleS : ∀ M : ℕ, ∑ r ∈ Icc 1 M, (1 : ℝ) / (r : ℝ) ^ 2 ≤ S := fun M => by
  rw [c4_rg (fun r : ℕ => (1 : ℝ) / r ^ 2)]; exact hp2.sum_le_tsum _ fun _ _ => by positivity
 rcases c4_t1a hS0 hleS with ⟨hl2, hnl1⟩
 set M₀ := 4 * (1 + Real.pi) * S
 have hM0 : 0 ≤ M₀ := by positivity
 have hfb : ∀ K θ, |c4_cp c4_f (5 * 2 ^ (K ^ 3)) θ| ≤ M₀ := fun K θ => by
  rw [c4_pfull]
  refine le_trans (le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum
    (g := fun k : ℕ => 4 * (1 + Real.pi) * (1 / (k : ℝ) ^ 2)) fun k _ => ?_)) ?_
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (k : ℝ) ^ 2)]
    have hs : |∑ r ∈ Icc (1 : ℕ) (2 ^ (k ^ 3)), sin (2 * Real.pi * r * θ) / r| ≤ 1 + Real.pi :=
     by
     simpa only [show ∀ r : ℕ, 2 * Real.pi * r * θ = r * (2 * Real.pi * θ) from fun _ => by ring]
      using abs_sum_sin_div_le (2 ^ (k ^ 3)) (2 * Real.pi * θ)
    calc
     4 / (k : ℝ) ^ 2 * |sin _| * |∑ r ∈ _, _| ≤ 4 / (k : ℝ) ^ 2 * 1 * (1 + Real.pi) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)) hs
       (abs_nonneg _) (by positivity)
     _ = 4 * (1 + Real.pi) * (1 / (k : ℝ) ^ 2) := by ring
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hleS K) (by positivity)
 have hl := localL2Symbol_and_density c4_f
 rcases hl.1 with ⟨Ω, s, hΩ⟩
 have hf : volume (Set.Ico (0 : ℝ) 1 \ Ω) = 0 := (hl.2.2.1 Ω s hΩ).2.1 hl2
 have hsb : ∀ᵐ θ ∂volume.restrict Ω, |s θ| ≤ M₀ := by
  rcases hΩ.2.2.2.1 with ⟨E, hE, hΩe⟩
  rw [hΩe, ae_iff, Measure.restrict_apply' (.iUnion fun k => (hE k).1), Set.inter_iUnion]
  refine measure_iUnion_null fun k => ?_
  by_contra hne
  have hex : ∃ j : ℕ, 0 < volume {θ ∈ E k | M₀ + 1 / ((j + 1 : ℕ) : ℝ) ≤ |s θ|} := by
   by_contra ha; refine hne (measure_mono_null (fun θ ⟨h1, h2⟩ => Set.mem_iUnion.mpr ?_)
    (measure_iUnion_null fun j => nonpos_iff_eq_zero.mp (le_of_not_gt fun p => ha ⟨j, p⟩)))
   obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge h1))
   exact ⟨j, h2, by push_cast at hj ⊢; linarith⟩
  rcases hex with ⟨j, hjp⟩
  set δ : ℝ := 1 / ((j + 1 : ℕ) : ℝ)
  set B := {θ ∈ E k | M₀ + δ ≤ |s θ|}
  have hsub := (hE k).2.2.comp
   (tendsto_atTop_mono (fun K => show K ≤ 5 * 2 ^ (K ^ 3) by have := c4_k2 K; omega) tendsto_id)
  refine not_lt_of_ge (ge_of_tendsto hsub (.of_forall fun K => ?_))
   (ENNReal.mul_pos (ofReal_pos.mpr (by positivity : 0 < δ ^ 2)).ne' hjp.ne')
  calc
   ENNReal.ofReal (δ ^ 2) * volume B = ∫⁻ _t in B, ENNReal.ofReal (δ ^ 2) := by
    rw [setLIntegral_const, mul_comm]
   _ ≤ ∫⁻ θ in B, ENNReal.ofReal ((c4_cp c4_f (5 * 2 ^ (K ^ 3)) θ - s θ) ^ 2) :=
    setLIntegral_mono' ((hE k).1.inter (measurableSet_le measurable_const
     (continuous_abs.measurable.comp hΩ.2.2.1))) fun θ hθ => ofReal_le_ofReal (by
      have h1 := abs_le.mp (hfb K θ); have h2 : M₀ + δ ≤ |s θ| := hθ.2
      have h3 : δ ≤ |c4_cp c4_f (5 * 2 ^ (K ^ 3)) θ - s θ| := by
       rcases le_or_gt 0 (s θ) with h | h
       · rw [abs_of_nonneg h] at h2; exact le_trans (by linarith) (neg_le_abs _)
       · rw [abs_of_neg h] at h2; exact le_trans (by linarith) (le_abs_self _)
      rw [← sq_abs (_ - _)]; exact pow_le_pow_left₀ (by positivity) h3 2)
   _ ≤ _ := lintegral_mono_set fun _ h => h.1
 have hcb : IsBoundedEverywhereGraph (closure (operatorGraph c4_f)) := by
  rw [(bounded_everywhere_and_closure_iff c4_f).2.2.1]; intro Ω₁ s₁ hΩ₁
  rcases hl.2.1 Ω s Ω₁ s₁ hΩ hΩ₁ with ⟨d1, _, hss⟩
  refine ⟨measure_mono_null (t := Set.Ico 0 1 \ Ω ∪ Ω \ Ω₁)
   (fun θ h => by by_cases m : θ ∈ Ω <;> [exact .inr ⟨m, h.2⟩; exact .inl ⟨h.1, m⟩])
   (measure_union_null hf d1), M₀, hM0, ?_⟩
  rw [restrict_eq_of_sub_null hΩ.2.1 hf]
  filter_upwards [hsb, hss] with _ a b; rwa [← b]
 have hnc : ¬ IsClosed (operatorGraph c4_f) := by
  rw [operatorGraph_isClosed_iff c4_f Ω s hΩ]; rintro ⟨C, hC0, hCa⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max 2 (2 * (C * (1 + M₀) + M₀ + 1)))
  have hk2 : 2 ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hk
  have hkB : 2 * (C * (1 + M₀) + M₀ + 1) ≤ k := le_trans (le_max_right _ _) hk
  set m := 2 ^ (k ^ 3)
  have hm1 : 1 ≤ m := Nat.one_le_pow _ 2 (by omega)
  have hmp : (0 : ℝ) < m := by positivity
  set J := Set.Ioo (1 / (64 * (m : ℝ))) (1 / (32 * (m : ℝ)))
  have hJs : J ⊆ Set.Ico 0 1 := fun θ h => ⟨le_trans (by positivity) h.1.le, lt_trans h.2 (by
   have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
   rw [div_lt_one (by positivity)]; linarith)⟩
  have hJp : 0 < volume (J ∩ Ω) := by
   have h1 : 0 < volume J := by
    rw [volume_Ioo, show 1 / (32 * (m : ℝ)) - 1 / (64 * (m : ℝ)) = 1 / (64 * m) by field_simp; ring]
    exact ofReal_pos.mpr (by positivity)
   have h3 := le_trans (measure_mono (μ := volume) (t := J ∩ Ω ∪ J \ Ω) fun θ h => by
    by_cases p : θ ∈ Ω <;> [exact .inl ⟨h, p⟩; exact .inr ⟨h, p⟩]) (measure_union_le _ _)
   rw [measure_mono_null (Set.sdiff_subset_sdiff_left hJs) hf, add_zero] at h3
   exact lt_of_lt_of_le h1 h3
  have : NeBot (ae (volume.restrict (J ∩ Ω))) := ae_neBot.mpr fun z => hJp.ne' (by
   simpa using congrArg (· Set.univ) z)
  have hae : ∀ᵐ θ ∂volume.restrict (J ∩ Ω),
    θ ∈ J ∧ |s θ| ≤ M₀ ∧ cosineMaximal c4_f θ ≤ ENNReal.ofReal (C * (1 + |s θ|)) := by
   filter_upwards [(ae_restrict_mem (measurableSet_Ioo.inter hΩ.1)).mono fun _ h => h.1,
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hsb,
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hCa] with _ a b c using ⟨a, b, c⟩
  rcases hae.exists with ⟨θ, hJ, hsθ, hmx⟩
  set N := 4 * m - 1
  have hup : |c4_cp c4_f N θ| ≤ C * (1 + M₀) := le_trans
   ((ofReal_le_ofReal_iff (mul_nonneg hC0 (by positivity))).mp
    (le_trans (le_iSup (fun M => ENNReal.ofReal |c4_cp c4_f M θ|) N) hmx))
   (mul_le_mul_of_nonneg_left (by linarith) hC0)
  have hsp : c4_cp c4_f N θ = c4_cp c4_f (5 * 2 ^ ((k - 1) ^ 3)) θ +
    2 * ∑ r ∈ Icc 1 m, 1 / ((k : ℝ) ^ 2 * r) * cos (2 * Real.pi * ((4 * m - r : ℕ) : ℝ) * θ) := by
   have hk' : k - 1 + 1 = k := by omega
   have hg := c4_gap (k - 1) N (by rw [hk']; change 3 * m ≤ _; omega) θ
   rw [hk'] at hg; rw [hg]; congr 2
   rw [show 3 * 2 ^ (k ^ 3) = 3 * m from rfl, c4_slo hm1]; refine sum_congr rfl fun r hr => ?_
   rcases mem_Icc.mp hr with ⟨r1, rm⟩
   rw [c4_sing (k := k) (by omega) (by change 3 * m ≤ _; omega) (by change _ ≤ 5 * m; omega),
    c4_flo r1 rm]
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hJ.1.le
  have hco : ∀ r ∈ Icc 1 m, (1 : ℝ) / 2 ≤ cos (2 * Real.pi * ((4 * m - r : ℕ) : ℝ) * θ) :=
   fun r _ => by
    rw [← cos_pi_div_three]
    refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) ?_
    have : ((4 * m - r : ℕ) : ℝ) ≤ 4 * m := by exact_mod_cast Nat.sub_le (4 * m) r
    calc
     2 * Real.pi * ((4 * m - r : ℕ) : ℝ) * θ ≤ 2 * Real.pi * (4 * m) * (1 / (32 * m)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left this (by positivity)) hJ.2.le hθ0 (by positivity)
     _ = Real.pi / 4 := by field_simp; ring
     _ ≤ Real.pi / 3 := by linarith [pi_pos]
  have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hhf : (k : ℝ) / 2 ≤
    2 * ∑ r ∈ Icc 1 m, 1 / ((k : ℝ) ^ 2 * r) * cos (2 * Real.pi * ((4 * m - r : ℕ) : ℝ) * θ) :=
   calc (k : ℝ) / 2 = 1 / (k : ℝ) ^ 2 * (((k ^ 3 : ℕ) : ℝ) / 2) := by push_cast; field_simp
    _ ≤ 1 / (k : ℝ) ^ 2 * ∑ r ∈ Icc 1 m, (1 : ℝ) / (r : ℝ) :=
     mul_le_mul_of_nonneg_left (c4_dyad (k ^ 3)) (by positivity)
    _ = 2 * ∑ r ∈ Icc 1 m, 1 / ((k : ℝ) ^ 2 * r) * (1 / 2) := by
     rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
     (sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hco r hr) (by positivity)) zero_le_two
  rw [hsp] at hup; linarith [(abs_le.mp hup).2, (abs_le.mp (hfb (k - 1) θ)).1]
 exact ⟨hl2, hnl1, (hl.2.2.1 Ω s hΩ).2.2.mpr hf, hcb, hnc, fun hb => by
  rcases (bounded_everywhere_and_closure_iff c4_f).2.1.mp hb with ⟨C, c0, hC⟩
  exact hnc (cosinePartialSum_unif_bdd_imp ⟨C, c0, hC⟩).2.2⟩
private lemma c4_sh {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, P x) (y : ℝ) : ∀ᵐ u ∂unitMeas, P (u + y) :=
 ae_restrict_of_ae ((measurePreserving_add_right volume y).quasiMeasurePreserving.ae h)
private lemma c4_gl {P : ℝ → Prop} (h : ∀ k : ℤ, ∀ᵐ u ∂unitMeas, P (u + k)) :
  ∀ᵐ x ∂volume, P x := by
 filter_upwards [eventually_countable_forall.mpr fun k : ℤ =>
  (measurePreserving_add_right volume (-(k : ℝ))).quasiMeasurePreserving.ae
   ((ae_restrict_iff' measurableSet_unitIco).mp (h k))] with x hx
 simpa [sub_eq_add_neg, add_assoc] using
  hx ⌊x⌋ ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
private lemma c4_stp {w : ℤ → ℝ} (hw : Summable (fun k => w k ^ 2)) :
  MemLp (fun x : ℝ => w ⌊x⌋) 2 volume := by
 have hm : Measurable (fun x : ℝ => w ⌊x⌋) := (measurable_of_countable w).comp
  (measurable_to_countable' fun k => by
   rw [show (fun x : ℝ => ⌊x⌋) ⁻¹' {k} = Set.Ico (k : ℝ) (k + 1) by ext; simp]
   exact measurableSet_Ico)
 refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
 rw [hasFiniteIntegral_def]
 conv_lhs => rw [← Measure.restrict_univ (μ := volume), ← iUnion_int_Ico]
 rw [lintegral_iUnion (fun _ => measurableSet_Ico) pairwise_disjoint_int_Ico,
  tsum_congr fun k => setLIntegral_congr_fun measurableSet_Ico fun _ hx => by
   rw [Int.floor_eq_iff.mpr hx, enorm_eq_ofReal (sq_nonneg _)]]
 simp_rw [setLIntegral_const, volume_Ico, add_sub_cancel_left, ofReal_one, mul_one]
 rw [← ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hw]; exact ofReal_lt_top
private lemma c4_snm {w : ℤ → ℝ} (hw : Summable (fun k => w k ^ 2)) :
  ‖(c4_stp hw).toLp (fun x : ℝ => w ⌊x⌋)‖ ^ 2 = ∑' k, w k ^ 2 := by
 set f : RealL2 := (c4_stp hw).toLp fun x => w ⌊x⌋
 have hc : ∀ k : ℤ, ∫ u, f (u + k) ^ 2 ∂unitMeas = w k ^ 2 := fun k => by
  rw [integral_congr_ae (g := fun _ => w k ^ 2), integral_const, smul_eq_mul, measureReal_def,
   unitMeas_univ, toReal_one, one_mul]
  filter_upwards [c4_sh (c4_stp hw).coeFn_toLp k, ae_restrict_mem measurableSet_unitIco] with u e m
  rw [e, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr m, zero_add]
 simpa only [hc] using (hasSum_slice_sq f).tsum_eq.symm
private lemma c4_yng {b : ℕ → ℝ} (hb0 : ∀ m, 0 ≤ b m) (hbs : Summable b) {w : ℤ → ℝ}
  (hw : Summable (fun k => w k ^ 2)) (σ δ : ℤ) :
  (∀ k, Summable (fun m : ℕ => b m * w (k + σ * m + δ))) ∧
   Summable (fun k => (∑' m : ℕ, b m * w (k + σ * m + δ)) ^ 2) ∧
   ∑' k, (∑' m : ℕ, b m * w (k + σ * m + δ)) ^ 2 ≤ (∑' m, b m) ^ 2 * ∑' k, w k ^ 2 := by
 set B := ∑' m, b m; set W := ∑' k, w k ^ 2
 have hB0 : 0 ≤ B := tsum_nonneg hb0
 have hsm : ∀ k, Summable (fun m : ℕ => b m * w (k + σ * m + δ)) := fun k =>
  (Summable.of_nonneg_of_le (g := fun m : ℕ => b m * |w (k + σ * m + δ)|)
   (fun m => mul_nonneg (hb0 m) (abs_nonneg _))
   (fun m => mul_le_mul_of_nonneg_left (by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (hw.le_tsum _ fun _ _ => sq_nonneg _)) (hb0 m))
   (hbs.mul_right (sqrt W))).of_norm_bounded fun m => by
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (hb0 m)]
 have hq : ∀ k, Summable (fun m : ℕ => b m * w (k + σ * m + δ) ^ 2) := fun k =>
  .of_nonneg_of_le (fun m => mul_nonneg (hb0 m) (sq_nonneg _))
   (fun m => mul_le_mul_of_nonneg_left (hw.le_tsum _ fun _ _ => sq_nonneg _) (hb0 m))
   (hbs.mul_right W)
 have hcs : ∀ k, (∑' m : ℕ, b m * w (k + σ * m + δ)) ^ 2 ≤
   B * ∑' m : ℕ, b m * w (k + σ * m + δ) ^ 2 := fun k =>
  le_of_tendsto ((hsm k).hasSum.tendsto_sum_nat.pow 2) (.of_forall fun N => by
   have h1 := sum_mul_sq_le_sq_mul_sq (range N) (fun m => sqrt (b m))
    fun m => sqrt (b m) * w (k + σ * m + δ)
   simp_rw [← mul_assoc, mul_pow] at h1
   rw [sum_congr rfl (g := fun m : ℕ => b m * w (k + σ * m + δ))
     fun m _ => by rw [mul_self_sqrt (hb0 m)],
    sum_congr rfl (g := b) fun m _ => sq_sqrt (hb0 m),
    sum_congr rfl (f := fun m : ℕ => sqrt (b m) ^ 2 * w (k + σ * m + δ) ^ 2)
     (g := fun m : ℕ => b m * w (k + σ * m + δ) ^ 2)
     fun m _ => by rw [sq_sqrt (hb0 m)]] at h1
   exact le_trans h1 (mul_le_mul (hbs.sum_le_tsum _ fun m _ => hb0 m)
    ((hq k).sum_le_tsum _ fun m _ => mul_nonneg (hb0 m) (sq_nonneg _))
    (sum_nonneg fun m _ => mul_nonneg (hb0 m) (sq_nonneg _)) hB0))
 have hF : ∀ F : Finset ℤ, ∑ k ∈ F, (∑' m : ℕ, b m * w (k + σ * m + δ)) ^ 2 ≤ B ^ 2 * W :=
  fun F => by
   have hFW : ∀ m : ℕ, ∑ k ∈ F, w (k + σ * m + δ) ^ 2 ≤ W := fun m => by
    rw [show W = ∑' k, w (k + σ * m + δ) ^ 2 by
     dsimp only [W]; rw [← (Equiv.addRight (σ * (m : ℤ) + δ)).tsum_eq fun j => w j ^ 2]
     exact tsum_congr fun _ => by dsimp only [Equiv.coe_addRight]; rw [← add_assoc]]
    exact ((hw.comp_injective (Equiv.addRight (σ * (m : ℤ) + δ)).injective).congr
     fun _ => by dsimp only [Function.comp_def, Equiv.coe_addRight]; rw [← add_assoc]).sum_le_tsum F
     fun _ _ => sq_nonneg _
   calc
    ∑ k ∈ F, (∑' m : ℕ, b m * w (k + σ * m + δ)) ^ 2
     ≤ B * ∑ k ∈ F, ∑' m : ℕ, b m * w (k + σ * m + δ) ^ 2 := by
      rw [mul_sum]; exact sum_le_sum fun k _ => hcs k
    _ = B * ∑' m : ℕ, b m * ∑ k ∈ F, w (k + σ * m + δ) ^ 2 := by
     rw [← Summable.tsum_finsetSum fun k _ => hq k]
     exact congrArg (B * ·) (tsum_congr fun m => (mul_sum F _ (b m)).symm)
    _ ≤ B * ∑' m, b m * W := mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
     (fun m => mul_le_mul_of_nonneg_left (hFW m) (hb0 m))
     (.of_nonneg_of_le (fun m => mul_nonneg (hb0 m) (sum_nonneg fun _ _ => sq_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left (hFW m) (hb0 m)) (hbs.mul_right W))
     (hbs.mul_right W)) hB0
    _ = B ^ 2 * W := by rw [tsum_mul_right]; ring
 have hK := summable_of_sum_le (fun _ => sq_nonneg _) hF
 exact ⟨hsm, hK, hK.tsum_le_of_sum_le hF⟩
private lemma c4_fI {w : ℝ → ℂ} (hw : Integrable w unitMeas)
 (hct : ∀ q : C(AddCircle (1 : ℝ), ℂ), ∫ θ : ℝ, w θ * q θ ∂unitMeas = 0)
 (a b : ℝ) : ∫ θ in Set.Ico a b, w θ ∂unitMeas = 0 := by
 have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
 set a' := max a 0; set b' := min b 1
 rw [Measure.restrict_restrict measurableSet_Ico, show Set.Ico a b ∩ unitIco = Set.Ico a' b' by
  ext; simp only [Set.mem_inter_iff, Set.mem_Ico, unitIco, a', b', max_le_iff, lt_min_iff]
  exact ⟨fun ⟨⟨p, q⟩, r, s⟩ => ⟨⟨p, r⟩, q, s⟩, fun ⟨⟨p, r⟩, q, s⟩ => ⟨⟨p, q⟩, r, s⟩⟩,
  Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
 by_cases h : a' < b'
 · let r : ℕ → ℝ := fun m => ((m + 3 : ℕ) : ℝ)
   let g : ℕ → ℝ → ℝ := fun m t =>
    max 0 (min 1 (min ((t - (a' + 1 / r m)) * r m) ((b' - 1 / r m - t) * r m)))
   have hgc : ∀ m, Continuous (g m) := fun _ => by fun_prop
   have hgb : ∀ m t, 0 ≤ g m t ∧ g m t ≤ 1 := fun _ _ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
   have hg0 : ∀ m t, t ≤ a' + 1 / r m ∨ b' - 1 / r m ≤ t → g m t = 0 := fun m _ ht =>
    le_antisymm (max_le le_rfl (le_trans (min_le_right _ _) (by
     have : 0 < r m := by positivity
     rcases ht with l | l
     · exact le_trans (min_le_left _ _) (mul_nonpos_of_nonpos_of_nonneg (by linarith) this.le)
     · exact le_trans (min_le_right _ _) (mul_nonpos_of_nonpos_of_nonneg (by linarith) this.le))))
     (le_max_left _ _)
   have hm0 : ∀ m, ∫ θ, w θ * (g m θ : ℂ) ∂unitMeas = 0 := fun m => by
    have : 0 < 1 / r m := by positivity
    let q : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIco 1 0 fun t => (g m t : ℂ),
     AddCircle.liftIco_zero_continuous (by
      rw [hg0 m 0 (.inl (by linarith [le_max_right a 0])),
       hg0 m 1 (.inr (by linarith [min_le_right b 1]))])
      (Complex.continuous_ofReal.comp (hgc m)).continuousOn⟩
    rw [← hct q]; exact integral_congr_ae ((ae_restrict_mem measurableSet_unitIco).mono fun θ m1 =>
     by simp [q, AddCircle.liftIco_coe_apply (show θ ∈ Set.Ico 0 (0 + 1) by simpa using m1)])
   have hlm : Tendsto (fun m => ∫ θ, w θ * (g m θ : ℂ) ∂unitMeas) atTop
     (nhds (∫ θ, (Set.Ioo a' b').indicator w θ ∂unitMeas)) := by
    refine tendsto_integral_of_dominated_convergence (‖w ·‖)
     (fun m => hw.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (hgc m)).aestronglyMeasurable) hw.norm
     (fun m => .of_forall fun θ => by
      rw [norm_mul, Complex.norm_real, norm_of_nonneg (hgb m θ).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hgb m θ).2) (.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ Set.Ioo a' b'
    · rw [Set.indicator_of_mem hθ]
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos (lt_min (sub_pos.mpr hθ.1)
       (sub_pos.mpr hθ.2)))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm => ?_⟩)
      have hr : 0 < r m := by positivity
      have hδ : 1 / r m < min (θ - a') (b' - θ) / 2 := lt_of_le_of_lt
       (one_div_le_one_div_of_le (by positivity)
        (by dsimp only [r]; exact_mod_cast (by omega : M + 1 ≤ m + 3))) hM
      have he : 1 / r m * r m = 1 := one_div_mul_cancel hr.ne'
      have hg1 : g m θ = 1 := le_antisymm (hgb m θ).2 (le_trans (le_min le_rfl (le_min
       (by nlinarith only [hr,hδ,he,min_le_left (θ - a') (b' - θ)])
       (by nlinarith only [hr,hδ,he,min_le_right (θ - a') (b' - θ)]))) (le_max_right _ _))
      dsimp only; rw [hg1, Complex.ofReal_one, mul_one]
    · rw [Set.indicator_of_notMem hθ]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hθ
      refine tendsto_const_nhds.congr fun m => ?_
      have : 0 < 1 / r m := by positivity
      rw [hg0 m θ (hθ.imp (fun l => by linarith) fun l => by linarith),
       Complex.ofReal_zero, mul_zero]
   have hz := tendsto_nhds_unique hlm (tendsto_const_nhds.congr fun m => (hm0 m).symm)
   rwa [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left (show Set.Ioo a' b' ⊆ unitIco from fun _ ht =>
     ⟨le_trans (le_max_right _ _) ht.1.le, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)] at hz
 · rw [Set.Ioo_eq_empty h, setIntegral_empty]
private lemma c4_fz {w : ℝ → ℂ} (hw : Integrable w unitMeas)
  (h0 : ∀ k, ∫ θ, w θ * eChar k θ ∂unitMeas = 0) : w =ᵐ[unitMeas] 0 := by
 have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
 have hi : ∀ q : C(AddCircle (1 : ℝ), ℂ), Integrable (fun θ : ℝ => w θ * q θ) unitMeas := fun q =>
  (hw.norm.mul_const ‖q‖).mono' (hw.aestronglyMeasurable.mul
   (q.continuous.comp (AddCircle.continuous_mk' 1)).aestronglyMeasurable)
   (.of_forall fun _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (q.norm_coe_le_norm _) (norm_nonneg _))
 have htr : ∀ p : C(AddCircle (1 : ℝ), ℂ), p ∈ fourierSubalgebra (T := (1 : ℝ)) →
   ∫ θ : ℝ, w θ * p θ ∂unitMeas = 0 := fun p hp => by
  have hp' : p ∈ Submodule.span ℂ (Set.range (@fourier 1)) := by
   rwa [← SetLike.mem_coe, ← fourierSubalgebra_coe]
  refine Submodule.span_induction ?_ (by simp)
   (fun a b _ _ ia ib => by
    simp only [ContinuousMap.add_apply, mul_add]; rw [integral_add (hi a) (hi b), ia, ib, add_zero])
   (fun c q _ iq => by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [show (fun θ : ℝ => w θ * (c * q θ)) = fun θ => c * (w θ * q θ) by ext; ring,
     integral_const_mul, iq, mul_zero]) hp'
  rintro _ ⟨k, rfl⟩; rw [← h0 k]; refine integral_congr_ae (.of_forall fun θ => ?_)
  dsimp only; simp only [fourier_coe_apply, eChar, Complex.ofReal_one, div_one]
  congr 2; push_cast; ring
 have hct : ∀ q : C(AddCircle (1 : ℝ), ℂ), ∫ θ : ℝ, w θ * q θ ∂unitMeas = 0 := fun q => by
  by_contra hne
  set ε := ‖∫ θ : ℝ, w θ * q θ ∂unitMeas‖
  have hε : 0 < ε := norm_pos_iff.mpr hne
  set I := ∫ θ, ‖w θ‖ ∂unitMeas
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  rcases Metric.mem_closure_iff.mp (show q ∈ (fourierSubalgebra (T := (1 : ℝ))).topologicalClosure
   by rw [fourierSubalgebra_closure_eq_top]; trivial) (ε / (2 * (I + 1))) (by positivity)
   with ⟨p, hp, hd⟩
  rw [dist_eq_norm] at hd
  have he : ∫ θ : ℝ, w θ * q θ ∂unitMeas = ∫ θ : ℝ, w θ * (q - p) θ ∂unitMeas := by
   rw [← sub_zero (∫ θ : ℝ, w θ * q θ ∂unitMeas), ← htr p hp, ← integral_sub (hi q) (hi p)]
   exact integral_congr_ae (.of_forall fun _ => by simp [mul_sub])
  have h1 : ε ≤ I * ‖q - p‖ :=
   calc ε = ‖∫ θ : ℝ, w θ * (q - p) θ ∂unitMeas‖ := congrArg norm he
    _ ≤ ∫ θ : ℝ, ‖w θ * (q - p) θ‖ ∂unitMeas := norm_integral_le_integral_norm _
    _ ≤ ∫ θ, ‖w θ‖ * ‖q - p‖ ∂unitMeas := integral_mono_ae (hi (q - p)).norm (hw.norm.mul_const _)
     (.of_forall fun _ => by
      dsimp only; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((q - p).norm_coe_le_norm _) (norm_nonneg _))
    _ = _ := integral_mul_const _ _
  have h2 : I * ‖q - p‖ < ε / 2 :=
   calc I * ‖q - p‖ ≤ I * (ε / (2 * (I + 1))) := mul_le_mul_of_nonneg_left hd.le hI
    _ < (I + 1) * (ε / (2 * (I + 1))) := mul_lt_mul_of_pos_right (lt_add_one I) (by positivity)
    _ = ε / 2 := by field_simp
  linarith
 have hI : ∀ a b, a < b → ∫ θ in Set.Ico a b, w θ ∂unitMeas = 0 :=
  fun a b _ => c4_fI hw hct a b
 have hnp : ∀ {u : ℝ → ℝ} (hu : Integrable u unitMeas) (um : ℝ → ℝ), Measurable um →
   u =ᵐ[unitMeas] um → unitMeas.withDensity (fun θ => ENNReal.ofReal (max (u θ) 0)) =
    unitMeas.withDensity (fun θ => ENNReal.ofReal (max (-u θ) 0)) →
   ∀ᵐ θ ∂unitMeas, 0 < um θ → max (u θ) 0 = 0 := fun hu um hm ha hp => by
  have hs : MeasurableSet {t | 0 < um t} := measurableSet_lt measurable_const hm
  have he := congrArg (· {t | 0 < um t}) hp
  conv_rhs at he =>
   rw [withDensity_apply _ hs, lintegral_congr_ae ((ae_restrict_iff' hs).mpr
    (ha.mono fun θ e (p : 0 < um θ) => by rw [e, max_eq_right (by linarith), ofReal_zero])),
    lintegral_zero]
  rw [withDensity_apply _ hs] at he
  exact (ae_restrict_iff' hs).mp (((lintegral_eq_zero_iff' (measurable_ofReal.comp_aemeasurable
   hu.pos_part.restrict.aestronglyMeasurable.aemeasurable)).mp he).mono fun _ h =>
   le_antisymm (ofReal_eq_zero.mp h) (le_max_right _ _))
 have hrl : ∀ u : ℝ → ℝ, Integrable u unitMeas →
   (∀ a b, a < b → ∫ θ in Set.Ico a b, u θ ∂unitMeas = 0) → u =ᵐ[unitMeas] 0 := fun u hu hiu => by
  have hup : Integrable (fun θ => max (u θ) 0) unitMeas := hu.pos_part
  have hun : Integrable (fun θ => max (-u θ) 0) unitMeas := hu.neg.pos_part
  have : IsFiniteMeasure (unitMeas.withDensity fun θ => ENNReal.ofReal (max (u θ) 0)) :=
   ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ]
       exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => le_max_right _ _)).mp hup.2⟩
  have hp : unitMeas.withDensity (fun θ => ENNReal.ofReal (max (u θ) 0)) =
    unitMeas.withDensity (fun θ => ENNReal.ofReal (max (-u θ) 0)) :=
   Measure.ext_of_Ico _ _ fun a b ab => by
    rw [withDensity_apply _ measurableSet_Ico, withDensity_apply _ measurableSet_Ico,
     ← ofReal_integral_eq_lintegral_ofReal hup.restrict (.of_forall fun _ => le_max_right _ _),
     ← ofReal_integral_eq_lintegral_ofReal hun.restrict (.of_forall fun _ => le_max_right _ _)]
    refine congrArg ENNReal.ofReal (sub_eq_zero.mp ?_)
    rw [← integral_sub hup.restrict hun.restrict]
    refine (integral_congr_ae (.of_forall fun θ => ?_)).trans (hiu a b ab)
    rcases le_or_gt 0 (u θ) with l | l
    · rw [max_eq_left l, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right l.le, max_eq_left (by linarith), sub_neg_eq_add, zero_add]
  have hm := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have ha := hu.aestronglyMeasurable.ae_eq_mk
  filter_upwards [ha, hnp hu _ hm ha hp,
   hnp hu.neg _ hm.neg ha.neg (by simpa only [Pi.neg_apply, neg_neg] using hp.symm)] with θ e1 e2 e3
  change u θ = 0
  rcases lt_trichotomy (hu.aestronglyMeasurable.mk u θ) 0 with l | l | l
  · have := e3 (show 0 < -_ by linarith); rw [Pi.neg_apply, e1, max_eq_left (by linarith)] at this
    linarith
  · rw [e1, l]
  · have := e2 l; rwa [max_eq_left (by linarith)] at this
 filter_upwards [hrl _ hw.re fun a b ab => by
   have e := congrArg Complex.re (hI a b ab); change Complex.reCLM _ = 0 at e
   rwa [← Complex.reCLM.integral_comp_comm hw.restrict] at e,
  hrl _ hw.im fun a b ab => by
   have e := congrArg Complex.im (hI a b ab); change Complex.imCLM _ = 0 at e
   rwa [← Complex.imCLM.integral_comp_comm hw.restrict] at e] with _ a b using Complex.ext a b
private lemma c4_ei {g : ℝ → ℂ} (hg : Integrable g unitMeas) (k : ℤ) :
  Integrable (fun θ => g θ * eChar k θ) unitMeas :=
 hg.norm.mono' (hg.aestronglyMeasurable.mul (eChar_continuous k).aestronglyMeasurable)
  (.of_forall fun _ => by rw [norm_mul, eChar_norm, mul_one])
private lemma c4_cm (a : ℕ → ℝ) (N : ℕ) : MemLp (c4_cp a N) 2 unitMeas :=
 (memLp_top_of_bound (continuous_cosinePartialSum a N).aestronglyMeasurable
  (2 * ∑ n ∈ Icc 1 N, |a n|) (.of_forall fun _ => by
   rw [norm_eq_abs, cosinePartialSum, abs_mul, abs_of_pos zero_lt_two]
   exact mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun _ _ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
    zero_le_two)).mono_exponent le_top
private lemma c4_zf (H : BoxL2) :
  ∀ᵐ u ∂unitMeas, MemLp (fun θ => (H : ℝ × ℝ → ℂ) (u, θ)) 2 unitMeas := by
 have hi : Integrable (fun p : ℝ × ℝ => ‖(H : ℝ × ℝ → ℂ) p‖ ^ 2) (unitMeas.prod unitMeas) := by
  rw [← boxMeas_eq_prod]; exact (Lp.memLp H).norm.integrable_sq
 have hm := Lp.aestronglyMeasurable H
 have hp : ∀ᵐ p ∂unitMeas.prod unitMeas, (H : ℝ × ℝ → ℂ) p = hm.mk _ p := by
  rw [← boxMeas_eq_prod]; exact hm.ae_eq_mk
 filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hp] with u h1 h2
 exact (memLp_two_iff_integrable_sq_norm ((hm.stronglyMeasurable_mk.measurable.comp
  measurable_prodMk_left).aestronglyMeasurable.congr (h2.mono fun _ e => e.symm))).mpr h1
private lemma c4_sz (k : ℤ) (h : RealL2) :
  fourierSliceC k (zak h) =ᵐ[unitMeas] fun u => ((h (u + k) : ℝ) : ℂ) := by
 have hK : ∀ K : ℕ, k.natAbs ≤ K →
   fourierSliceC k (zakTrunc K h) =ᵐ[unitMeas] fun u => ((h (u + k) : ℝ) : ℂ) := fun K hK => by
  have hkI : k ∈ Icc (-(K : ℤ)) K := mem_Icc.mpr
   (abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast hK))
  have hae : ∀ᵐ p ∂unitMeas.prod unitMeas, (zakFin (Icc (-(K : ℤ)) K) h : ℝ × ℝ → ℂ) p =
    ∑ j ∈ Icc (-(K : ℤ)) K, ((h (p.1 + j) : ℝ) : ℂ) * eChar (-j) p.2 := by
   rw [← boxMeas_eq_prod]; exact zakFin_ae _ h
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with u hu
  unfold fourierSliceC zakTrunc
  rw [integral_congr_ae (g := fun θ => ∑ j ∈ Icc (-(K : ℤ)) K,
    ((h (u + j) : ℝ) : ℂ) * eChar (k - j) θ) (hu.mono fun _ e => by
    rw [e, sum_mul]; exact sum_congr rfl fun j _ => by
     rw [mul_assoc, ← eChar_add, show -j + k = k - j by ring]),
   integral_finsetSum _ fun j _ => (((eChar_continuous (k - j)).const_mul _
    ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self]
  simp_rw [integral_const_mul, eChar_integral]
  rw [sum_eq_single k (fun j _ hj => by simp [sub_eq_zero, hj.symm]) fun n => (n hkI).elim]; simp
 have hpI : ∀ H : BoxL2, Integrable (fun p : ℝ × ℝ => (H : ℝ × ℝ → ℂ) p * eChar k p.2)
   (unitMeas.prod unitMeas) := fun H => by
  rw [← boxMeas_eq_prod]
  have : IsFiniteMeasure boxMeas := ⟨by
   rw [boxMeas_eq_prod]
   exact (inferInstance : IsFiniteMeasure (unitMeas.prod unitMeas)).measure_univ_lt_top⟩
  have hi := (Lp.memLp H).integrable one_le_two
  exact hi.norm.mono' (hi.aestronglyMeasurable.mul
   ((eChar_continuous k).comp continuous_snd).aestronglyMeasurable)
   (.of_forall fun _ => by rw [norm_mul, eChar_norm, mul_one])
 have ht : Tendsto (fun K : ℕ =>
   ∫ u, ‖fourierSliceC k (zak h) u - ((h (u + k) : ℝ) : ℂ)‖ ^ 2 ∂unitMeas) atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun K => ‖zak h - zakTrunc K h‖ ^ 2)
   ((eventually_ge_atTop k.natAbs).mono fun K hKk => ?_) (by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (exists_tendsto_zakTrunc h).choose_spec).pow 2
    rw [zero_pow two_ne_zero] at h1
    exact h1.congr fun _ => by change ‖zakTrunc _ h - zak h‖ ^ 2 = _; rw [norm_sub_rev])
  rw [norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  set D := zak h - zakTrunc K h
  have hae : ∀ᵐ p ∂unitMeas.prod unitMeas,
    (D : ℝ × ℝ → ℂ) p = (zak h : ℝ × ℝ → ℂ) p - (zakTrunc K h : ℝ × ℝ → ℂ) p := by
   rw [← boxMeas_eq_prod]; exact Lp.coeFn_sub _ _
  have hi2 : Integrable (fun p : ℝ × ℝ => ‖(D : ℝ × ℝ → ℂ) p‖ ^ 2) (unitMeas.prod unitMeas) := by
   rw [← boxMeas_eq_prod]; exact (Lp.memLp D).norm.integrable_sq
  rw [integral_congr_ae (g := fun u => ‖fourierSliceC k D u‖ ^ 2) (by
    filter_upwards [Measure.ae_ae_of_ae_prod hae, hK K hKk, (hpI (zak h)).prod_right_ae,
     (hpI (zakTrunc K h)).prod_right_ae] with u hu hkU i1 i2
    dsimp only [fourierSliceC] at hkU ⊢
    exact congrArg (‖·‖ ^ 2) ((integral_congr_ae (hu.mono fun _ e => by rw [e, sub_mul])).trans
     ((integral_sub i1 i2).trans (by rw [hkU]))).symm)]
  refine le_trans (integral_mono_ae ((memLp_two_iff_integrable_sq_norm
   (memLp_fourierSliceC k D).aestronglyMeasurable).mp (memLp_fourierSliceC k D))
   hi2.integral_prod_left (fourierSliceC_norm_sq_le k D)) ?_
  rw [← integral_prod _ hi2, ← boxMeas_eq_prod, ← boxL2_norm_sq]
 have hmi := ((memLp_fourierSliceC k (zak h)).sub (Complex.ofRealCLM.comp_memLp'
  (((Lp.memLp h).comp_measurePreserving (measurePreserving_add_right volume (k : ℝ))).restrict _))
  ).norm.integrable_sq
 filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hmi).mp
  (tendsto_nhds_unique tendsto_const_nhds ht)] with _ hu
 exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu))
private lemma c4_pA (a : ℕ → ℝ) (ha : Summable (fun n => a (n + 1) ^ 2)) :
  absOperatorGraph a = closure (operatorGraph a) ∧
   IsClosed (absOperatorGraph a) ∧ Dense (absOperatorDomain a) := by
 have has : ∀ f : RealL2, ∀ᵐ x ∂volume, Summable (fun n : ℕ =>
   |a (n + 1)| * (|f (x + ((n + 1 : ℕ) : ℝ))| + |f (x - ((n + 1 : ℕ) : ℝ))|)) := fun f => by
  have hml : ∀ j : ℤ, MemLp (fun u => f (u + j)) 2 unitMeas := fun j =>
   ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume (j : ℝ))).restrict _
  have hm : ∀ j : ℤ, AEMeasurable (fun u => ENNReal.ofReal (f (u + j) ^ 2)) unitMeas := fun j =>
   continuous_ofReal.measurable.comp_aemeasurable
    ((hml j).aestronglyMeasurable.aemeasurable.pow_const 2)
  have hlt : ∫⁻ u, ∑' j : ℤ, ENNReal.ofReal (f (u + j) ^ 2) ∂unitMeas < ⊤ := by
   have h1 := hasSum_slice_sq f
   rw [lintegral_tsum hm, tsum_congr fun j => (ofReal_integral_eq_lintegral_ofReal
    (hml j).integrable_sq (.of_forall fun _ => sq_nonneg _)).symm, ← ofReal_tsum_of_nonneg
    (fun _ => integral_nonneg fun _ => sq_nonneg _) h1.summable, h1.tsum_eq]
   exact ofReal_lt_top
  refine c4_gl fun k => (ae_lt_top' (.tsum hm) hlt.ne).mono fun u hu => ?_
  have hs : Summable (fun j : ℤ => f (u + j) ^ 2) :=
   (summable_toReal hu.ne).congr fun _ => toReal_ofReal (sq_nonneg _)
  refine .of_nonneg_of_le (fun _ => by positivity) (fun n =>
   show _ ≤ a (n + 1) ^ 2 + 1 / 2 * f (u + ((k + (n + 1 : ℕ) : ℤ) : ℝ)) ^ 2 +
    1 / 2 * f (u + ((k - (n + 1 : ℕ) : ℤ) : ℝ)) ^ 2 by
   rw [show u + k + ((n + 1 : ℕ) : ℝ) = u + ((k + (n + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring,
    show u + k - ((n + 1 : ℕ) : ℝ) = u + ((k - (n + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring]
   linarith only [sq_nonneg (|a (n + 1)| - |f (u + ((k + (n + 1 : ℕ) : ℤ) : ℝ))|),
    sq_nonneg (|a (n + 1)| - |f (u + ((k - (n + 1 : ℕ) : ℤ) : ℝ))|), sq_abs (a (n + 1)),
    sq_abs (f (u + ((k + (n + 1 : ℕ) : ℤ) : ℝ))), sq_abs (f (u + ((k - (n + 1 : ℕ) : ℤ) : ℝ)))])
   ((ha.add ((hs.comp_injective fun _ _ _ => by omega).mul_left _)).add
    ((hs.comp_injective fun _ _ _ => by omega).mul_left _))
 rcases l2_summable_localL2Set ha with ⟨_, _, s, hsm, hst⟩
 have hΩ : HasLocalL2Symbol a unitIco s := ⟨measurableSet_unitIco, subset_rfl, hsm,
  ⟨fun _ => unitIco, fun _ => ⟨measurableSet_unitIco, subset_rfl, hst⟩, (Set.iUnion_const _).symm⟩,
  fun _ hF => measure_mono_null (fun _ ⟨p, q⟩ => (q (hF.2.1 p)).elim) measure_empty⟩
 rcases (((tendsto_order.mp hst).2 1 zero_lt_one).mono fun _ h => lt_trans h one_lt_top).exists
  with ⟨N₀, hN₀⟩
 have hdm := (continuous_cosinePartialSum a N₀).measurable.sub hsm
 have hsM : MemLp s 2 unitMeas := ((c4_cm a N₀).sub
  ((memLp_two_iff_integrable_sq hdm.aestronglyMeasurable).mpr
   ⟨(hdm.pow_const 2).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt (lintegral_mono fun _ => by
     dsimp only [Pi.sub_apply]; rw [norm_of_nonneg (sq_nonneg _)]) hN₀⟩)).ae_eq
  (.of_forall fun _ => by simp)
 have hstI : Tendsto (fun N => ∫ θ, (c4_cp a N θ - s θ) ^ 2 ∂unitMeas) atTop (nhds 0) := by
  have h1 := (tendsto_toReal zero_ne_top).comp hst; rw [toReal_zero] at h1
  exact h1.congr fun N => by
   dsimp only [Function.comp_def]
   have hi : Integrable (fun θ => (c4_cp a N θ - s θ) ^ 2) unitMeas :=
    ((c4_cm a N).sub hsM).integrable_sq
   rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),
    toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
 have hmi : ∀ {r : ℝ → ℝ} {z : ℝ → ℂ}, MemLp r 2 unitMeas → MemLp z 2 unitMeas →
   Integrable (fun θ => (r θ : ℂ) * z θ) unitMeas :=
  fun hr hz => (Complex.ofRealCLM.comp_memLp' hr).integrable_mul hz
 have hps : ∀ (N : ℕ) (f : RealL2), (partialSum a N f : ℝ → ℝ) =ᵐ[volume]
   fun x => ∑ n ∈ Icc 1 N, a n * (f (x + n) + f (x - n)) := fun N f => by
  induction N with
  | zero =>
   rw [show partialSum a 0 f = 0 by simp [partialSum]]
   exact (Lp.coeFn_zero ℝ 2 volume).mono fun _ h => by rw [h]; simp
  | succ m ih =>
   have hs : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
    ext; simp only [mem_Icc, mem_insert]; omega
   set v := shiftL2 ((m + 1 : ℕ) : ℤ) f + shiftL2 (-((m + 1 : ℕ) : ℤ)) f
   rw [show partialSum a (m + 1) f = a (m + 1) • v + partialSum a m f by
    unfold partialSum; rw [hs, sum_insert (by simp)]]
   filter_upwards [Lp.coeFn_add (a (m + 1) • v) (partialSum a m f), Lp.coeFn_smul (a (m + 1)) v,
    Lp.coeFn_add (shiftL2 ((m + 1 : ℕ) : ℤ) f) (shiftL2 (-((m + 1 : ℕ) : ℤ)) f),
    shiftL2_ae ((m + 1 : ℕ) : ℤ) f, shiftL2_ae (-((m + 1 : ℕ) : ℤ)) f, ih] with _ p q r t w y
   rw [hs, sum_insert (by simp), p, Pi.add_apply, q, Pi.smul_apply, smul_eq_mul, r, Pi.add_apply,
    t, w, y]; simp only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
 have hbr : ∀ (f : RealL2) (k : ℤ), ∀ᵐ u ∂unitMeas,
   ((((∑' n : ℕ, a (n + 1) * f (u + k + ((n + 1 : ℕ) : ℝ))) +
    ∑' n : ℕ, a (n + 1) * f (u + k - ((n + 1 : ℕ) : ℝ)) : ℝ)) : ℂ) =
   ∫ θ, (s θ : ℂ) * (zak f : ℝ × ℝ → ℂ) (u, θ) * eChar k θ ∂unitMeas := fun f k => by
  have hN : ∀ N : ℕ, ∀ᵐ u ∂unitMeas,
    ((∑ n ∈ Icc 1 N, a n * (f (u + k + n) + f (u + k - n)) : ℝ) : ℂ) =
    ∫ θ, (c4_cp a N θ : ℂ) * (zak f : ℝ × ℝ → ℂ) (u, θ) * eChar k θ ∂unitMeas := fun N => by
   have hz : ∀ᵐ p ∂unitMeas.prod unitMeas, (zak (partialSum a N f) : ℝ × ℝ → ℂ) p =
     (c4_cp a N p.2 : ℂ) * (zak f : ℝ × ℝ → ℂ) p := by
    rw [← boxMeas_eq_prod]; exact zak_partialSum a N f
   filter_upwards [c4_sz k (partialSum a N f), c4_sh (hps N f) k, Measure.ae_ae_of_ae_prod hz]
    with u e1 e2 e3
   rw [← e2, ← e1]; exact integral_congr_ae (e3.mono fun _ e => by dsimp only; rw [e])
  filter_upwards [eventually_countable_forall.mpr hN, c4_sh (has f) k, c4_zf (zak f)]
   with u hNu hsu huM
  have hs1 : Summable (fun n : ℕ => a (n + 1) * f (u + k + ((n + 1 : ℕ) : ℝ))) :=
   hsu.of_norm_bounded fun n => by
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
  have hs2 : Summable (fun n : ℕ => a (n + 1) * f (u + k - ((n + 1 : ℕ) : ℝ))) :=
   hsu.of_norm_bounded fun n => by
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
  have htL := Complex.continuous_ofReal.continuousAt.tendsto.comp
   ((hs1.hasSum.tendsto_sum_nat.add hs2.hasSum.tendsto_sum_nat).congr fun N =>
    show _ = ∑ n ∈ Icc 1 N, a n * (f (u + k + n) + f (u + k - n)) by
     rw [← sum_add_distrib, c4_rg (fun n : ℕ => a n * (f (u + k + n) + f (u + k - n)))]
     exact sum_congr rfl fun _ _ => (mul_add _ _ _).symm)
  set F := ∫ θ, ‖(zak f : ℝ × ℝ → ℂ) (u, θ)‖ ^ 2 ∂unitMeas
  have htR : Tendsto (fun N => ∫ θ, (c4_cp a N θ : ℂ) * (zak f : ℝ × ℝ → ℂ) (u, θ) *
    eChar k θ ∂unitMeas) atTop
    (nhds (∫ θ, (s θ : ℂ) * (zak f : ℝ × ℝ → ℂ) (u, θ) * eChar k θ ∂unitMeas)) := by
   rw [tendsto_iff_norm_sub_tendsto_zero]
   refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun N => sqrt ((∫ θ, (c4_cp a N θ - s θ) ^ 2 ∂unitMeas) * F)) (fun N => ?_)
    (by
     have h1 := (continuous_sqrt.tendsto (0 * F)).comp (hstI.mul_const F)
     rwa [zero_mul, sqrt_zero] at h1)
   rw [← integral_sub (c4_ei (hmi (c4_cm a N) huM) k) (c4_ei (hmi hsM huM) k)]
   refine le_trans (le_trans (norm_integral_le_integral_norm _)
    (le_of_eq (integral_congr_ae (g := fun θ => |c4_cp a N θ - s θ| *
     ‖(zak f : ℝ × ℝ → ℂ) (u, θ)‖) (.of_forall fun θ => ?_)))) (le_sqrt_of_sq_le ?_)
   · dsimp only
     rw [show (c4_cp a N θ : ℂ) * (zak f : ℝ × ℝ → ℂ) (u, θ) * eChar k θ -
      (s θ : ℂ) * (zak f : ℝ × ℝ → ℂ) (u, θ) * eChar k θ =
      ((c4_cp a N θ - s θ : ℝ) : ℂ) * (zak f : ℝ × ℝ → ℂ) (u, θ) * eChar k θ by push_cast; ring,
      norm_mul, eChar_norm, mul_one, norm_mul, Complex.norm_real, norm_eq_abs]
   · simpa [norm_eq_abs, sq_abs, F] using unit_cauchy_schwarz_sq
      ((c4_cm a N).sub hsM).norm.integrable_sq huM.norm.integrable_sq
      (((c4_cm a N).sub hsM).norm.integrable_mul huM.norm)
  exact tendsto_nhds_unique htL (htR.congr fun N => (hNu N).symm)
 have hgc := fun f g => genL2_closure_iff
  (fun N => Complex.continuous_ofReal.comp (continuous_cosinePartialSum a N))
  (fun _ _ => by simp [cosinePartialSum_one_sub]) ((hasLocalL2Symbol_iff_gen a unitIco s).mp hΩ)
  (zak_partialSum a) f g
 have heq : absOperatorGraph a = closure (operatorGraph a) := by
  ext ⟨f, g⟩; constructor
  · rintro ⟨_, hfg⟩
    refine (hgc f g).mpr
     ⟨(ae_restrict_mem measurableSet_unitBox).mono fun _ h n => (n h.2).elim, ?_⟩
    have hmF := Lp.aestronglyMeasurable (zak f); have hmG := Lp.aestronglyMeasurable (zak g)
    have hpF : ∀ᵐ p ∂unitMeas.prod unitMeas, (zak f : ℝ × ℝ → ℂ) p = hmF.mk _ p := by
     rw [← boxMeas_eq_prod]; exact hmF.ae_eq_mk
    have hpG : ∀ᵐ p ∂unitMeas.prod unitMeas, (zak g : ℝ × ℝ → ℂ) p = hmG.mk _ p := by
     rw [← boxMeas_eq_prod]; exact hmG.ae_eq_mk
    have haM : ∀ᵐ u ∂unitMeas, ∀ᵐ θ ∂unitMeas,
      hmG.mk (zak g : ℝ × ℝ → ℂ) (u, θ) = (s θ : ℂ) * hmF.mk (zak f : ℝ × ℝ → ℂ) (u, θ) := by
     filter_upwards [eventually_countable_forall.mpr fun k => c4_sz k g,
      eventually_countable_forall.mpr (hbr f),
      eventually_countable_forall.mpr fun k : ℤ => c4_sh hfg k,
      c4_zf (zak f), c4_zf (zak g), Measure.ae_ae_of_ae_prod hpF, Measure.ae_ae_of_ae_prod hpG]
      with u zg br gk uF uG pF pG
     have iG := uG.integrable one_le_two; have iS := hmi hsM uF
     filter_upwards [c4_fz (iG.sub iS) fun k => by
      dsimp only [Pi.sub_apply]
      rw [integral_congr_ae (.of_forall fun _ => sub_mul _ _ _),
       integral_sub (c4_ei iG k) (c4_ei iS k)]
      change fourierSliceC k (zak g) u - _ = 0
      rw [zg k, ← br k, gk k, sub_self], pF, pG] with _ e1 e2 e3
     dsimp only [Pi.sub_apply] at e1; rw [← e3, ← e2, sub_eq_zero.mp e1]
    set B : Set (ℝ × ℝ) :=
     {p | hmG.mk (zak g : ℝ × ℝ → ℂ) p ≠ (s p.2 : ℂ) * hmF.mk (zak f : ℝ × ℝ → ℂ) p}
    have hBm : MeasurableSet B := (measurableSet_eq_fun hmG.stronglyMeasurable_mk.measurable
     (((Complex.continuous_ofReal.measurable.comp hsm).comp measurable_snd).mul
      hmF.stronglyMeasurable_mk.measurable)).compl
    have hpr : ∀ᵐ p ∂unitMeas.prod unitMeas,
      hmG.mk (zak g : ℝ × ℝ → ℂ) p = (s p.2 : ℂ) * hmF.mk (zak f : ℝ × ℝ → ℂ) p := by
     rw [ae_iff]; change (unitMeas.prod unitMeas) B = 0
     rw [← lintegral_indicator_one hBm,
      lintegral_prod _ (measurable_one.indicator hBm).aemeasurable]
     exact (lintegral_eq_zero_iff (measurable_one.indicator hBm).lintegral_prod_right').mpr
      (haM.mono fun u hu => (lintegral_eq_zero_iff ((measurable_one.indicator hBm).comp
       measurable_prodMk_left)).mpr (hu.mono fun θ h =>
        Set.indicator_of_notMem (show (u, θ) ∉ B from fun n => n h) 1))
    have ha : ∀ᵐ p ∂unitMeas.prod unitMeas,
      (zak g : ℝ × ℝ → ℂ) p = (s p.2 : ℂ) * (zak f : ℝ × ℝ → ℂ) p := by
     filter_upwards [hpr, hpF, hpG] with _ a b c; rw [c, b, a]
    rwa [← boxMeas_eq_prod] at ha
  · intro hcl
    have hm : ∀ᵐ p ∂unitMeas.prod unitMeas,
      (zak g : ℝ × ℝ → ℂ) p = (s p.2 : ℂ) * (zak f : ℝ × ℝ → ℂ) p := by
     rw [← boxMeas_eq_prod]; exact ((hgc f g).mp hcl).2
    refine ⟨has f, c4_gl fun k => ?_⟩
    filter_upwards [c4_sz k g, hbr f k, Measure.ae_ae_of_ae_prod hm] with u e1 e2 e3
    exact Complex.ofReal_injective (by
     rw [← e1, show fourierSliceC k (zak g) u =
      ∫ θ, (s θ : ℂ) * (zak f : ℝ × ℝ → ℂ) (u, θ) * eChar k θ ∂unitMeas from
       integral_congr_ae (e3.mono fun _ e => by dsimp only; rw [e]), ← e2])
 exact ⟨heq, heq.symm ▸ isClosed_closure,
  (((localL2Symbol_and_density a).2.2.1 unitIco s hΩ).2.2.mpr (by simp [unitIco])).mono
   fun _ hf => by rcases hf with ⟨g, hg⟩; exact ⟨g, heq ▸ subset_closure hg⟩⟩
private lemma c4_tv {a : ℕ → ℝ} (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
 (hns : ¬ Summable (fun n => a (n + 1) ^ 2)) :
 ∃ v : ℕ → ℝ, v 0 = 0 ∧ (∀ n, 0 ≤ v n) ∧ Summable (fun n => v n ^ 2) ∧
  ¬ Summable (fun n => a (n + 1) * v (n + 1)) := by
 have hex : ∀ p (R : ℝ), ∃ q, p < q ∧ R ≤ ∑ n ∈ Icc (p + 1) q, a n ^ 2 := fun p R => by
  by_contra ha; refine hns ((summable_nat_add_iff p).mp
   (summable_of_sum_range_le (c := max R 0) (fun _ => sq_nonneg _) fun m => ?_))
  rcases eq_or_ne m 0 with rfl | _
  · simp
  · rw [← c4_rga (fun n => a n ^ 2)]
    exact le_trans (le_of_not_ge fun g => ha ⟨p + m, by omega, g⟩) (le_max_left _ _)
 let ns : ℕ → ℕ := fun j => Nat.rec 0 (fun r q => (hex q (2 ^ r)).choose) j
 have hnl : ∀ j, ns j < ns (j + 1) := fun j => (hex (ns j) (2 ^ j)).choose_spec.1
 have hnm : StrictMono ns := strictMono_nat_of_lt_succ hnl
 let sb : ℕ → ℝ := fun j => ∑ n ∈ Icc (ns j + 1) (ns (j + 1)), a n ^ 2
 have hsg : ∀ j, (2 : ℝ) ^ j ≤ sb j := fun j => (hex (ns j) (2 ^ j)).choose_spec.2
 have hsp : ∀ j, 0 < sb j := fun j => lt_of_lt_of_le (by positivity) (hsg j)
 let v : ℕ → ℝ := fun n => ∑ j ∈ range n, @ite ℝ (ns j < n) (Nat.decLt _ _)
  (@ite ℝ (n ≤ ns (j + 1)) (Nat.decLe _ _) (a n / sb j) 0) 0
 have hv0 : v 0 = 0 := by simp [v]
 have hve : ∀ j n, ns j < n → n ≤ ns (j + 1) → v n = a n / sb j := fun j n h1 h2 => by
  dsimp only [v]; refine (sum_eq_single j (fun i _ hij => ?_)
   fun h => (h (mem_range.mpr (lt_of_le_of_lt (hnm.id_le j) h1))).elim).trans (by simp [h1, h2])
  rcases lt_or_gt_of_ne hij with l | l
  · have : ns (i + 1) ≤ ns j := hnm.monotone l; simp [show ¬ n ≤ ns (i + 1) by omega]
  · have : ns (j + 1) ≤ ns i := hnm.monotone l; simp [show ¬ ns i < n by omega]
 have hvn : ∀ n, 0 ≤ v n := fun n => sum_nonneg fun j _ => by
  split_ifs <;> [exact div_nonneg (ha0 n (by omega)) (hsp j).le; exact le_rfl; exact le_rfl]
 have hvp : ∀ J, Icc 1 (ns J) = (range J).biUnion fun j => Icc (ns j + 1) (ns (j + 1)) := fun J =>
  by
  induction J with
  | zero => simp [ns]
  | succ r ih =>
   rw [range_add_one, biUnion_insert, ← ih]; ext; simp only [mem_Icc, mem_union]
   have := hnl r; omega
 have hvw : ∀ J, Set.PairwiseDisjoint (↑(range J) : Set ℕ) fun j => Icc (ns j + 1) (ns (j + 1)) :=
  fun _ i _ j _ hij => disjoint_left.mpr fun _ p q => by
   simp only [mem_Icc] at p q
   rcases lt_or_gt_of_ne hij with l | l
   · have : ns (i + 1) ≤ ns j := hnm.monotone l; omega
   · have : ns (j + 1) ≤ ns i := hnm.monotone l; omega
 have hv2 : Summable (fun n => v n ^ 2) := summable_of_sum_range_le (c := 2)
  (fun _ => sq_nonneg _) fun M => by
  have hM : M ≤ ns M := hnm.id_le M
  calc
   ∑ n ∈ range M, v n ^ 2 ≤ ∑ n ∈ Icc 1 (ns M), v n ^ 2 := by
    rw [← sum_filter_ne_zero]; refine sum_le_sum_of_subset_of_nonneg (fun n h => ?_)
     fun _ _ _ => sq_nonneg _
    rcases mem_filter.mp h with ⟨hr, hn⟩
    have : n ≠ 0 := fun z => hn (by simp [z, hv0])
    have := mem_range.mp hr; exact mem_Icc.mpr ⟨by omega, by omega⟩
   _ = ∑ j ∈ range M, 1 / sb j := by
    rw [hvp M, sum_biUnion (hvw M)]; refine sum_congr rfl fun j _ => ?_
    have he : ∑ n ∈ Icc (ns j + 1) (ns (j + 1)), v n ^ 2 = sb j / sb j ^ 2 := by
     rw [show sb j / sb j ^ 2 = (∑ n ∈ Icc (ns j + 1) (ns (j + 1)), a n ^ 2) / sb j ^ 2 from rfl, Finset.sum_div]; exact sum_congr rfl fun n hn => by
      rw [hve j n (by have := (mem_Icc.mp hn).1; omega) (mem_Icc.mp hn).2, div_pow]
    have := (hsp j).ne'; rw [he]; field_simp
   _ ≤ ∑ j ∈ range M, ((1 : ℝ) / 2) ^ j := sum_le_sum fun j _ => by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) (hsg j)
   _ ≤ ∑' j : ℕ, ((1 : ℝ) / 2) ^ j := (summable_geometric_of_lt_one (by norm_num)
    (by norm_num)).sum_le_tsum _ fun _ _ => by positivity
   _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
 have hnav : ¬ Summable (fun n => a (n + 1) * v (n + 1)) := fun hs => by
  obtain ⟨J, hJ⟩ := exists_nat_ge ((∑' n, a (n + 1) * v (n + 1)) + 1)
  have h1 : (J : ℝ) = ∑ m ∈ range (ns J), a (m + 1) * v (m + 1) := by
   rw [← c4_rg (fun n => a n * v n), hvp J, sum_biUnion (hvw J),
    sum_congr rfl (g := fun _ => (1 : ℝ)) fun j _ => by
     rw [← div_self (hsp j).ne', show sb j / sb j = (∑ n ∈ Icc (ns j + 1) (ns (j + 1)), a n ^ 2) / sb j from rfl, Finset.sum_div]
     exact sum_congr rfl fun n hn => by
      rw [hve j n (by have := (mem_Icc.mp hn).1; omega) (mem_Icc.mp hn).2]; ring,
    sum_const, card_range, nsmul_eq_mul, mul_one]
  linarith [h1 ▸ hs.sum_le_tsum (range (ns J)) fun m _ => mul_nonneg (ha0 _ (by omega)) (hvn _)]
 exact ⟨v, hv0, hvn, hv2, hnav⟩
private lemma c4_tm (a v : ℕ → ℝ) (M : ℕ) :
 let b : ℕ → ℝ := fun m => a (m + 1) - a (m + 2)
 let d : ℤ → ℝ := fun k => if 1 ≤ k then (-1) ^ k.toNat * v k.toNat else 0
 let dM : ℕ → ℤ → ℝ := fun M k => if k ≤ M then d k else 0
 let cO : (ℤ → ℝ) → ℤ → ℝ := fun w k => w k - w (k - 1)
 let gO : (ℤ → ℝ) → ℤ → ℝ := fun w k => -a 1 * w k + a 1 * w (k - 1) +
  (∑' m : ℕ, b m * w (k + 1 * m + 1)) - ∑' m : ℕ, b m * w (k + (-1) * m + (-2))
 ∀ (hfc : Summable (fun k => cO (dM M) k ^ 2)) (hgc : Summable (fun k => gO (dM M) k ^ 2)),
  ((c4_stp hfc).toLp (fun x => cO (dM M) ⌊x⌋),
   (c4_stp hgc).toLp (fun x => gO (dM M) ⌊x⌋)) ∈ absOperatorGraph a := by
 intro b d dM cO gO hfc hgc
 let f0 : RealL2 := (c4_stp hfc).toLp fun x => cO (dM M) ⌊x⌋
 let g0 : RealL2 := (c4_stp hgc).toLp fun x => gO (dM M) ⌊x⌋
 change (f0, g0) ∈ absOperatorGraph a
 have hd0 : ∀ k, k < 1 ∨ (M : ℤ) < k → dM M k = 0 := fun k h => by
  rcases h with l | l
  · simp [dM, d, show ¬ 1 ≤ k by omega]
  · simp [dM, show ¬ k ≤ (M : ℤ) by omega]
 have hc0 : ∀ k, k < 1 ∨ (M : ℤ) + 1 < k → cO (dM M) k = 0 := fun k h => by
  dsimp only [cO]; rcases h with l | l
  · rw [hd0 k (.inl l), hd0 (k - 1) (.inl (by omega)), sub_self]
  · rw [hd0 k (.inr (by omega)), hd0 (k - 1) (.inr (by omega)), sub_self]
 have ha : ∀ᵐ x ∂volume, (∀ n : ℤ, f0 (x + n) = cO (dM M) (⌊x⌋ + n)) ∧
   g0 x = gO (dM M) ⌊x⌋ := (ae_all_iff.mpr fun n : ℤ =>
  ((measurePreserving_add_right volume (n : ℝ)).quasiMeasurePreserving.ae
   (c4_stp hfc).coeFn_toLp).mono fun _ e => by
    rw [e]; dsimp only; rw [Int.floor_add_intCast]).and
  (c4_stp hgc).coeFn_toLp
 refine ⟨ha.mono fun x ⟨hf, _⟩ => summable_of_ne_finset_zero
  (s := range (M + 2 + ⌊x⌋.natAbs)) fun n hn => ?_, ha.mono fun x ⟨hf, hg⟩ => ?_⟩
 · have : M + 2 + ⌊x⌋.natAbs ≤ n := by simpa only [mem_range, not_lt] using hn
   have p1 := hf ((n + 1 : ℕ) : ℤ); have p2 := hf (-((n + 1 : ℕ) : ℤ))
   simp only [Int.cast_natCast, Int.cast_neg, ← sub_eq_add_neg] at p1 p2
   rw [p1, p2, hc0 _ (.inr (by omega)), hc0 _ (.inl (by omega))]; simp
 · rw [hg]; set k := ⌊x⌋; set q := M + 1 + k.natAbs
   simp_rw [show ∀ n : ℕ, f0 (x + ((n + 1 : ℕ) : ℝ)) = cO (dM M) (k + (n + 1 : ℕ)) from
     fun n => by simpa using hf ((n + 1 : ℕ) : ℤ),
    show ∀ n : ℕ, f0 (x - ((n + 1 : ℕ) : ℝ)) = cO (dM M) (k - (n + 1 : ℕ)) from
     fun n => by simpa [sub_eq_add_neg] using hf (-((n + 1 : ℕ) : ℤ))]
   have htP : ∀ r, ∑ n ∈ range (r + 1), a (n + 1) * cO (dM M) (k + (n + 1 : ℕ)) =
     -a 1 * dM M k + (∑ m ∈ range r, b m * dM M (k + 1 * m + 1)) +
      a (r + 1) * dM M (k + (r + 1 : ℕ)) := fun r => by
    induction r with
    | zero => simp [cO]; ring
    | succ r ih =>
     rw [sum_range_succ, ih, sum_range_succ]; dsimp only [cO, b]
     rw [show k + ((r + 1 + 1 : ℕ) : ℤ) - 1 = k + (r + 1 : ℕ) by omega,
      show k + 1 * (r : ℤ) + 1 = k + (r + 1 : ℕ) by omega]; ring
   have htM : ∀ r, ∑ n ∈ range (r + 1), a (n + 1) * cO (dM M) (k - (n + 1 : ℕ)) =
     a 1 * dM M (k - 1) - (∑ m ∈ range r, b m * dM M (k + (-1) * m + (-2))) -
      a (r + 1) * dM M (k - (r + 1 : ℕ) - 1) := fun r => by
    induction r with
    | zero =>
     simp only [range_one, sum_singleton, Nat.zero_add, Nat.cast_one, range_zero, sum_empty,
      sub_zero, cO]; ring
    | succ r ih =>
     rw [sum_range_succ, ih, sum_range_succ]; dsimp only [cO, b]
     rw [show k - ((r + 1 : ℕ) : ℤ) - 1 = k + (-1) * r + (-2) by omega,
      show k - ((r + 1 + 1 : ℕ) : ℤ) = k + (-1) * r + (-2) by omega]; ring
   rw [tsum_eq_sum (s := range (q + 1)) fun n hn => by
     rw [hc0 _ (.inr (by rw [mem_range] at hn; omega)), mul_zero],
    tsum_eq_sum (s := range (q + 1)) fun n hn => by
     rw [hc0 _ (.inl (by rw [mem_range] at hn; omega)), mul_zero],
    htP, htM, hd0 (k + (q + 1 : ℕ)) (.inr (by omega)), hd0 (k - (q + 1 : ℕ) - 1) (.inl (by omega))]
   simp only [mul_zero, add_zero, sub_zero]; dsimp only [gO]
   rw [tsum_eq_sum (s := range q) fun m hm => by
     rw [hd0 _ (.inr (by rw [mem_range] at hm; omega)), mul_zero],
    tsum_eq_sum (s := range q) fun m hm => by
     rw [hd0 _ (.inl (by rw [mem_range] at hm; omega)), mul_zero]]; ring
private lemma c4_t2 :
  (∀ a : ℕ → ℝ, Summable (fun n => a (n + 1) ^ 2) → absOperatorGraph a = closure (operatorGraph a) ∧
   IsClosed (absOperatorGraph a) ∧ Dense (absOperatorDomain a)) ∧
  (∀ a : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ a n) → (∀ n, 1 ≤ n → a (n + 1) ≤ a n) →
   (IsClosed (absOperatorGraph a) ↔ Summable (fun n => a (n + 1) ^ 2))) := by
 refine ⟨c4_pA, fun a ha0 ham => ⟨fun hcl => ?_, fun ha => (c4_pA a ha).2.1⟩⟩
 by_contra hns
 let b : ℕ → ℝ := fun m => a (m + 1) - a (m + 2)
 have hb0 : ∀ m, 0 ≤ b m := fun m => sub_nonneg.mpr (ham (m + 1) (by omega))
 have hbt : ∀ N, ∑ m ∈ range N, b m ≤ a 1 := fun N => by
  have : ∑ m ∈ range N, b m = a 1 - a (N + 1) := by
   induction N with
   | zero => simp
   | succ r ih => rw [sum_range_succ, ih]; dsimp only [b]; ring
  linarith [ha0 (N + 1) (by omega)]
 have hbs : Summable b := summable_of_sum_range_le hb0 hbt
 rcases c4_tv ha0 hns with ⟨v, hv0, hvn, hv2, hnav⟩
 let d : ℤ → ℝ := fun k => if 1 ≤ k then (-1) ^ k.toNat * v k.toNat else 0
 let dM : ℕ → ℤ → ℝ := fun M k => if k ≤ M then d k else 0
 have hd2 : Summable (fun k => d k ^ 2) := summable_of_sum_le (fun _ => sq_nonneg _) fun F => by
  calc
   ∑ k ∈ F, d k ^ 2 = ∑ k ∈ F.filter (1 ≤ ·), v k.toNat ^ 2 := by
    rw [sum_filter]; refine sum_congr rfl fun k _ => ?_
    by_cases h : 1 ≤ k
    · dsimp only [d]; rw [if_pos h, if_pos h, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
       neg_one_sq, one_pow, one_mul]
    · simp [d, h]
   _ = ∑ n ∈ (F.filter (1 ≤ ·)).image Int.toNat, v n ^ 2 := by
    rw [sum_image fun _ p _ q _ => by
     have := (mem_filter.mp p).2; have := (mem_filter.mp q).2; omega]
   _ ≤ ∑' n, v n ^ 2 := hv2.sum_le_tsum _ fun _ _ => sq_nonneg _
 have hdM2 : ∀ M, Summable (fun k => dM M k ^ 2) := fun M =>
  .of_nonneg_of_le (fun _ => sq_nonneg _)
   (fun _ => by dsimp only [dM]; split_ifs <;> simp [sq_nonneg]) hd2
 have hdS : ∀ M, Summable (fun k => (dM M k - d k) ^ 2) := fun M =>
  .of_nonneg_of_le (fun _ => sq_nonneg _)
   (fun _ => by dsimp only [dM]; split_ifs <;> simp [sq_nonneg]) hd2
 have hdT : Tendsto (fun M => ∑' k, (dM M k - d k) ^ 2) atTop (nhds 0) :=
  squeeze_zero (fun _ => tsum_nonneg fun _ => sq_nonneg _)
   (g := fun M => (∑' i, v i ^ 2) - ∑ i ∈ range (M + 1), v i ^ 2) (fun M =>
    (hdS M).tsum_le_of_sum_le fun F => by
     rw [← hv2.sum_add_tsum_nat_add (M + 1), add_sub_cancel_left]
     calc
      ∑ k ∈ F, (dM M k - d k) ^ 2 = ∑ k ∈ F.filter ((M : ℤ) < ·), v k.toNat ^ 2 := by
       rw [sum_filter]; refine sum_congr rfl fun k _ => ?_
       by_cases h : (M : ℤ) < k
       · dsimp only [dM, d]; rw [if_neg (by omega), if_pos h, if_pos (by omega), zero_sub, neg_sq,
          mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
       · simp [dM, h, show k ≤ (M : ℤ) by omega]
      _ = ∑ i ∈ (F.filter ((M : ℤ) < ·)).image (fun k => k.toNat - (M + 1)),
        v (i + (M + 1)) ^ 2 := by
       rw [sum_image fun _ p _ q _ => by
        have := (mem_filter.mp p).2; have := (mem_filter.mp q).2; omega]
       exact sum_congr rfl fun k hk => by have := (mem_filter.mp hk).2; congr 2; omega
      _ ≤ _ := ((summable_nat_add_iff (M + 1)).mpr hv2).sum_le_tsum _ fun _ _ => sq_nonneg _)
   (by
    have h0 : (∑' i, v i ^ 2) - ∑' i, v i ^ 2 = 0 := sub_self _
    exact h0 ▸ (tendsto_const_nhds (x := ∑' i, v i ^ 2)).sub
     (hv2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
 let cO : (ℤ → ℝ) → ℤ → ℝ := fun w k => w k - w (k - 1)
 let gO : (ℤ → ℝ) → ℤ → ℝ := fun w k => -a 1 * w k + a 1 * w (k - 1) +
  (∑' m : ℕ, b m * w (k + 1 * m + 1)) - ∑' m : ℕ, b m * w (k + (-1) * m + (-2))
 have hc2 : ∀ {w : ℤ → ℝ}, Summable (fun k => w k ^ 2) →
   Summable (fun k => cO w k ^ 2) ∧ ∑' k, cO w k ^ 2 ≤ 4 * ∑' k, w k ^ 2 := fun {w} hw => by
  have h1 : Summable fun k => w (k - 1) ^ 2 := hw.comp_injective (Equiv.subRight 1).injective
  have hp : ∀ k, cO w k ^ 2 ≤ 2 * (w k ^ 2 + w (k - 1) ^ 2) := fun k => by
   dsimp only [cO]; linarith only [sq_nonneg (w k + w (k - 1))]
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hp ((hw.add h1).mul_left 2)
  refine ⟨hs, le_trans (hs.tsum_le_tsum hp ((hw.add h1).mul_left 2)) ?_⟩
  rw [tsum_mul_left, hw.tsum_add h1,
   show (∑' k, w (k - 1) ^ 2) = ∑' k, w k ^ 2 from (Equiv.subRight 1).tsum_eq fun j => w j ^ 2]
  linarith
 have hg2 : ∀ {w : ℤ → ℝ}, Summable (fun k => w k ^ 2) → Summable (fun k => gO w k ^ 2) ∧
   ∑' k, gO w k ^ 2 ≤ 16 * a 1 ^ 2 * ∑' k, w k ^ 2 := fun {w} hw => by
  have y1 := c4_yng hb0 hbs hw 1 1; have y2 := c4_yng hb0 hbs hw (-1) (-2)
  have h1 : Summable fun k => w (k - 1) ^ 2 := hw.comp_injective (Equiv.subRight 1).injective
  have s0 := ((hw.mul_left (a 1 ^ 2)).add (h1.mul_left (a 1 ^ 2)))
  have hd := ((s0.add y1.2.1).add y2.2.1).mul_left 4
  have hp : ∀ k, gO w k ^ 2 ≤ 4 * (a 1 ^ 2 * w k ^ 2 + a 1 ^ 2 * w (k - 1) ^ 2 +
    (∑' m : ℕ, b m * w (k + 1 * m + 1)) ^ 2 + (∑' m : ℕ, b m * w (k + (-1) * m + (-2))) ^ 2) :=
   fun k => by
    set p := -a 1 * w k; set q := a 1 * w (k - 1)
    set r := ∑' m : ℕ, b m * w (k + 1 * m + 1); set t := ∑' m : ℕ, b m * w (k + (-1) * m + (-2))
    change (p + q + r - t) ^ 2 ≤ _
    linarith only [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p + t), sq_nonneg (q - r),
     sq_nonneg (q + t), sq_nonneg (r + t), show p ^ 2 = a 1 ^ 2 * w k ^ 2 by ring,
     show q ^ 2 = a 1 ^ 2 * w (k - 1) ^ 2 by ring]
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hp hd
  refine ⟨hs, le_trans (hs.tsum_le_tsum hp hd) ?_⟩
  rw [tsum_mul_left, (s0.add y1.2.1).tsum_add y2.2.1, s0.tsum_add y1.2.1,
   (hw.mul_left _).tsum_add (h1.mul_left _), tsum_mul_left, tsum_mul_left,
   show (∑' k, w (k - 1) ^ 2) = ∑' k, w k ^ 2 from (Equiv.subRight 1).tsum_eq fun j => w j ^ 2]
  have hW : 0 ≤ ∑' k, w k ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  linarith only [y1.2.2, y2.2.2, mul_le_mul_of_nonneg_right
   (pow_le_pow_left₀ (tsum_nonneg hb0) (hbs.tsum_le_of_sum_range_le hbt) 2) hW]
 let fL : RealL2 := (c4_stp (hc2 hd2).1).toLp fun x => cO d ⌊x⌋
 let gL : RealL2 := (c4_stp (hg2 hd2).1).toLp fun x => gO d ⌊x⌋
 let fM : ℕ → RealL2 := fun M => (c4_stp (hc2 (hdM2 M)).1).toLp fun x => cO (dM M) ⌊x⌋
 let gM : ℕ → RealL2 := fun M => (c4_stp (hg2 (hdM2 M)).1).toLp fun x => gO (dM M) ⌊x⌋
 have hmM : ∀ M, (fM M, gM M) ∈ absOperatorGraph a := fun M =>
  c4_tm a v M (hc2 (hdM2 M)).1 (hg2 (hdM2 M)).1
 have htd : ∀ (u : ℕ → RealL2) (uL : RealL2) (K : ℝ),
   (∀ M, ‖u M - uL‖ ^ 2 ≤ K * ∑' k, (dM M k - d k) ^ 2) → Tendsto u atTop (nhds uL) :=
  fun u uL K hK => tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
   (g := fun M => sqrt (K * ∑' k, (dM M k - d k) ^ 2))
   (fun M => by rw [← sqrt_sq (norm_nonneg _)]; exact sqrt_le_sqrt (hK M))
   (by
    have h0 := hdT.const_mul K; rw [mul_zero] at h0
    have h1 := (continuous_sqrt.tendsto 0).comp h0; rwa [sqrt_zero] at h1))
 have hfT : Tendsto fM atTop (nhds fL) := htd fM fL 4 fun M => by
  rw [show fM M - fL = (c4_stp (hc2 (hdS M)).1).toLp fun x => cO (fun k => dM M k - d k) ⌊x⌋ by
   apply Lp.ext
   filter_upwards [Lp.coeFn_sub (fM M) fL, (c4_stp (hc2 (hdM2 M)).1).coeFn_toLp,
    (c4_stp (hc2 hd2).1).coeFn_toLp, (c4_stp (hc2 (hdS M)).1).coeFn_toLp] with _ p q r t
   dsimp only [fM, fL] at p; rw [p, Pi.sub_apply, q, r, t]; dsimp only [cO]; ring,
   c4_snm (hc2 (hdS M)).1]
  exact (hc2 (hdS M)).2
 have hgT : Tendsto gM atTop (nhds gL) := htd gM gL (16 * a 1 ^ 2) fun M => by
  rw [show gM M - gL = (c4_stp (hg2 (hdS M)).1).toLp fun x => gO (fun k => dM M k - d k) ⌊x⌋ by
   apply Lp.ext
   filter_upwards [Lp.coeFn_sub (gM M) gL, (c4_stp (hg2 (hdM2 M)).1).coeFn_toLp,
    (c4_stp (hg2 hd2).1).coeFn_toLp, (c4_stp (hg2 (hdS M)).1).coeFn_toLp] with x p q r t
   dsimp only [gM, gL] at p; rw [p, Pi.sub_apply, q, r, t]; dsimp only [gO]; simp_rw [mul_sub]
   rw [((c4_yng hb0 hbs (hdM2 M) 1 1).1 ⌊x⌋).tsum_sub ((c4_yng hb0 hbs hd2 1 1).1 ⌊x⌋),
    ((c4_yng hb0 hbs (hdM2 M) (-1) (-2)).1 ⌊x⌋).tsum_sub ((c4_yng hb0 hbs hd2 (-1) (-2)).1 ⌊x⌋)]
   ring, c4_snm (hg2 (hdS M)).1]
  exact (hg2 (hdS M)).2
 have hmL := hcl.mem_of_tendsto (hfT.prodMk_nhds hgT) (.of_forall hmM)
 have : NeBot (ae unitMeas) := ae_neBot.mpr fun z => one_ne_zero (by
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ) z
  rwa [unitMeas_univ, Measure.coe_zero, Pi.zero_apply] at h)
 have haU : ∀ᵐ x ∂unitMeas, (∀ n : ℕ, fL (x + ((n + 1 : ℕ) : ℝ)) = cO d (n + 1 : ℕ)) ∧
   Summable (fun n : ℕ => |a (n + 1)| *
    (|fL (x + ((n + 1 : ℕ) : ℝ))| + |fL (x - ((n + 1 : ℕ) : ℝ))|)) :=
  (ae_all_iff.mpr fun n => by
   filter_upwards [c4_sh (c4_stp (hc2 hd2).1).coeFn_toLp ((n + 1 : ℕ) : ℝ),
    ae_restrict_mem measurableSet_unitIco] with x e m
   rw [e, show x + ((n + 1 : ℕ) : ℝ) = x + (((n + 1 : ℕ) : ℤ) : ℝ) by push_cast; rfl,
    Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr m, zero_add]).and (ae_restrict_of_ae hmL.1)
 rcases haU.exists with ⟨x, hfx, hsx⟩
 refine hnav (.of_nonneg_of_le (fun n => mul_nonneg (ha0 _ (by omega)) (hvn _)) (fun n => ?_) hsx)
 rw [abs_of_nonneg (ha0 _ (by omega)), hfx n]
 refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _)))
  (ha0 _ (by omega))
 have he : cO d (n + 1 : ℕ) = (-1) ^ (n + 1) * (v (n + 1) + v n) := by
  dsimp only [cO, d]
  rw [if_pos (by omega : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ)),
   show ((n + 1 : ℕ) : ℤ).toNat = n + 1 by omega]
  rcases eq_or_ne n 0 with rfl | _
  · simp [hv0]
  · rw [if_pos (by omega : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) - 1),
     show (((n + 1 : ℕ) : ℤ) - 1).toNat = n by omega, pow_succ]; ring
 rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
  abs_of_nonneg (add_nonneg (hvn _) (hvn _))]; linarith [hvn n]
private lemma c4_t3 (a : ℕ → ℝ) :
  (Dense (normAbsDomain a) ↔ Summable (fun n => |a (n + 1)|)) ∧
   (normAbsDomain a = Set.univ ↔ Summable (fun n => |a (n + 1)|)) ∧
   (¬ Summable (fun n => |a (n + 1)|) → normAbsDomain a = {0}) ∧
   normAbsDomain a ⊆ sepOperatorDomain a ∧ sepOperatorDomain a ⊆ operatorDomain a := by
 have hn : ∀ (f : RealL2) k (c : ℝ), ‖c • shiftL2 k f‖ = |c| * ‖f‖ := fun f k c => by
  rw [norm_smul, norm_eq_abs, shiftL2_norm]
 have hu : Summable (fun n => |a (n + 1)|) → normAbsDomain a = Set.univ := fun hs =>
  Set.eq_univ_of_forall fun f => ⟨by simpa only [hn] using hs.mul_right ‖f‖,
   by simpa only [hn] using hs.mul_right ‖f‖⟩
 have hz : ¬ Summable (fun n => |a (n + 1)|) → normAbsDomain a = {0} := fun hns => by
  ext f; refine ⟨fun hf => ?_, fun hf => by
   rw [Set.mem_singleton_iff.mp hf]; exact ⟨by simp [hn], by simp [hn]⟩⟩
  by_contra hne; have hp := norm_pos_iff.mpr hne
  exact hns ((hf.1.mul_right ‖f‖⁻¹).congr fun _ => by
   rw [hn, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one])
 have hnd : ¬ Dense ({(0 : RealL2)} : Set RealL2) := fun hd => by
  rcases exists_zak_real_fiber (fun _ => 1) (memLp_const 1) (.of_forall fun _ => rfl)
   with ⟨f, _, hq⟩
  have hm : f ∈ closure ({(0 : RealL2)} : Set RealL2) := hd f
  rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hm
  simp [hm, measureReal_def] at hq
 refine ⟨⟨fun d => by by_contra h; exact hnd (hz h ▸ d), fun s => (hu s).symm ▸ dense_univ⟩,
  ⟨fun u => by by_contra h; exact hnd (hz h ▸ u ▸ dense_univ), hu⟩, hz, fun f ⟨h1, h2⟩ => ?_,
  fun _ ⟨g, hg⟩ => ⟨g, (operatorGraph_symmetric_and_closable a).2.2.2.1 hg⟩⟩
 have s1 := h1.of_norm; have s2 := h2.of_norm
 exact ⟨s1.choose + s2.choose, s1.choose, s2.choose,
  by simpa only [leftPartialSum, c4_rg (fun n : ℕ => a n • shiftL2 (n : ℤ) f)]
   using s1.choose_spec.tendsto_sum_nat,
  by simpa only [rightPartialSum, c4_rg (fun n : ℕ => a n • shiftL2 (-(n : ℤ)) f)]
   using s2.choose_spec.tendsto_sum_nat, rfl⟩
end
/-- The explicit Fejer-packet sequence `fejerBoundedClosureSeq` lies in `l^2 \ l^1`, has dense
domain `operatorDomain fejerBoundedClosureSeq` with everywhere-defined bounded closure
`IsBoundedEverywhereGraph (closure (operatorGraph fejerBoundedClosureSeq))`, yet its symmetric
partial-sum graph `operatorGraph fejerBoundedClosureSeq` is not closed (and hence not
everywhere-defined bounded). -/
theorem fejerBoundedClosureSeq_properties :
    Summable (fun n : ℕ => (fejerBoundedClosureSeq (n + 1)) ^ 2) ∧
      ¬ Summable (fun n : ℕ => |fejerBoundedClosureSeq (n + 1)|) ∧
      Dense (operatorDomain fejerBoundedClosureSeq) ∧
      IsBoundedEverywhereGraph (closure (operatorGraph fejerBoundedClosureSeq)) ∧
      ¬ IsClosed (operatorGraph fejerBoundedClosureSeq) ∧
      ¬ IsBoundedEverywhereGraph (operatorGraph fejerBoundedClosureSeq) := by
 exact c4_t1
/-- Complete `l^2` dichotomy for the pointwise almost-everywhere absolutely convergent averaging
operator `A_a^{abs}`: whenever `(a_n)_{n >= 1} in l^2`, `absOperatorGraph a` coincides identically
with `closure (operatorGraph a)` (and hence is closed and densely defined in `L^2(R)`);
conversely, for every nonnegative nonincreasing sequence `(a_n)_{n >= 1}`, `absOperatorGraph a`
is closed in `L^2(R) x L^2(R)` if and only if `(a_n)_{n >= 1} in l^2`. -/
theorem absOperatorGraph_l2_dichotomy :
    (∀ a : ℕ → ℝ, Summable (fun n : ℕ => (a (n + 1)) ^ 2) →
      absOperatorGraph a = closure (operatorGraph a) ∧
        IsClosed (absOperatorGraph a) ∧
        Dense (absOperatorDomain a)) ∧
    (∀ a : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 ≤ a n) → (∀ n : ℕ, 1 ≤ n → a (n + 1) ≤ a n) →
      (IsClosed (absOperatorGraph a) ↔ Summable (fun n : ℕ => (a (n + 1)) ^ 2))) := by
 exact c4_t2
/-- Sharp `l^1` dichotomy for the `L^2`-norm absolute-convergence domain `normAbsDomain a`:
it is dense in `L^2(R)` if and only if `a` belongs to `l^1`, collapsing to `{0}` outside `l^1`
and coinciding with all of `L^2(R)` (and lying inside `sepOperatorDomain a` and
`operatorDomain a`) whenever `a` belongs to `l^1`. -/
theorem normAbsDomain_dichotomy (a : ℕ → ℝ) :
    (Dense (normAbsDomain a) ↔ Summable (fun n : ℕ => |a (n + 1)|)) ∧
      (normAbsDomain a = Set.univ ↔ Summable (fun n : ℕ => |a (n + 1)|)) ∧
      (¬ Summable (fun n : ℕ => |a (n + 1)|) → normAbsDomain a = {0}) ∧
      normAbsDomain a ⊆ sepOperatorDomain a ∧
      sepOperatorDomain a ⊆ operatorDomain a := by
 exact c4_t3 a

end Mathoverflow471145

end
