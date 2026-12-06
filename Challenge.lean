module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace Mathoverflow471145

abbrev RealL2 : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)
noncomputable def shiftL2 (k : ℤ) (f : RealL2) : RealL2 :=
  MeasureTheory.Lp.compMeasurePreserving (fun x : ℝ => x + (k : ℝ))
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (k : ℝ)) f
noncomputable def leftPartialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) : RealL2 :=
  ∑ n ∈ Finset.Icc 1 N, a n • shiftL2 (n : ℤ) f
noncomputable def rightPartialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) : RealL2 :=
  ∑ n ∈ Finset.Icc 1 N, a n • shiftL2 (-(n : ℤ)) f
noncomputable def partialSum (a : ℕ → ℝ) (N : ℕ) (f : RealL2) : RealL2 :=
  ∑ n ∈ Finset.Icc 1 N, a n • (shiftL2 (n : ℤ) f + shiftL2 (-(n : ℤ)) f)
def operatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | Filter.Tendsto (fun N => partialSum a N p.1) Filter.atTop (nhds p.2)}
def operatorDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | ∃ g : RealL2, (f, g) ∈ operatorGraph a}
def operatorKernel (a : ℕ → ℝ) : Set RealL2 :=
  {f | (f, 0) ∈ operatorGraph a}
def sepOperatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | ∃ g₁ g₂ : RealL2,
    Filter.Tendsto (fun N => leftPartialSum a N p.1) Filter.atTop (nhds g₁) ∧
      Filter.Tendsto (fun N => rightPartialSum a N p.1) Filter.atTop (nhds g₂) ∧
      p.2 = g₁ + g₂}
def sepOperatorDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | ∃ g : RealL2, (f, g) ∈ sepOperatorGraph a}
def sepOperatorKernel (a : ℕ → ℝ) : Set RealL2 :=
  {f | (f, 0) ∈ sepOperatorGraph a}
def leftOperatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | Filter.Tendsto (fun N => leftPartialSum a N p.1) Filter.atTop (nhds p.2)}
def rightOperatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | Filter.Tendsto (fun N => rightPartialSum a N p.1) Filter.atTop (nhds p.2)}
def absOperatorGraph (a : ℕ → ℝ) : Set (RealL2 × RealL2) :=
  {p | (∀ᵐ x ∂MeasureTheory.volume,
      Summable (fun n : ℕ =>
        |a (n + 1)| * (|p.1 (x + ((n + 1 : ℕ) : ℝ))| + |p.1 (x - ((n + 1 : ℕ) : ℝ))|))) ∧
    ∀ᵐ x ∂MeasureTheory.volume,
      p.2 x = (∑' n : ℕ, a (n + 1) * p.1 (x + ((n + 1 : ℕ) : ℝ))) +
        ∑' n : ℕ, a (n + 1) * p.1 (x - ((n + 1 : ℕ) : ℝ))}
def absOperatorDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | ∃ g : RealL2, (f, g) ∈ absOperatorGraph a}
def normAbsDomain (a : ℕ → ℝ) : Set RealL2 :=
  {f | Summable (fun n : ℕ => ‖a (n + 1) • shiftL2 ((n + 1 : ℕ) : ℤ) f‖) ∧
    Summable (fun n : ℕ => ‖a (n + 1) • shiftL2 (-((n + 1 : ℕ) : ℤ)) f‖)}
def IsSymmetricGraph (G : Set (RealL2 × RealL2)) : Prop :=
  ∀ f₁ g₁ f₂ g₂ : RealL2, (f₁, g₁) ∈ G → (f₂, g₂) ∈ G →
    (∫ x : ℝ, f₁ x * g₂ x) = ∫ x : ℝ, g₁ x * f₂ x
def IsClosableGraph (G : Set (RealL2 × RealL2)) : Prop :=
  ∀ g : RealL2, ((0 : RealL2), g) ∈ closure G → g = 0
def IsBoundedEverywhereGraph (G : Set (RealL2 × RealL2)) : Prop :=
  (∀ f : RealL2, ∃ g : RealL2, (f, g) ∈ G) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : RealL2, (f, g) ∈ G → ‖g‖ ≤ C * ‖f‖
noncomputable def cosinePartialSum (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 N, a n * Real.cos (2 * Real.pi * (n : ℝ) * θ)
noncomputable def cosineMaximal (a : ℕ → ℝ) (θ : ℝ) : ENNReal :=
  ⨆ N : ℕ, ENNReal.ofReal |cosinePartialSum a N θ|
noncomputable def expPartialSum (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) * Complex.exp (2 * Real.pi * (n : ℝ) * θ * Complex.I)
noncomputable def expMaximal (a : ℕ → ℝ) (θ : ℝ) : ENNReal :=
  ⨆ N : ℕ, ENNReal.ofReal ‖expPartialSum a N θ‖
def pointwiseConvSet (a : ℕ → ℝ) : Set ℝ :=
  {θ ∈ Set.Ico (0 : ℝ) 1 |
    ∃ y : ℝ, Filter.Tendsto (fun N => cosinePartialSum a N θ) Filter.atTop (nhds y)}
def IsLocalL2Set (a : ℕ → ℝ) (E : Set ℝ) : Prop :=
  MeasurableSet E ∧ E ⊆ Set.Ico (0 : ℝ) 1 ∧
    ∃ s : ℝ → ℝ, Measurable s ∧
      Filter.Tendsto
        (fun N => ∫⁻ θ in E, ENNReal.ofReal ((cosinePartialSum a N θ - s θ) ^ 2))
        Filter.atTop (nhds 0)
def HasLocalL2Symbol (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ) : Prop :=
  MeasurableSet Ω ∧ Ω ⊆ Set.Ico (0 : ℝ) 1 ∧ Measurable s ∧
    (∃ E : ℕ → Set ℝ,
      (∀ k : ℕ, MeasurableSet (E k) ∧ E k ⊆ Ω ∧
        Filter.Tendsto
          (fun N => ∫⁻ θ in E k, ENNReal.ofReal ((cosinePartialSum a N θ - s θ) ^ 2))
          Filter.atTop (nhds 0)) ∧
      Ω = ⋃ k : ℕ, E k) ∧
    ∀ F : Set ℝ, IsLocalL2Set a F → MeasureTheory.volume (F \ Ω) = 0
def IsSepLocalL2Set (a : ℕ → ℝ) (E : Set ℝ) : Prop :=
  MeasurableSet E ∧ E ⊆ Set.Ico (0 : ℝ) 1 ∧
    ∃ e : ℝ → ℂ, Measurable e ∧
      Filter.Tendsto
        (fun N => ∫⁻ θ in E, ENNReal.ofReal (‖expPartialSum a N θ - e θ‖ ^ 2))
        Filter.atTop (nhds 0)
def HasSepLocalL2Symbol (a : ℕ → ℝ) (Ω : Set ℝ) (e : ℝ → ℂ) : Prop :=
  MeasurableSet Ω ∧ Ω ⊆ Set.Ico (0 : ℝ) 1 ∧ Measurable e ∧
    (∃ E : ℕ → Set ℝ,
      (∀ k : ℕ, MeasurableSet (E k) ∧ E k ⊆ Ω ∧
        Filter.Tendsto
          (fun N => ∫⁻ θ in E k, ENNReal.ofReal (‖expPartialSum a N θ - e θ‖ ^ 2))
          Filter.atTop (nhds 0)) ∧
      Ω = ⋃ k : ℕ, E k) ∧
    ∀ F : Set ℝ, IsSepLocalL2Set a F → MeasureTheory.volume (F \ Ω) = 0
def IsConvexNullSeq (a : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → a (n + 1) ≤ a n) ∧
    (∀ n : ℕ, 1 ≤ n → 0 ≤ a n - 2 * a (n + 1) + a (n + 2)) ∧
    Filter.Tendsto a Filter.atTop (nhds 0)
def cesaroExcess (a : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, (a k - a (M + 1))
def HasBoundedCesaroRatio (a : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 1 ≤ M → (M : ℝ) * a (M + 1) ≤ K * (1 + cesaroExcess a M)
def HasSubunitTailRatio (a : ℕ → ℝ) : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∃ M₀ : ℕ,
    ∀ M : ℕ, M₀ ≤ M → (M : ℝ) * a (M + 1) ≤ ρ * ∑ k ∈ Finset.Icc 1 M, a k
noncomputable def powerSeq (α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ (-α)
noncomputable def invLogPowSeq (β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (Real.log ((n : ℝ) + 2)) ^ (-β)
noncomputable def invLogSeq (n : ℕ) : ℝ :=
  if n = 0 then 0 else (Real.log ((n : ℝ) + 2))⁻¹
noncomputable def boundedNonL1Seq (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.sin (n : ℝ) / (n : ℝ)
noncomputable def fejerBoundedClosureSeq (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    if 3 * 2 ^ (k ^ 3) ≤ n ∧ n < 4 * 2 ^ (k ^ 3) then
      1 / ((k : ℝ) ^ 2 * ((4 * 2 ^ (k ^ 3) - n : ℕ) : ℝ))
    else if 4 * 2 ^ (k ^ 3) < n ∧ n ≤ 5 * 2 ^ (k ^ 3) then
      -(1 / ((k : ℝ) ^ 2 * ((n - 4 * 2 ^ (k ^ 3) : ℕ) : ℝ)))
    else 0
noncomputable def sepSplitSeq (n : ℕ) : ℝ :=
  if n % 4 = 1 then
    1 / ((n / 4 + 1 : ℕ) : ℝ)
  else if n % 4 = 3 then
    -(1 / ((n / 4 + 1 : ℕ) : ℝ))
  else if n % 4 = 0 ∧ 0 < n then
    (-1 : ℝ) ^ (n / 4) * ((n / 4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  else 0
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
      (IsClosed (sepOperatorGraph a) → IsClosed (sepOperatorKernel a)) := by sorry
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
          IsClosed (operatorGraph a) ∧ IsClosed (sepOperatorGraph a)) := by sorry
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
        IsClosed (operatorGraph boundedNonL1Seq)) := by sorry
theorem operatorGraph_isClosed_iff (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ)
    (hΩ : HasLocalL2Symbol a Ω s) :
    IsClosed (operatorGraph a) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂MeasureTheory.volume.restrict Ω,
        cosineMaximal a θ ≤ ENNReal.ofReal (C * (1 + |s θ|)) := by sorry
theorem operatorKernel_isClosed_iff (a : ℕ → ℝ) (Ω : Set ℝ) (s : ℝ → ℝ)
    (hΩ : HasLocalL2Symbol a Ω s) :
    IsClosed (operatorKernel a) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂MeasureTheory.volume.restrict {θ ∈ Ω | s θ = 0},
        cosineMaximal a θ ≤ ENNReal.ofReal C := by sorry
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
              expMaximal a θ ≤ ENNReal.ofReal (C * (1 + ‖e θ‖))) := by sorry
theorem convexNullSeq_closed_iff (a : ℕ → ℝ) (ha : IsConvexNullSeq a) :
    Dense (operatorDomain a) ∧ Dense (sepOperatorDomain a) ∧
      IsClosed (operatorKernel a) ∧ IsClosed (sepOperatorKernel a) ∧
      (IsClosed (operatorGraph a) ↔ IsClosed (sepOperatorGraph a)) ∧
      (IsClosed (operatorGraph a) ↔ HasBoundedCesaroRatio a) ∧
      (HasBoundedCesaroRatio a ↔
        Summable (fun n : ℕ => a (n + 1)) ∨ HasSubunitTailRatio a) := by sorry
theorem convexNullSeq_oneSided_isClosed (a : ℕ → ℝ) (ha : IsConvexNullSeq a) :
    IsClosed (leftOperatorGraph a) ∧ IsClosed (rightOperatorGraph a) := by sorry
theorem powerSeq_classification (α : ℝ) (hα : 0 < α) :
    IsConvexNullSeq (powerSeq α) ∧ HasSubunitTailRatio (powerSeq α) ∧
      Dense (operatorDomain (powerSeq α)) ∧ Dense (sepOperatorDomain (powerSeq α)) ∧
      IsClosed (operatorGraph (powerSeq α)) ∧ IsClosed (sepOperatorGraph (powerSeq α)) ∧
      IsClosed (leftOperatorGraph (powerSeq α)) ∧ IsClosed (rightOperatorGraph (powerSeq α)) ∧
      IsClosed (operatorKernel (powerSeq α)) ∧ IsClosed (sepOperatorKernel (powerSeq α)) ∧
      (Summable (fun n : ℕ => (powerSeq α (n + 1)) ^ 2) ↔ 1 / 2 < α) ∧
      (Summable (fun n : ℕ => powerSeq α (n + 1)) ↔ 1 < α) ∧
      (IsBoundedEverywhereGraph (operatorGraph (powerSeq α)) ↔ 1 < α) := by sorry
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
      ¬ IsClosed (sepOperatorGraph (invLogPowSeq β)) := by sorry
theorem mathoverflow_471145 :
    ¬ ∀ a : ℕ → ℝ,
      ¬ Summable (fun n : ℕ => (a (n + 1)) ^ 2) →
      Dense (operatorDomain a) →
      IsClosed (operatorKernel a) →
      IsClosed (operatorGraph a) := by sorry
theorem exists_dense_nonL2_nonClosed_kernel :
    ∃ a : ℕ → ℝ,
      ¬ Summable (fun n : ℕ => (a (n + 1)) ^ 2) ∧
        Dense (operatorDomain a) ∧
        ¬ IsClosed (operatorKernel a) ∧
        ¬ IsClosed (operatorGraph a) := by sorry
theorem sepSplitSeq_separates_sym_and_sep :
    ¬ Summable (fun n : ℕ => (sepSplitSeq (n + 1)) ^ 2) ∧
      Dense (operatorDomain sepSplitSeq) ∧
      Dense (sepOperatorDomain sepSplitSeq) ∧
      IsClosed (operatorGraph sepSplitSeq) ∧
      IsClosed (operatorKernel sepSplitSeq) ∧
      IsClosed (sepOperatorKernel sepSplitSeq) ∧
      IsClosed (leftOperatorGraph sepSplitSeq) ∧
      IsClosed (rightOperatorGraph sepSplitSeq) ∧
      ¬ IsClosed (sepOperatorGraph sepSplitSeq) := by sorry
theorem fejerBoundedClosureSeq_properties :
    Summable (fun n : ℕ => (fejerBoundedClosureSeq (n + 1)) ^ 2) ∧
      ¬ Summable (fun n : ℕ => |fejerBoundedClosureSeq (n + 1)|) ∧
      Dense (operatorDomain fejerBoundedClosureSeq) ∧
      IsBoundedEverywhereGraph (closure (operatorGraph fejerBoundedClosureSeq)) ∧
      ¬ IsClosed (operatorGraph fejerBoundedClosureSeq) ∧
      ¬ IsBoundedEverywhereGraph (operatorGraph fejerBoundedClosureSeq) := by sorry
theorem absOperatorGraph_l2_dichotomy :
    (∀ a : ℕ → ℝ, Summable (fun n : ℕ => (a (n + 1)) ^ 2) →
      absOperatorGraph a = closure (operatorGraph a) ∧
        IsClosed (absOperatorGraph a) ∧
        Dense (absOperatorDomain a)) ∧
    (∀ a : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 ≤ a n) → (∀ n : ℕ, 1 ≤ n → a (n + 1) ≤ a n) →
      (IsClosed (absOperatorGraph a) ↔ Summable (fun n : ℕ => (a (n + 1)) ^ 2))) := by sorry
theorem normAbsDomain_dichotomy (a : ℕ → ℝ) :
    (Dense (normAbsDomain a) ↔ Summable (fun n : ℕ => |a (n + 1)|)) ∧
      (normAbsDomain a = Set.univ ↔ Summable (fun n : ℕ => |a (n + 1)|)) ∧
      (¬ Summable (fun n : ℕ => |a (n + 1)|) → normAbsDomain a = {0}) ∧
      normAbsDomain a ⊆ sepOperatorDomain a ∧
      sepOperatorDomain a ⊆ operatorDomain a := by sorry

end Mathoverflow471145

end
