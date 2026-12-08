import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Topology.MetricSpace.Defs

open SymbolicDynamics.FullShift

/-- The left shift at a time in the indexing monoid. -/
def MeddaughStephens54.shiftAt {A G : Type} [TopologicalSpace A] [AddMonoid G]
    (X : Subshift A G) (i : G) (x : X.carrier) : X.carrier :=
  ⟨shift i x.1, X.mapsTo i x.2⟩

/-- A word indexed by an integer interval occurs at those coordinates. -/
def MeddaughStephens54.matchesBilateral {A : Type} {a b : ℤ}
    (x : ℤ → A) (w : Set.Icc a b → A) : Prop :=
  ∀ i : Set.Icc a b, x i.1 = w i

/-- Definition 3.5, placing the two legal concatenations on the same bridge interval. -/
def MeddaughStephens54.bilateralQFT {A : Type} [TopologicalSpace A]
    (X : Subshift A ℤ) : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ (a : ℤ) (p q : ℕ),
    ∀ (u : Set.Icc (a - p) (a - 1) → A)
      (w : Set.Icc a (a + n - 1) → A)
      (v : Set.Icc (a + n) (a + n + q - 1) → A),
    (∃ x : X.carrier, matchesBilateral x.1 u ∧ matchesBilateral x.1 w) →
    (∃ y : X.carrier, matchesBilateral y.1 w ∧ matchesBilateral y.1 v) →
    ∃ w' : Set.Icc a (a + n - 1) → A, ∃ z : X.carrier,
      matchesBilateral z.1 u ∧ matchesBilateral z.1 w' ∧ matchesBilateral z.1 v

/-- One orbit traces a single-jump pseudo-orbit outside a uniform interval about time zero. -/
def MeddaughStephens54.bilateralShadowing {A : Type} [TopologicalSpace A]
    (X : Subshift A ℤ) [MetricSpace X.carrier] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, 0 < L ∧
    ∀ x y : X.carrier, dist x y < δ →
      ∃ z : X.carrier,
        (∀ t : ℤ, t ≤ -(L : ℤ) → dist (shiftAt X t z) (shiftAt X t x) < ε) ∧
        (∀ t : ℤ, (L : ℤ) ≤ t → dist (shiftAt X t z) (shiftAt X t y) < ε)

/-- A natural-time word of length n occurs starting at the specified coordinate. -/
def MeddaughStephens54.matchesForward {A : Type} {n : ℕ}
    (x : ℕ → A) (start : ℕ) (w : Fin n → A) : Prop :=
  ∀ i : Fin n, x (start + i.1) = w i

/-- Definition 3.5 for forward shifts. Each legal concatenation is moved to the origin. -/
def MeddaughStephens54.forwardQFT {A : Type} [TopologicalSpace A]
    (X : Subshift A ℕ) : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ p q : ℕ,
    ∀ (u : Fin p → A) (w : Fin n → A) (v : Fin q → A),
    (∃ x : X.carrier, matchesForward x.1 0 u ∧ matchesForward x.1 p w) →
    (∃ y : X.carrier, matchesForward y.1 0 w ∧ matchesForward y.1 n v) →
    ∃ w' : Fin n → A, ∃ z : X.carrier,
      matchesForward z.1 0 u ∧ matchesForward z.1 p w' ∧ matchesForward z.1 (p + n) v

/-- One orbit traces both available pieces of a forward single-jump pseudo-orbit.
The tolerance and the size of the omitted interval are uniform in the jump time. -/
def MeddaughStephens54.forwardShadowing {A : Type} [TopologicalSpace A]
    (X : Subshift A ℕ) [MetricSpace X.carrier] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, 0 < L ∧
    ∀ (s : ℕ) (x y : X.carrier), dist (shiftAt X s x) y < δ →
      ∃ z : X.carrier,
        (∀ t : ℕ, t + L ≤ s → dist (shiftAt X t z) (shiftAt X t x) < ε) ∧
        (∀ t : ℕ, s + L ≤ t → dist (shiftAt X t z) (shiftAt X (t - s) y) < ε)

/-- Meddaugh–Stephens, Question 5.4, for both full-shift index sets of Section 2. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [DiscreteTopology A] [Finite A],
    (∀ (X : Subshift A ℤ) (d : MetricSpace X.carrier),
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.carrier) →
      letI : MetricSpace X.carrier := d
      MeddaughStephens54.bilateralQFT X ↔ MeddaughStephens54.bilateralShadowing X) ∧
    (∀ (X : Subshift A ℕ) (d : MetricSpace X.carrier),
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.carrier) →
      letI : MetricSpace X.carrier := d
      MeddaughStephens54.forwardQFT X ↔ MeddaughStephens54.forwardShadowing X)
