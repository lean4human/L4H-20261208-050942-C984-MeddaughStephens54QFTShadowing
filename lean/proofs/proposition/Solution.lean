-- trureturing-ref: 3ce4a1dcbf904044db85d3f5f13d9a0ae92f5871
import Target
import D5.S1.Dynamics.Shadowing.QuasiFiniteType

open Set Filter SymbolicDynamics.FullShift
open scoped Uniformity

private def agreesOnPrefix {A : Type} (k : ℕ) (x y : ℕ → A) : Prop :=
  ∀ i ≤ k, x i = y i

private theorem prefixEntourageBasis {A : Type} [UniformSpace A] [DiscreteUniformity A]
    (X : Subshift A ℕ) (E : Set (X.carrier × X.carrier)) :
    E ∈ 𝓤 X.carrier ↔
      ∃ k : ℕ, ∀ x y : X.carrier, agreesOnPrefix k x.1 y.1 → (x, y) ∈ E := by
  let W (j : ℕ) : Set ((ℕ → A) × (ℕ → A)) := {xy | xy.1 j = xy.2 j}
  have hU : 𝓤 (ℕ → A) = ⨅ j : ℕ, 𝓟 (W j) := by
    rw [Pi.uniformity]
    simp_rw [DiscreteUniformity.eq_principal_setRelId, Filter.comap_principal]
    rfl
  constructor
  · intro hE
    rw [uniformity_setCoe] at hE
    obtain ⟨S, hS, hSE⟩ := Filter.mem_comap.mp hE
    rw [hU] at hS
    obtain ⟨J, hJ, hJS⟩ := (hasBasis_iInf_principal_finite W).mem_iff.mp hS
    obtain ⟨k, hk⟩ := hJ.bddAbove
    refine ⟨k, fun x y hxy => hSE (hJS ?_)⟩
    exact Set.mem_iInter₂.mpr fun j hj => hxy j (hk hj)
  · rintro ⟨k, hk⟩
    have hW (j : ℕ) : W j ∈ 𝓤 (ℕ → A) :=
      (Pi.uniformContinuous_proj (fun _ : ℕ => A) j)
        (DiscreteUniformity.relId_mem_uniformity A)
    have hJ := (Filter.biInter_mem (Set.finite_Iic k)).mpr (fun j _ => hW j)
    rw [uniformity_setCoe]
    refine Filter.mem_comap.mpr ⟨_, hJ, ?_⟩
    rintro ⟨x, y⟩ hxy
    exact hk x y fun j hj => Set.mem_iInter₂.mp hxy j hj

private theorem prefixMetricControls {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] (X : Subshift A ℕ) (d : MetricSpace X.carrier)
    (hd : d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.carrier)) :
    let := d
    (∀ k : ℕ, ∃ ε > 0, ∀ x y : X.carrier,
      dist x y < ε → agreesOnPrefix k x.1 y.1) ∧
    (∀ ε > 0, ∃ k : ℕ, ∀ x y : X.carrier,
      agreesOnPrefix k x.1 y.1 → dist x y < ε) := by
  let : UniformSpace A :=
    (⊥ : UniformSpace A).replaceTopology
      ((inferInstance : DiscreteTopology A).eq_bot.trans UniformSpace.toTopologicalSpace_bot.symm)
  let U : UniformSpace X.carrier := inferInstance
  let : CompactSpace X.carrier := isCompact_iff_compactSpace.mp X.isClosed.isCompact
  have hCompact : @CompactSpace X.carrier d.toUniformSpace.toTopologicalSpace := by
    rw [hd]
    infer_instance
  have hFilter : @uniformity X.carrier d.toUniformSpace = @uniformity X.carrier U := by
    rw [← @nhdsSet_diagonal_eq_uniformity _ d.toUniformSpace hCompact,
      ← @nhdsSet_diagonal_eq_uniformity _ U inferInstance]
    have hTop : d.toUniformSpace.toTopologicalSpace = U.toTopologicalSpace := hd
    exact congrArg (fun t : TopologicalSpace X.carrier =>
      @nhdsSet _ (@instTopologicalSpaceProd _ _ t t) (diagonal X.carrier)) hTop
  let := d
  constructor
  · intro k
    let E : Set (X.carrier × X.carrier) := {xy | agreesOnPrefix k xy.1.1 xy.2.1}
    have hE : E ∈ @uniformity X.carrier d.toUniformSpace := by
      rw [hFilter]
      exact (prefixEntourageBasis X E).mpr ⟨k, fun _ _ h => h⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hE
    exact ⟨ε, hε, fun _ _ h => hsub h⟩
  · intro ε hε
    let E : Set (X.carrier × X.carrier) := {xy | dist xy.1 xy.2 < ε}
    have hE : E ∈ @uniformity X.carrier d.toUniformSpace := Metric.dist_mem_uniformity hε
    rw [hFilter] at hE
    exact (prefixEntourageBasis X E).mp hE

private theorem forwardSplice {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : Subshift A ℕ) (h : MeddaughStephens54.forwardQFT X) :
    ∃ M : ℕ, ∀ (s : ℕ) (x y : X.carrier),
      agreesOnPrefix M (MeddaughStephens54.shiftAt X s x).1 y.1 →
      ∃ z : X.carrier, (∀ i < s, z.1 i = x.1 i) ∧
        (∀ i : ℕ, z.1 (s + M + i) = y.1 (M + i)) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun s x y hxy => ?_⟩
  let candidates (j : ℕ) : Set X.carrier := {z |
    (∀ i < s, z.1 i = x.1 i) ∧ (∀ i < j, z.1 (s + M + i) = y.1 (M + i))}
  have hNonempty (j : ℕ) : (candidates j).Nonempty := by
    let u : Fin s → A := fun i => x.1 i.1
    let w : Fin M → A := fun i => y.1 i.1
    let v : Fin j → A := fun i => y.1 (M + i.1)
    obtain ⟨_, z, hzu, _, hzv⟩ := hM M le_rfl s j u w v
      ⟨x, fun i => by simp [u], fun i => hxy i.1 (Nat.le_of_lt i.2)⟩
      ⟨y, fun i => by simp [w], fun _ => rfl⟩
    exact ⟨z, fun i hi => by simpa [u] using hzu ⟨i, hi⟩, fun i hi => hzv ⟨i, hi⟩⟩
  have hClosedCoord (i : ℕ) (value : A) : IsClosed {z : X.carrier | z.1 i = value} := by
    have hEval : Continuous (fun z : X.carrier => z.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (isClosed_discrete ({value} : Set A)).preimage hEval
  have hClosed (j : ℕ) : IsClosed (candidates j) := by
    simp only [candidates, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun _ => hClosedCoord i (x.1 i)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        hClosedCoord (s + M + i) (y.1 (M + i)))
  let : CompactSpace X.carrier := isCompact_iff_compactSpace.mp X.isClosed.isCompact
  have hNested (j : ℕ) : candidates (j + 1) ⊆ candidates j :=
    fun _ hz => ⟨hz.1, fun i hi => hz.2 i (Nat.lt_succ_of_lt hi)⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    candidates hNested hNonempty (hClosed 0).isCompact hClosed
  have hAll := Set.mem_iInter.mp hz
  exact ⟨z, (hAll 0).1, fun i => (hAll (i + 1)).2 i (Nat.lt_succ_self i)⟩

open MeddaughStephens54 (matchesForward)

private theorem forwardQFT_iff_forwardShadowing {A : Type} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (X : Subshift A ℕ) (d : MetricSpace X.carrier)
    (hd : d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.carrier)) :
    let := d
    MeddaughStephens54.forwardQFT X ↔ MeddaughStephens54.forwardShadowing X := by
  have controls := prefixMetricControls X d hd
  let := d
  obtain ⟨hSmall, hLarge⟩ := controls
  constructor
  · intro h ε hε
    obtain ⟨M, hSplice⟩ := forwardSplice X h
    obtain ⟨k, hk⟩ := hLarge ε hε
    obtain ⟨δ, hδ, hClose⟩ := hSmall M
    refine ⟨δ, hδ, M + k + 1, by omega, fun s x y hxy => ?_⟩
    obtain ⟨z, hLeft, hRight⟩ := hSplice s x y (hClose _ _ hxy)
    refine ⟨z, ?_, ?_⟩
    · intro t ht
      apply hk
      intro j hj
      exact hLeft (t + j) (by omega)
    · intro t ht
      apply hk
      intro j hj
      change z.1 (t + j) = y.1 (t - s + j)
      have h := hRight (t + j - (s + M))
      rwa [show s + M + (t + j - (s + M)) = t + j by omega,
        show M + (t + j - (s + M)) = t - s + j by omega] at h
  · intro h
    obtain ⟨ε, hε, hZero⟩ := hSmall 0
    obtain ⟨δ, hδ, L, _, hJoin⟩ := h ε hε
    obtain ⟨k, hk⟩ := hLarge δ hδ
    refine ⟨2 * L + k + 1, fun n hn p q u w v hx hy => ?_⟩
    obtain ⟨x, hxu, hxw⟩ := hx
    obtain ⟨y, hyw, hyv⟩ := hy
    let s := p + L
    let y' := MeddaughStephens54.shiftAt X L y
    have hClose : dist (MeddaughStephens54.shiftAt X s x) y' < δ := by
      apply hk
      intro j hj
      let i : Fin n := ⟨L + j, by omega⟩
      simpa [MeddaughStephens54.shiftAt, shift_apply, s, y', i, Nat.add_assoc] using
        (hxw i).trans (hyw i).symm
    obtain ⟨z, hLeft, hRight⟩ := hJoin s x y' hClose
    refine ⟨fun i => z.1 (p + i.1), z, ?_, fun _ => rfl, ?_⟩
    · intro i
      have hTrace := hLeft i.1 (by dsimp [s]; omega)
      have hz : z.1 i.1 = x.1 i.1 := by
        simpa [MeddaughStephens54.shiftAt, shift_apply] using hZero _ _ hTrace 0 le_rfl
      simpa using hz.trans (by simpa using hxu i : x.1 i.1 = u i)
    · intro i
      have ht : s + L ≤ p + n + i.1 := by dsimp [s]; omega
      have hz := hZero _ _ (hRight (p + n + i.1) ht) 0 le_rfl
      have hz' : z.1 (p + n + i.1) = y.1 (L + (p + n + i.1 - s)) := by
        simpa [MeddaughStephens54.shiftAt, shift_apply, y'] using hz
      rw [show L + (p + n + i.1 - s) = n + i.1 by dsimp [s]; omega] at hz'
      exact hz'.trans (hyv i)

theorem wishpool_solution : wishpool_target_prop := by
  intro A _ _ _
  constructor
  · intro X d hd
    exact D5.S1.Dynamics.Shadowing.quasiFiniteType_iff_twoTailShadowing X d hd
  · exact fun X d hd => forwardQFT_iff_forwardShadowing X d hd
