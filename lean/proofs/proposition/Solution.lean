import Target


open scoped BigOperators Matrix

noncomputable def boundaryRoot (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
noncomputable def boundaryScale (N : ℕ) : ℂ := (Real.sqrt (N : ℝ) : ℂ)
noncomputable def boundaryVector (N : ℕ) (a : Fin N) (i : Fin 4) : ℂ :=
  boundaryRoot N ^ (a.val*i.val) / boundaryScale N

lemma boundary_prim {N : ℕ} (h : 0 < N) : IsPrimitiveRoot (boundaryRoot N) N :=
  Complex.isPrimitiveRoot_exp N h.ne'

lemma boundary_root_ne {N : ℕ} (_h : 0 < N) : boundaryRoot N ≠ 0 := by
  unfold boundaryRoot
  exact Complex.exp_ne_zero _

lemma boundary_star {N : ℕ} (h : 0 < N) : star (boundaryRoot N) = boundaryRoot N ^ (N-1) := by
  have hs := Complex.inv_eq_conj ((boundary_prim h).norm'_eq_one h.ne')
  change (boundaryRoot N)⁻¹ = star (boundaryRoot N) at hs
  rw [← hs]
  calc
    (boundaryRoot N)⁻¹ = (boundaryRoot N)⁻¹ * 1 := by simp
    _ = (boundaryRoot N)⁻¹ * boundaryRoot N ^ N := by rw [(boundary_prim h).pow_eq_one]
    _ = boundaryRoot N ^ (N-1) := by
      have hp : boundaryRoot N ^ N = boundaryRoot N * boundaryRoot N ^ (N-1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hp, ← mul_assoc, inv_mul_cancel₀ (boundary_root_ne h), one_mul]

lemma boundary_scale_ne {N : ℕ} (h : 0 < N) : boundaryScale N ≠ 0 := by
  unfold boundaryScale
  exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast h : (0:ℝ) < N)).ne'

lemma boundary_scale_sq (N : ℕ) : boundaryScale N * boundaryScale N = (N:ℂ) := by
  unfold boundaryScale
  norm_cast
  exact Real.mul_self_sqrt (by positivity)

lemma boundary_scale_star (N : ℕ) : star (boundaryScale N) = boundaryScale N := by
  simp [boundaryScale]

lemma boundary_fourier {N : ℕ} (h : 0 < N) (m : ℕ) :
    (∑ a : Fin N, boundaryRoot N^(a.val*m)) = if N ∣ m then (N : ℂ) else 0 := by
  classical
  calc
    (∑ a : Fin N, boundaryRoot N^(a.val*m)) = ∑ a : Fin N, (boundaryRoot N^m)^a.val := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← pow_mul, Nat.mul_comm]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      by_cases hm : N ∣ m
      · rw [((boundary_prim h).pow_eq_one_iff_dvd m).2 hm]
        simp [hm]
      · have ne : boundaryRoot N^m ≠ 1 := fun hz => hm (((boundary_prim h).pow_eq_one_iff_dvd m).1 hz)
        have hp : (boundaryRoot N^m)^N = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, (boundary_prim h).pow_eq_one, one_pow]
        have e := geom_sum_mul (boundaryRoot N^m) N
        rw [hp, sub_self] at e
        rw [show (if N ∣ m then (N : ℂ) else 0) = 0 by simp [hm]]
        exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)

lemma boundary_effect {N : ℕ} (h : 0 < N) (a : Fin N) (i j : Fin 4) :
    boundaryVector N a i * star (boundaryVector N a j) =
      boundaryRoot N^(a.val*(i.val + (N-1)*j.val)) / N := by
  unfold boundaryVector
  rw [star_div₀, star_pow, boundary_star h, boundary_scale_star, div_mul_div_comm,
    boundary_scale_sq, ← pow_mul, ← pow_add]
  congr 2
  ring

lemma boundary_measurement {N : ℕ} (hl : 8 ≤ N) (hu : N ≤ 10) : rankOneMeasurement (boundaryVector N) := by
  classical
  have hN : 0 < N := by omega
  constructor
  · intro a ha
    have q := congrFun ha (0 : Fin 4)
    simp [boundaryVector, boundary_scale_ne hN] at q
  · intro i j
    simp_rw [boundary_effect hN, ← Finset.sum_div, boundary_fourier hN]
    have hd : N ∣ (i.val + (N-1)*j.val) ↔ i=j := by
      interval_cases N <;> fin_cases i <;> fin_cases j <;> decide
    by_cases hij : i=j
    · have hp := hd.2 hij
      rw [show (if N ∣ (i.val + (N-1)*j.val) then (N:ℂ) else 0) = (N:ℂ) by simp [hp]]
      simp [hij, Nat.cast_ne_zero.mpr hN.ne']
    · simp [mt hd.1 hij, hij]

lemma boundary_spark {N : ℕ} (hN : 0 < N) : everyFourSpan (boundaryVector N) := by
  classical
  intro s hs
  let e : Fin 4 ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hs])).symm
  let x : Fin 4 → ℂ := fun k => boundaryRoot N ^ (e k).val.val
  have hi : Function.Injective x := by
    intro k l h
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    exact (boundary_prim hN).pow_inj (e k).val.isLt (e l).val.isLt h
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2 hi)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hmem : boundaryVector N (e k).val ∈ Submodule.span ℂ (boundaryVector N '' (s : Set (Fin N))) :=
    Submodule.subset_span ⟨(e k).val, (e k).property, rfl⟩
  have heq : Matrix.vandermonde x k = boundaryScale N • boundaryVector N (e k).val := by
    ext i
    simp only [Matrix.vandermonde_apply, x, ← pow_mul, Pi.smul_apply, smul_eq_mul, boundaryVector]
    field_simp [boundary_scale_ne hN]
  change Matrix.vandermonde x k ∈ Submodule.span ℂ (boundaryVector N '' (s : Set (Fin N)))
  rw [heq]
  exact Submodule.smul_mem _ _ hmem

lemma boundary_dependent {N : ℕ} (hN : 8 ≤ N) :
    ¬ LinearIndependent ℂ (fun a => symmetricProduct (boundaryVector N a)) := by
  classical
  intro h
  have hpos : 0 < N := by omega
  let c : Fin N → ℂ := fun a => boundaryRoot N ^ a.val
  have hsum : ∑ a, c a • symmetricProduct (boundaryVector N a) = 0 := by
    ext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, symmetricProduct, boundaryVector, Pi.zero_apply]
    have hterm (a : Fin N) : boundaryRoot N^a.val *
        (boundaryRoot N^(a.val*i.val)/boundaryScale N * (boundaryRoot N^(a.val*j.val)/boundaryScale N)) =
        boundaryRoot N^(a.val*(1+i.val+j.val))/N := by
      rw [div_mul_div_comm, boundary_scale_sq, ← mul_div_assoc, ← pow_add, ← pow_add]
      congr 2
      ring
    simp_rw [hterm, ← Finset.sum_div, boundary_fourier hpos]
    have hn : ¬ N ∣ (1+i.val+j.val) := by
      have hlt : 0 < 1+i.val+j.val ∧ 1+i.val+j.val < N := by omega
      exact fun hd => (Nat.not_dvd_of_pos_of_lt hlt.1 hlt.2) hd
    simp [hn]
  have hzero := Fintype.linearIndependent_iff.mp h c hsum ⟨0,hpos⟩
  norm_num [c] at hzero



open scoped BigOperators Matrix

def repairExpo (i : Fin 4) : ℕ := ![0,1,3,7] i

def repairModMatrix (a b c d : Fin 10) : Matrix (Fin 4) (Fin 4) (ZMod 101) :=
  fun i j => (2 : ZMod 101) ^ ((![a,b,c,d] i).val * repairExpo j)

theorem checkedMinor (a b c d : Fin 10) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (repairModMatrix a b c d).det ≠ 0 := by
  revert b c d
  fin_cases a <;> decide +kernel


def repairComplexMatrix (a b c d : Fin 10) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => (2 : ℂ) ^ ((![a,b,c,d] i).val * repairExpo j)

private theorem complexMinor (a b c d : Fin 10) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (repairComplexMatrix a b c d).det ≠ 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ :=
    fun i j => (2 : ℤ) ^ ((![a,b,c,d] i).val * repairExpo j)
  have hmod : (Int.castRingHom (ZMod 101)).mapMatrix M = repairModMatrix a b c d := by
    ext i j
    change (↑((2 : ℤ) ^ ((![a,b,c,d] i).val * repairExpo j)) : ZMod 101) = _
    push_cast
    rfl
  have hc : (Int.castRingHom ℂ).mapMatrix M = repairComplexMatrix a b c d := by
    ext i j
    change (↑((2 : ℤ) ^ ((![a,b,c,d] i).val * repairExpo j)) : ℂ) = _
    push_cast
    rfl
  have hdet : M.det ≠ 0 := by
    intro h
    apply checkedMinor a b c d hab hbc hcd
    rw [← hmod, ← RingHom.map_det, h, map_zero]
  rw [← hc, ← RingHom.map_det]
  change (↑M.det : ℂ) ≠ 0
  exact_mod_cast hdet

def repairRaw {N : ℕ} (a : Fin N) (i : Fin 4) : ℂ := (2 : ℂ) ^ (a.val * repairExpo i)

theorem repairRowsDet {N : ℕ} (hN : N ≤ 10) (e : Fin 4 → Fin N) (he : StrictMono e) :
    (Matrix.of fun i j => repairRaw (e i) j : Matrix (Fin 4) (Fin 4) ℂ).det ≠ 0 := by
  let f : Fin 4 → Fin 10 := fun i => Fin.castLE hN (e i)
  have h01 : f 0 < f 1 := he (by decide)
  have h12 : f 1 < f 2 := he (by decide)
  have h23 : f 2 < f 3 := he (by decide)
  have heq : (Matrix.of fun i j => repairRaw (e i) j : Matrix (Fin 4) (Fin 4) ℂ) =
      repairComplexMatrix (f 0) (f 1) (f 2) (f 3) := by
    ext i j
    fin_cases i <;> rfl
  rw [heq]
  exact complexMinor _ _ _ _ h01 h12 h23

theorem repairRawSpark {N : ℕ} (hN : N ≤ 10) : everyFourSpan (@repairRaw N) := by
  classical
  intro s hs
  let e := s.orderEmbOfFin hs
  have hl := Matrix.linearIndependent_rows_of_det_ne_zero (repairRowsDet hN e e.strictMono)
  have hspan := hl.span_eq_top_of_card_eq_finrank' (by simp)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨e i, s.orderEmbOfFin_mem hs i, rfl⟩

def repairPair (i : Fin 10) : Fin 4 × Fin 4 :=
  ![(0,0),(0,1),(1,1),(0,2),(1,2),(2,2),(0,3),(1,3),(2,3),(3,3)] i

def repairPairSum (i : Fin 10) : ℕ := repairExpo (repairPair i).1 + repairExpo (repairPair i).2

private theorem pairSum_inj : Function.Injective repairPairSum := by decide +kernel

theorem repairRawSymmetric {N : ℕ} (hN : N ≤ 10) :
    LinearIndependent ℂ (fun a : Fin N => symmetricProduct (repairRaw a)) := by
  classical
  let x : Fin N → ℂ := fun i => (2 : ℂ) ^ repairPairSum (Fin.castLE hN i)
  have hx : Function.Injective x := by
    intro i j h
    have h' : (2 : ℕ) ^ repairPairSum (Fin.castLE hN i) =
        (2 : ℕ) ^ repairPairSum (Fin.castLE hN j) := by
      change (2 : ℂ) ^ repairPairSum (Fin.castLE hN i) = (2 : ℂ) ^ repairPairSum (Fin.castLE hN j) at h
      exact_mod_cast h
    have he := pairSum_inj (Nat.pow_right_injective (by decide) h')
    exact Fin.castLE_injective hN he
  have hl := Matrix.linearIndependent_cols_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2 hx)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp hl c
  ext i
  have he := congrFun (congrFun hc (repairPair (Fin.castLE hN i)).1) (repairPair (Fin.castLE hN i)).2
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, symmetricProduct, repairRaw,
    smul_eq_mul, ← pow_add] at he
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply,
    Matrix.vandermonde_apply, x, smul_eq_mul, ← pow_mul, repairPairSum]
  simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm] using he



open scoped BigOperators Matrix MatrixOrder ComplexOrder

def repairColumns {N : ℕ} (v : Fin N → Fin 4 → ℂ) : Matrix (Fin 4) (Fin N) ℂ :=
  fun i a => v a i

private def symmetricMap (B : Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin 4 → Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → ℂ) where
  toFun X i j := ∑ k : Fin 4, ∑ l : Fin 4, B i k * B j l * X k l
  map_add' X Y := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

private theorem symmetricMap_apply (B : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    symmetricMap B (symmetricProduct v) = symmetricProduct (B *ᵥ v) := by
  ext i j
  simp only [symmetricMap, LinearMap.coe_mk, AddHom.coe_mk, symmetricProduct, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem repairNormalize {N : ℕ} (v : Fin N → Fin 4 → ℂ)
    (hv : ∀ a, v a ≠ 0) (hspan : everyFourSpan v)
    (hind : LinearIndependent ℂ (fun a => symmetricProduct (v a)))
    (hrow : Function.Injective (repairColumns v).vecMul) :
    ∃ w : Fin N → Fin 4 → ℂ, rankOneMeasurement w ∧ everyFourSpan w ∧
      LinearIndependent ℂ (fun a => symmetricProduct (w a)) := by
  classical
  let A := repairColumns v
  let G := A * Aᴴ
  have hG : G.PosDef := Matrix.PosDef.mul_conjTranspose_self A hrow
  let B := CFC.sqrt G
  have hB : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hsq : B ^ 2 = G := CFC.sq_sqrt G (Matrix.nonneg_iff_posSemidef.mpr hG.posSemidef)
  have hBunit : IsUnit B := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hsq.symm ▸ hG.isUnit)
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBunit
  let C := B⁻¹
  have hCB : C * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hBC : B * C = 1 := Matrix.mul_nonsing_inv B hdet
  have hC : Cᴴ = C := by
    dsimp [C]
    rw [Matrix.conjTranspose_nonsing_inv, hB.eq]
  let w : Fin N → Fin 4 → ℂ := fun a => C *ᵥ v a
  have hrecover (a : Fin N) : B *ᵥ w a = v a := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hBC, Matrix.one_mulVec]
  have hCA : repairColumns w = C * A := rfl
  have hframe : repairColumns w * (repairColumns w)ᴴ = 1 := by
    rw [hCA]
    calc
      _ = C * G * C := by
        dsimp [G]
        rw [Matrix.conjTranspose_mul, hC]
        simp only [Matrix.mul_assoc]
      _ = (C * B) * (B * C) := by
        rw [← hsq, pow_two]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCB, hBC, one_mul]
  refine ⟨w, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    have h := hrecover a
    rw [ha, Matrix.mulVec_zero] at h
    exact hv a h.symm
  · intro i j
    have h := congrArg (fun D : Matrix (Fin 4) (Fin 4) ℂ => D i j) hframe
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, repairColumns, Matrix.one_apply] using h
  · intro s hs
    have h := congrArg (Submodule.map C.mulVecLin) (hspan s hs)
    rw [Submodule.map_span, Submodule.map_top] at h
    have hset : C.mulVecLin '' (v '' (s : Set (Fin N))) = w '' (s : Set (Fin N)) := by
      rw [Set.image_image]
      rfl
    rw [hset] at h
    have hsurj : Function.Surjective C.mulVecLin := by
      intro x
      refine ⟨B *ᵥ x, ?_⟩
      change C *ᵥ (B *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
    rw [LinearMap.range_eq_top.mpr hsurj] at h
    exact h
  · rw [Fintype.linearIndependent_iff]
    intro c hc a
    have heq (b : Fin N) : symmetricMap B (symmetricProduct (w b)) = symmetricProduct (v b) := by
      rw [symmetricMap_apply, hrecover]
    have hh := congrArg (symmetricMap B) hc
    simp only [map_sum, map_smul, heq, map_zero] at hh
    exact Fintype.linearIndependent_iff.mp hind c hh a



open scoped BigOperators Matrix

private theorem repairRowInjective {N : ℕ} (hl : 8 ≤ N) (hu : N ≤ 10) :
    Function.Injective (repairColumns (@repairRaw N)).vecMul := by
  let e : Fin 4 → Fin N := Fin.castLE (by omega : 4 ≤ N)
  have he : StrictMono e := fun i j hij => hij
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => repairRaw (e i) j
  have hdet : M.det ≠ 0 := repairRowsDet hu e he
  have hunit : IsUnit M.transpose := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  intro x y hxy
  apply (Matrix.vecMul_injective_iff_isUnit.mpr hunit)
  ext j
  exact congrFun hxy (e j)

private theorem independentFrame {N : ℕ} (hl : 8 ≤ N) (hu : N ≤ 10) :
    ∃ v : Fin N → Fin 4 → ℂ, rankOneMeasurement v ∧ everyFourSpan v ∧
      LinearIndependent ℂ (fun a => symmetricProduct (v a)) := by
  have hne (a : Fin N) : repairRaw a ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 4)
    simp [repairRaw, repairExpo] at hh
  exact repairNormalize repairRaw hne (repairRawSpark hu) (repairRawSymmetric hu)
    (repairRowInjective hl hu)

theorem wishpool_solution : wishpool_target_prop := by
  intro N hl hu
  have hp : 0 < N := by omega
  exact ⟨⟨boundaryVector N, boundary_measurement hl hu, boundary_spark hp, boundary_dependent hl⟩,
    independentFrame hl hu⟩


