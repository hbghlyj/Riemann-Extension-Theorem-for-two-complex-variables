import Mathlib

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise

open Complex Metric Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

noncomputable section

/-!
# Riemann Extension Theorem (two complex variables)

Let `Z = {f = 0}` be the vanishing set of a holomorphic function `f` of two complex
variables `(z, w)`.  If `g` is holomorphic on `Ω \ Z` and bounded, then `g` extends to a
holomorphic function on (an interior polydisc of) `Ω`.

We follow the classical proof: after reducing to a polydisc situation in which `f` does not
vanish on the distinguished circle `|w| = r` (for `|z| ≤ ε`), the extension is given by the
one–variable Cauchy integral

  `G(z,w) = (2πi)⁻¹ ∮_{|u|=r} g(z,u)/(u-w) du`.

The two key analytic inputs are Riemann's removable singularity theorem and the one–variable
Cauchy integral formula, both available in Mathlib.
-/

/-- The candidate holomorphic extension, given by the one–variable Cauchy integral in the
second variable along the circle of radius `r`. -/
noncomputable def Gfun (r : ℝ) (g : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fun p => (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ u in C(0, r), (u - p.2)⁻¹ • g (p.1, u)

/-
**Removable singularities over a finite set.**  If `h` is holomorphic on an open set `D`
with finitely many points `s` removed, and is bounded there, then it extends holomorphically
to all of `D`.
-/
lemma removable_extension_finite {D : Set ℂ} (hD : IsOpen D) {s : Set ℂ} (hs : s.Finite)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (D \ s)) (M : ℝ)
    (hb : ∀ z ∈ D \ s, ‖h z‖ ≤ M) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H D ∧ Set.EqOn H h (D \ s) := by
  -- We'll use induction on the size of the finite set $s$.
  have h_ind : ∀ s : Finset ℂ, ∀ {h : ℂ → ℂ}, DifferentiableOn ℂ h (D \ s) → (∀ z ∈ D \ s, ‖h z‖ ≤ M) → ∃ H : ℂ → ℂ, DifferentiableOn ℂ H D ∧ EqOn H h (D \ s) := by
    intro s h hh hb;
    induction' s using Finset.induction with c s hs ih generalizing h;
    · exact ⟨ h, by simpa using hh, fun x hx => rfl ⟩;
    · by_cases hc : c ∈ D;
      · -- By the Riemann removable singularity theorem, $h$ extends holomorphically to $D \setminus s$.
        obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℂ → ℂ, DifferentiableOn ℂ H₁ (D \ s) ∧ EqOn H₁ h (D \ (insert c s)) := by
          have h_riemann : DifferentiableOn ℂ (Function.update h c (limUnder (nhdsWithin c {c}ᶜ) h)) (insert c (D \ (insert c s))) := by
            apply Complex.differentiableOn_update_limUnder_insert_of_isLittleO;
            · rw [ mem_nhdsWithin_iff_exists_mem_nhds_inter ];
              exact ⟨ D \ s, IsOpen.mem_nhds ( hD.sdiff <| s.finite_toSet.isClosed ) <| by aesop, fun x hx => by aesop ⟩;
            · aesop;
            · rw [ Asymptotics.isLittleO_iff_tendsto ] <;> norm_num;
              · have h_bounded : ∃ C, ∀ᶠ z in nhdsWithin c {c}ᶜ, ‖h z - h c‖ ≤ C := by
                  use M + ‖h c‖;
                  rw [ eventually_nhdsWithin_iff ];
                  filter_upwards [ hD.mem_nhds hc, ( s.finite_toSet.isClosed.isOpen_compl.mem_nhds <| by aesop ) ] with x hx₁ hx₂ using fun hx₃ => le_trans ( norm_sub_le _ _ ) <| add_le_add ( hb x ⟨ hx₁, by aesop ⟩ ) le_rfl;
                exact squeeze_zero_norm' ( by filter_upwards [ h_bounded.choose_spec ] with z hz; simpa [ abs_mul ] using mul_le_mul_of_nonneg_right hz ( norm_nonneg _ ) ) ( by simpa using tendsto_nhdsWithin_of_tendsto_nhds ( Continuous.tendsto' ( by continuity ) _ _ <| by simpa ) );
              · exact fun x hx => by rw [ sub_eq_zero.mp hx, sub_self ] ;
          refine' ⟨ _, h_riemann.mono _, _ ⟩;
          · grind;
          · intro z hz; aesop;
        obtain ⟨H₂, hH₂⟩ := ih hH₁.left (by
        intro z hz; by_cases hz' : z = c <;> simp_all +decide [ Set.diff_eq ] ;
        · -- Since $H₁$ is differentiable at $c$, we have $\lim_{z \to c} H₁(z) = H₁(c)$.
          have h_lim : Filter.Tendsto H₁ (nhdsWithin c {c}ᶜ) (nhds (H₁ c)) := by
            have h_lim : DifferentiableAt ℂ H₁ c := by
              exact hH₁.1.differentiableAt ( IsOpen.mem_nhds ( hD.inter ( isOpen_compl_iff.mpr <| s.finite_toSet.isClosed ) ) ⟨ hc, hs ⟩ );
            exact h_lim.continuousAt.continuousWithinAt.tendsto;
          have h_lim : ∀ᶠ z in nhdsWithin c {c}ᶜ, ‖H₁ z‖ ≤ M := by
            rw [ eventually_nhdsWithin_iff ];
            filter_upwards [ hD.mem_nhds hc, IsOpen.mem_nhds ( isOpen_compl_iff.mpr <| s.finite_toSet.isClosed ) hs ] with x hx₁ hx₂ using fun hx₃ => by simpa [ hH₁.2 ⟨ hx₁, by aesop ⟩ ] using hb x hx₁ hx₃ hx₂;
          exact le_of_tendsto ( Filter.Tendsto.norm ‹_› ) h_lim;
        · exact hH₁.2 ⟨ hz.1, by aesop ⟩ ▸ hb z hz.1 hz' hz.2);
        use H₂;
        simp_all +decide [ EqOn ];
      · simp_all +decide [ Finset.coe_insert, Set.diff_eq ];
        convert ih ( show DifferentiableOn ℂ h ( D ∩ ( s : Set ℂ ) ᶜ ) from ?_ ) ( fun z hz hzs => hb z hz ( by aesop ) hzs ) using 1;
        · congr! 3;
          grind;
        · convert hh using 1 ; ext ; aesop;
  obtain ⟨ s, rfl ⟩ := hs.exists_finset_coe; aesop;

/-
If the slice `u ↦ f (z₀, u)` is analytic on the disc of radius `R` (because the whole disc maps
into `Ω`) and is nonzero at some point `u₁` of that disc, then its zeros inside any strictly
smaller closed disc form a finite set.  This is the identity principle plus compactness.
-/
lemma slice_zeros_finite
    {Ω : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {z₀ : ℂ} {ρ R : ℝ} (hρR : ρ < R)
    (hball : Metric.closedBall (0 : ℂ) R ⊆ {u : ℂ | (z₀, u) ∈ Ω})
    {u₁ : ℂ} (hu₁ : ‖u₁‖ < R) (hne : f (z₀, u₁) ≠ 0) :
    {u : ℂ | ‖u‖ ≤ ρ ∧ f (z₀, u) = 0}.Finite := by
  -- By the identity principle, if $F(u) = f(z₀, u)$ is zero on a set with an accumulation point in $ball 0 R$, then $F$ is identically zero on $ball 0 R$.
  have h_id : ∀ u₀ ∈ Metric.ball 0 R, f (z₀, u₀) = 0 → ∃ v ∈ Metric.ball 0 R, f (z₀, v) ≠ 0 ∧ ∀ᶠ u in nhds u₀, f (z₀, u) = 0 → u = u₀ := by
    intro u₀ hu₀ h₀
    have h_analytic : AnalyticOnNhd ℂ (fun u => f (z₀, u)) (Metric.ball 0 R) := by
      apply_rules [ DifferentiableOn.analyticOnNhd ];
      · exact hf.comp ( differentiableOn_const _ |> DifferentiableOn.prodMk <| differentiableOn_id ) fun u hu => hball <| Metric.mem_closedBall.mpr <| le_of_lt hu;
      · exact Metric.isOpen_ball
    have h_isolated : ∀ᶠ u in nhds u₀, f (z₀, u) = 0 → u = u₀ := by
      have := h_analytic u₀ hu₀; have := this.eventually_eq_zero_or_eventually_ne_zero; simp_all +decide [ eventually_nhdsWithin_iff ] ;
      cases' this with h h <;> simp_all +decide [ Metric.eventually_nhds_iff ];
      · obtain ⟨ ε, ε_pos, hε ⟩ := h; have := h_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero ( show IsPreconnected ( Metric.ball 0 R ) from convex_ball _ _ |> Convex.isPreconnected ) ( show u₀ ∈ Metric.ball 0 R from by simpa using hu₀ ) ( Filter.eventually_of_mem ( Metric.ball_mem_nhds _ ε_pos ) hε ) ; simp_all +decide [ Set.EqOn ] ;
      · exact ⟨ h.choose, h.choose_spec.1, fun y hy hy' => Classical.not_not.1 fun hy'' => h.choose_spec.2 hy hy'' hy' ⟩
    use u₁, by
      simpa using hu₁, hne, h_isolated;
  -- Since $Z₀$ is a subset of the compact set $closedBall 0 ρ$, it is also compact.
  have h_compact : IsCompact {u : ℂ | ‖u‖ ≤ ρ ∧ f (z₀, u) = 0} := by
    refine' ( Metric.isCompact_iff_isClosed_bounded.mpr _ );
    refine' ⟨ _, _ ⟩;
    · have h_cont : ContinuousOn (fun u => f (z₀, u)) (Metric.closedBall 0 ρ) := by
        exact ContinuousOn.comp hf.continuousOn ( continuousOn_const.prodMk continuousOn_id ) fun u hu => hball <| Metric.mem_closedBall.mpr <| le_trans ( Metric.mem_closedBall.mp hu ) hρR.le;
      have h_closed : IsClosed {u : ℂ | u ∈ Metric.closedBall 0 ρ ∧ f (z₀, u) = 0} := by
        exact h_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton;
      simpa only [ mem_closedBall_zero_iff ] using h_closed;
    · exact isBounded_iff_forall_norm_le.mpr ⟨ ρ, fun u hu => hu.1 ⟩;
  have h_discrete : DiscreteTopology {u : ℂ | ‖u‖ ≤ ρ ∧ f (z₀, u) = 0} := by
    refine' discreteTopology_iff_isOpen_singleton.mpr _;
    intro a
    obtain ⟨v, hv₁, hv₂, hv₃⟩ := h_id a.val (by
    exact mem_ball_zero_iff.mpr ( lt_of_le_of_lt a.2.1 hρR )) a.property.right
    have h_singleton_open : ∀ᶠ u in nhds a.val, f (z₀, u) = 0 → u = a.val := by
      exact hv₃;
    rw [ Metric.isOpen_iff ];
    simp +zetaDelta at *;
    rcases Metric.mem_nhds_iff.mp h_singleton_open with ⟨ ε, εpos, hε ⟩ ; use ε; aesop;
  convert h_compact.finite;
  simp +decide [ isDiscrete_iff_discreteTopology ];
  exact Or.inl h_discrete

/-
The one–variable removable–singularity extension of the slice `u ↦ g (z₀, u)`.
Assuming `f (z₀, ·)` is nonzero on the circle `|u| = r`, the slice is bounded and holomorphic
off the finitely many zeros of `f (z₀, ·)`, hence extends to a function `H` holomorphic on a
slightly larger disc `ball 0 R` (`r < R`), agreeing with `g (z₀, ·)` wherever `f (z₀, ·) ≠ 0`
inside the closed disc of radius `r`.
-/
lemma slice_extension
    {r ε : ℝ} (hr : 0 < r)
    {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hsub : {p : ℂ × ℂ | ‖p.1‖ ≤ ε ∧ ‖p.2‖ ≤ r} ⊆ Ω)
    {f g : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω)
    (hg : DifferentiableOn ℂ g (Ω \ {p | f p = 0}))
    (M : ℝ) (hgb : ∀ p ∈ Ω \ {p | f p = 0}, ‖g p‖ ≤ M)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ ε)
    (hcirc : ∀ u : ℂ, ‖u‖ = r → f (z₀, u) ≠ 0) :
    ∃ (H : ℂ → ℂ) (R : ℝ), r < R ∧ DifferentiableOn ℂ H (Metric.ball 0 R) ∧
      (∀ u : ℂ, ‖u‖ ≤ r → f (z₀, u) ≠ 0 → H u = g (z₀, u)) := by
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ > r, Metric.closedBall 0 R₁ ⊆ {u : ℂ | (z₀, u) ∈ Ω} := by
    obtain ⟨ δ, hδ_pos, hδ ⟩ : ∃ δ > 0, Metric.thickening δ (Metric.closedBall 0 r) ⊆ {u : ℂ | (z₀, u) ∈ Ω} := by
      apply_rules [ IsCompact.exists_thickening_subset_open ];
      · exact ProperSpace.isCompact_closedBall _ _;
      · exact hΩ.preimage ( continuous_const.prodMk continuous_id' );
      · exact fun u hu => hsub ⟨ hz₀, by simpa using hu ⟩;
    refine' ⟨ r + δ / 2, by linarith, fun u hu => hδ _ ⟩;
    rw [ Metric.mem_thickening_iff ];
    refine' ⟨ u * ( r / ( r + δ / 2 ) ), _, _ ⟩ <;> norm_num [ abs_of_nonneg, hr.le, hδ_pos.le ];
    · norm_cast ; norm_num;
      rw [ abs_of_nonneg ( by positivity ), mul_div, div_le_iff₀ ] <;> nlinarith [ norm_nonneg u, show ‖u‖ ≤ r + δ / 2 from by simpa using hu ];
    · rw [ dist_eq_norm ];
      rw [ show u - u * ( r / ( r + δ / 2 ) ) = u * ( 1 - r / ( r + δ / 2 ) ) by ring, norm_mul ];
      norm_cast;
      rw [ Real.norm_of_nonneg ( sub_nonneg.2 <| div_le_one_of_le₀ ( by linarith ) <| by linarith ) ] ; nlinarith [ div_mul_cancel₀ r ( by linarith : ( r + δ / 2 ) ≠ 0 ), show ‖u‖ ≤ r + δ / 2 from by simpa using hu ];
  obtain ⟨R, hR⟩ : ∃ R : ℝ, r < R ∧ R ≤ (r + R₁) / 2 ∧ ∀ u : ℂ, f (z₀, u) = 0 → ‖u‖ < R → ‖u‖ ≤ r := by
    by_cases h_empty : {u : ℂ | ‖u‖ ≤ (r + R₁) / 2 ∧ f (z₀, u) = 0 ∧ r < ‖u‖}.Nonempty;
    · obtain ⟨u₀, hu₀⟩ : ∃ u₀ ∈ {u : ℂ | ‖u‖ ≤ (r + R₁) / 2 ∧ f (z₀, u) = 0 ∧ r < ‖u‖}, ∀ u ∈ {u : ℂ | ‖u‖ ≤ (r + R₁) / 2 ∧ f (z₀, u) = 0 ∧ r < ‖u‖}, ‖u₀‖ ≤ ‖u‖ := by
        apply_rules [ Set.exists_min_image ];
        have := slice_zeros_finite hf ( show ( r + R₁ ) / 2 < R₁ by linarith ) ( show Metric.closedBall 0 R₁ ⊆ { u : ℂ | ( z₀, u ) ∈ Ω } from hR₁.2 ) ( show ‖ ( r : ℂ )‖ < R₁ by simpa [ abs_of_pos hr ] using by linarith ) ( show f ( z₀, ( r : ℂ ) ) ≠ 0 from hcirc _ <| by simp +decide [ abs_of_pos hr ] );
        exact this.subset fun x hx => ⟨ hx.1, hx.2.1 ⟩;
      grind;
    · exact ⟨ ( r + R₁ ) / 2, by linarith, le_rfl, fun u hu₁ hu₂ => not_lt.1 fun hu₃ => h_empty ⟨ u, ⟨ by linarith, hu₁, hu₃ ⟩ ⟩ ⟩;
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 R) ∧ ∀ u ∈ Metric.ball 0 R, f (z₀, u) ≠ 0 → H u = g (z₀, u) := by
    obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S.Finite ∧ S = {u ∈ Metric.ball 0 R | f (z₀, u) = 0} := by
      refine' ⟨ _, _, rfl ⟩;
      refine' Set.Finite.subset ( slice_zeros_finite hf ( show ( r + ( r + R₁ ) / 2 ) / 2 < R₁ by linarith ) ( fun u hu => hR₁.2 <| by simpa using hu ) ( show ‖ ( r : ℂ )‖ < R₁ by simpa [ abs_of_pos hr ] using by linarith ) ( hcirc _ <| by simp +decide [ abs_of_pos hr ] ) ) _;
      exact fun u hu => ⟨ by linarith [ hR.2.2 u hu.2 ( by simpa using hu.1 ), norm_nonneg u ], hu.2 ⟩;
    have := removable_extension_finite ( Metric.isOpen_ball ) hS.1 ( show DifferentiableOn ℂ ( fun u => g ( z₀, u ) ) ( Metric.ball 0 R \ S ) from ?_ ) M ?_;
    · exact ⟨ this.choose, this.choose_spec.1, fun u hu hu' => this.choose_spec.2 ⟨ hu, by aesop ⟩ ⟩;
    · refine' hg.comp ( differentiableOn_const _ |> DifferentiableOn.prodMk <| differentiableOn_id ) _;
      simp_all +decide [ Set.subset_def, MapsTo ];
      exact fun u hu₁ hu₂ => hR₁.2 u ( by linarith );
    · simp_all +decide [ Set.subset_def ];
      exact fun u hu hu' => hgb _ _ ( hR₁.2 _ ( by linarith ) ) hu';
  exact ⟨ H, R, hR.1, hH.1, fun u hu hu' => hH.2 u ( by simpa using hu.trans_lt hR.1 ) hu' ⟩

/-
The Cauchy-integral extension agrees with `g` off the vanishing set.
-/
lemma Gfun_eq_g
    {r ε : ℝ} (hr : 0 < r)
    {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hsub : {p : ℂ × ℂ | ‖p.1‖ ≤ ε ∧ ‖p.2‖ ≤ r} ⊆ Ω)
    {f g : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω)
    (hg : DifferentiableOn ℂ g (Ω \ {p | f p = 0}))
    (M : ℝ) (hgb : ∀ p ∈ Ω \ {p | f p = 0}, ‖g p‖ ≤ M)
    (hcirc : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ u : ℂ, ‖u‖ = r → f (z, u) ≠ 0) :
    ∀ p ∈ ({p : ℂ × ℂ | ‖p.1‖ < ε ∧ ‖p.2‖ < r} \ {p | f p = 0}), Gfun r g p = g p := by
  intro p hp; unfold Gfun; simp_all +decide ;
  -- By the slice extension lemma, there exists a function $H$ such that $H$ is holomorphic on a slightly larger disc and agrees with $g(p.1, u)$ where $f(p.1, u) \neq 0$.
  obtain ⟨H, R, hR, hH⟩ : ∃ (H : ℂ → ℂ) (R : ℝ), r < R ∧ DifferentiableOn ℂ H (Metric.ball 0 R) ∧ (∀ u : ℂ, ‖u‖ ≤ r → f (p.1, u) ≠ 0 → H u = g (p.1, u)) := by
    apply slice_extension hr hΩ hsub hf hg M (fun p hp => hgb p.1 p.2 hp.1 hp.2) (by
    linarith) (by
    exact hcirc p.1 ( le_of_lt hp.1.1 ));
  -- By the Cauchy integral formula, we have
  have h_cauchy : (∮ u in C(0, r), (u - p.2)⁻¹ * H u) = (2 * Real.pi * Complex.I) * H p.2 := by
    have := @Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable;
    convert @this ℂ _ _ _ r 0 p.2 H ∅ ?_ ?_ ?_ ?_ using 1 <;> norm_num;
    · linarith;
    · exact hH.1.continuousOn.mono ( Metric.closedBall_subset_ball <| by linarith );
    · exact fun x hx => hH.1.differentiableAt ( IsOpen.mem_nhds ( Metric.isOpen_ball ) <| by simpa using hx.trans_le hR.le );
  -- Since $H(u) = g(p.1, u)$ for $u$ on the circle $|u| = r$, we can replace $H(u)$ with $g(p.1, u)$ in the integral.
  have h_integral_eq : (∮ u in C(0, r), (u - p.2)⁻¹ * g (p.1, u)) = (∮ u in C(0, r), (u - p.2)⁻¹ * H u) := by
    refine' intervalIntegral.integral_congr fun u hu => _;
    simp_all +decide [ circleMap ];
    exact Or.inl <| Or.inl <| Eq.symm <| hH.2 _ ( by simp [ abs_of_pos hr ] ) <| hcirc _ ( le_of_lt hp.1.1 ) _ <| by simp [ abs_of_pos hr ] ;
  simp_all +decide [ mul_assoc, mul_comm, mul_left_comm ];
  rw [ hH.2 p.2 ( by linarith ) ( by aesop ) ] ; ring ; norm_num

/-- Near a point `z₀` of the open `z`-disc, the whole circle `{‖u‖ = r}` sits inside `Ω \ {f=0}`.
This uses only that `f` is nonzero on the circle for every `‖z‖ ≤ ε` (hypothesis `hcirc`), so
no openness/compactness argument is needed. -/
lemma circle_near_mem
    {r ε : ℝ}
    {Ω : Set (ℂ × ℂ)}
    (hsub : {p : ℂ × ℂ | ‖p.1‖ ≤ ε ∧ ‖p.2‖ ≤ r} ⊆ Ω)
    {f : ℂ × ℂ → ℂ}
    (hcirc : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ u : ℂ, ‖u‖ = r → f (z, u) ≠ 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < ε) :
    ∃ η : ℝ, 0 < η ∧ ‖z₀‖ + η < ε ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ η → ∀ u : ℂ, ‖u‖ = r → (z, u) ∈ Ω \ {p | f p = 0} := by
  refine ⟨(ε - ‖z₀‖) / 2, by linarith, by linarith, ?_⟩
  intro z hz u hu
  have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
    have h := norm_add_le z₀ (z - z₀)
    simpa using h
  have hznorm : ‖z‖ ≤ ε := by linarith
  refine ⟨hsub ⟨hznorm, hu.le⟩, ?_⟩
  simpa using hcirc z hznorm u hu

/-
A uniform Cauchy estimate: near `z₀`, for every `u` on the circle the slice `z' ↦ g (z', u)`
is differentiable and its derivative is bounded by a single constant `L`, uniformly in `u`.
This replaces the (unavailable in several variables) continuity of the joint derivative.
-/
lemma slice_deriv_bdd
    {r ε : ℝ}
    {Ω : Set (ℂ × ℂ)}
    (hsub : {p : ℂ × ℂ | ‖p.1‖ ≤ ε ∧ ‖p.2‖ ≤ r} ⊆ Ω)
    {f g : ℂ × ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Ω \ {p | f p = 0}))
    (M : ℝ) (hgb : ∀ p ∈ Ω \ {p | f p = 0}, ‖g p‖ ≤ M)
    (hcirc : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ u : ℂ, ‖u‖ = r → f (z, u) ≠ 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < ε) :
    ∃ (η L : ℝ), 0 < η ∧ ‖z₀‖ + η < ε ∧ 0 ≤ L ∧
      ∀ z : ℂ, ‖z - z₀‖ < η → ∀ u : ℂ, ‖u‖ = r →
        DifferentiableAt ℂ (fun z' => g (z', u)) z ∧
        ‖deriv (fun z' => g (z', u)) z‖ ≤ L := by
  -- Apply `circle_near_mem` to obtain `η₀ > 0` with `‖z₀‖ + η₀ < ε` and the membership clause.
  obtain ⟨η₀, hη₀_pos, hη₀⟩ : ∃ η₀ > 0, ‖z₀‖ + η₀ < ε ∧ ∀ z : ℂ, ‖z - z₀‖ ≤ η₀ → ∀ u : ℂ, ‖u‖ = r → (z, u) ∈ Ω \ {p | f p = 0} := by
    apply circle_near_mem hsub hcirc hz₀;
  refine' ⟨ η₀ / 2, Max.max 0 ( M / ( η₀ / 2 ) ), _, _, _, _ ⟩ <;> try positivity;
  · linarith;
  · intro z hz u hu
    have hsl_diff : DifferentiableOn ℂ (fun z' => g (z', u)) (Metric.closedBall z (η₀ / 2)) := by
      refine' hg.comp _ _;
      · exact differentiableOn_id.prodMk ( differentiableOn_const _ );
      · intro z' hz';
        exact hη₀.2 z' ( by rw [ mem_closedBall_iff_norm ] at hz'; exact le_trans ( by simpa using norm_add_le ( z' - z ) ( z - z₀ ) ) ( by linarith ) ) u hu
    have hsl_bound : ∀ z' ∈ Metric.sphere z (η₀ / 2), ‖g (z', u)‖ ≤ M := by
      intros z' hz'
      have hz'_mem : ‖z' - z₀‖ ≤ η₀ := by
        have := norm_add_le ( z' - z ) ( z - z₀ ) ; simp_all +decide ; linarith;
      have hz'_in_Ω : (z', u) ∈ Ω \ {p | f p = 0} := by
        exact hη₀.2 z' hz'_mem u hu
      exact hgb (z', u) hz'_in_Ω
    have hsl_deriv_bound : ‖deriv (fun z' => g (z', u)) z‖ ≤ M / (η₀ / 2) := by
      convert Complex.norm_deriv_le_of_forall_mem_sphere_norm_le _ _ _ using 1;
      · linarith;
      · exact hsl_diff.mono ( by rw [ closure_ball z ( by positivity ) ] ) |> DifferentiableOn.diffContOnCl;
      · exact hsl_bound
    exact ⟨by
    exact hsl_diff.differentiableAt ( Metric.closedBall_mem_nhds _ <| half_pos hη₀_pos ), by
      exact le_trans hsl_deriv_bound ( le_max_right _ _ )⟩

/-
Differentiability of the Cauchy-integrand `q ↦ (a - q.2)⁻¹ · g (q.1, a) · (a·I)` at a point,
for `a` on the circle (so the denominator is nonzero) and the slice differentiable.
-/
lemma kernel_diffAt {a : ℂ} {g : ℂ × ℂ → ℂ} {p' : ℂ × ℂ}
    (hslice : DifferentiableAt ℂ (fun z' => g (z', a)) p'.1)
    (hden : a - p'.2 ≠ 0) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => (a - q.2)⁻¹ • g (q.1, a) * (a * Complex.I)) p' := by
  refine' DifferentiableAt.mul _ _;
  · exact DifferentiableAt.smul ( DifferentiableAt.inv ( differentiableAt_const _ |> DifferentiableAt.sub <| differentiableAt_snd ) hden ) ( hslice.comp p' <| differentiableAt_fst );
  · exact differentiableAt_const _

/-
A norm bound for the `fderiv` of the Cauchy-integrand, in terms of a bound `L` on the slice
derivative, a bound `M` on `g`, and a lower bound `d` on the denominator.
-/
lemma kernel_fderiv_bound {a : ℂ} {g : ℂ × ℂ → ℂ} {p' : ℂ × ℂ} {L M d : ℝ}
    (hslice : DifferentiableAt ℂ (fun z' => g (z', a)) p'.1)
    (hsliceb : ‖deriv (fun z' => g (z', a)) p'.1‖ ≤ L)
    (hgM : ‖g (p'.1, a)‖ ≤ M) (h0L : 0 ≤ L) (h0M : 0 ≤ M)
    (hd : 0 < d) (hden : d ≤ ‖a - p'.2‖) :
    ‖fderiv ℂ (fun q : ℂ × ℂ => (a - q.2)⁻¹ • g (q.1, a) * (a * Complex.I)) p'‖
      ≤ ‖a‖ * (L / d + M / d ^ 2) := by
  have h_deriv : ‖fderiv ℂ (fun q : ℂ × ℂ => (a - q.2)⁻¹ * g (q.1, a)) p'‖ ≤ L / d + M / d ^ 2 := by
    have h_deriv : ‖fderiv ℂ (fun q : ℂ × ℂ => (a - q.2)⁻¹) p'‖ ≤ 1 / d ^ 2 := by
      have h_deriv : ‖fderiv ℂ (fun q : ℂ => (a - q)⁻¹) p'.2‖ ≤ 1 / d ^ 2 := by
        have h_deriv : deriv (fun q : ℂ => (a - q)⁻¹) p'.2 = (a - p'.2)⁻¹ ^ 2 := by
          convert HasDerivAt.deriv ( HasDerivAt.inv ( hasDerivAt_id p'.2 |> HasDerivAt.const_sub a ) ( show ( a - p'.2 ) ≠ 0 from sub_ne_zero_of_ne <| by rintro rfl; norm_num at hden; linarith ) ) using 1 ; norm_num;
        rw [ show fderiv ℂ ( fun q => ( a - q ) ⁻¹ ) p'.2 = ( deriv ( fun q => ( a - q ) ⁻¹ ) p'.2 ) • 1 from ?_ ];
        · simp_all +decide [ norm_smul ];
          gcongr;
        · ext; simp [h_deriv];
      have h_deriv : ‖fderiv ℂ (fun q : ℂ × ℂ => (a - q.2)⁻¹) p'‖ ≤ ‖fderiv ℂ (fun q : ℂ => (a - q)⁻¹) p'.2‖ := by
        have h_comp : fderiv ℂ (fun q : ℂ × ℂ => (a - q.2)⁻¹) p' = (fderiv ℂ (fun q : ℂ => (a - q)⁻¹) p'.2) ∘L (ContinuousLinearMap.snd ℂ ℂ ℂ) := by
          convert fderiv_comp p' ( show DifferentiableAt ℂ ( fun q => ( a - q ) ⁻¹ ) p'.2 from ?_ ) ( show DifferentiableAt ℂ ( fun q => q.2 ) p' from ?_ ) using 1;
          · rw [ fderiv_snd ];
          · exact DifferentiableAt.inv ( differentiableAt_id.const_sub _ ) ( sub_ne_zero_of_ne <| by rintro rfl; norm_num at hden; linarith );
          · exact differentiableAt_snd
        rw [h_comp];
        refine' ContinuousLinearMap.opNorm_le_bound _ _ _;
        · positivity;
        · exact fun x => by simpa using ContinuousLinearMap.le_opNorm ( fderiv ℂ ( fun q => ( a - q ) ⁻¹ ) p'.2 ) x.2 |> le_trans <| mul_le_mul_of_nonneg_left ( le_max_right _ _ ) <| norm_nonneg _;
      linarith;
    have h_deriv : ‖fderiv ℂ (fun q : ℂ × ℂ => g (q.1, a)) p'‖ ≤ L := by
      have h_deriv : ‖fderiv ℂ (fun q : ℂ × ℂ => g (q.1, a)) p'‖ ≤ ‖deriv (fun z' => g (z', a)) p'.1‖ := by
        have h_comp : fderiv ℂ (fun q : ℂ × ℂ => g (q.1, a)) p' = (fderiv ℂ (fun z' => g (z', a)) p'.1).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) := by
          exact HasFDerivAt.fderiv ( by exact HasFDerivAt.comp p' ( hslice.hasFDerivAt ) ( hasFDerivAt_fst ) )
        rw [ h_comp ];
        refine' ContinuousLinearMap.opNorm_le_bound _ _ _ <;> norm_num;
        exact fun x y => by rw [ mul_comm ] ; exact mul_le_mul_of_nonneg_left ( le_max_left _ _ ) ( norm_nonneg _ ) ;
      exact le_trans h_deriv hsliceb;
    convert norm_add_le ( ( a - p'.2 ) ⁻¹ • fderiv ℂ ( fun q : ℂ × ℂ => g ( q.1, a ) ) p' ) ( g ( p'.1, a ) • fderiv ℂ ( fun q : ℂ × ℂ => ( a - q.2 ) ⁻¹ ) p' ) |> le_trans <| ?_ using 1;
    · erw [ fderiv_mul ];
      · exact DifferentiableAt.inv ( differentiableAt_const _ |> DifferentiableAt.sub <| differentiableAt_snd ) <| sub_ne_zero_of_ne <| by rintro rfl; norm_num at hden; linarith;
      · exact hslice.comp p' ( differentiableAt_fst );
    · simp_all +decide [ norm_smul, div_eq_mul_inv ];
      exact add_le_add ( by rw [ mul_comm ] ; gcongr ) ( by gcongr );
  have h_deriv : ‖fderiv ℂ (fun q : ℂ × ℂ => (a - q.2)⁻¹ * g (q.1, a) * (a * Complex.I)) p'‖ ≤ ‖a * Complex.I‖ * ‖fderiv ℂ (fun q : ℂ × ℂ => (a - q.2)⁻¹ * g (q.1, a)) p'‖ := by
    convert ContinuousLinearMap.opNorm_smul_le ( a * Complex.I ) ( fderiv ℂ ( fun q : ℂ × ℂ => ( a - q.2 ) ⁻¹ * g ( q.1, a ) ) p' ) using 1 ; ring;
    rw [ show ( fun q : ℂ × ℂ => a * ( a - q.2 ) ⁻¹ * g ( q.1, a ) * I ) = ( fun q : ℂ × ℂ => ( a * I ) * ( ( a - q.2 ) ⁻¹ * g ( q.1, a ) ) ) by ext; ring, fderiv_const_mul ];
    exact DifferentiableAt.mul ( DifferentiableAt.inv ( differentiableAt_const _ |> DifferentiableAt.sub <| differentiableAt_snd ) <| by intro H; rw [ H ] at hden; norm_num at hden; linarith ) ( hslice.comp p' <| differentiableAt_fst );
  simpa using h_deriv.trans ( mul_le_mul_of_nonneg_left ‹_› ( by positivity ) )

/-
Continuity of the Cauchy-integrand in the angle `θ`, for a point `q` whose circle slice lies
in `Ω \ {f=0}` and whose second coordinate is off the circle.
-/
lemma integrand_cont {r : ℝ} {Ω : Set (ℂ × ℂ)}
    {f g : ℂ × ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Ω \ {p | f p = 0}))
    {q : ℂ × ℂ}
    (hmem : ∀ θ : ℝ, (q.1, circleMap 0 r θ) ∈ Ω \ {p | f p = 0})
    (hden : ∀ θ : ℝ, circleMap 0 r θ - q.2 ≠ 0) :
    Continuous (fun θ : ℝ =>
      deriv (circleMap 0 r) θ • ((circleMap 0 r θ - q.2)⁻¹ • g (q.1, circleMap 0 r θ))) := by
  -- The function `θ ↦ g (q.1, circleMap 0 r θ)` is continuous: the set `U := Ω \ {p | f p = 0}` is open (`U = Ω ∩ f⁻¹' {0}ᶜ`, use `ContinuousOn.isOpen_inter_preimage hf.continuousOn hΩ isOpen_compl_singleton`); `g` is `ContinuousOn U` (`hg.continuousOn`); the map `θ ↦ (q.1, circleMap 0 r θ)` is continuous and maps into `U` by `hmem`; conclude by `ContinuousOn.comp_continuous hg.continuousOn (by continuity / continuous_const.prodMk continuous_circleMap) hmem`.
  have h_cont_g : Continuous (fun θ => g (q.1, circleMap 0 r θ)) := by
    refine' hg.continuousOn.comp_continuous _ _;
    · fun_prop;
    · assumption;
  simp_all +decide [ circleMap ];
  exact Continuous.mul ( Continuous.mul ( continuous_const.mul ( Complex.continuous_exp.comp ( by continuity ) ) ) continuous_const ) ( Continuous.mul ( Continuous.inv₀ ( by continuity ) fun x => hden x ) h_cont_g )

/-
Continuity in the angle `θ` of the slice derivative `deriv (g(·, circleMap 0 r θ)) z₀`,
obtained from the Cauchy integral representation of the derivative plus parametric continuity of
integrals.
-/
lemma slice_deriv_param_cont {r ε : ℝ} (hr : 0 < r)
    {Ω : Set (ℂ × ℂ)}
    (hsub : {p : ℂ × ℂ | ‖p.1‖ ≤ ε ∧ ‖p.2‖ ≤ r} ⊆ Ω)
    {f g : ℂ × ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Ω \ {p | f p = 0}))
    (hcirc : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ u : ℂ, ‖u‖ = r → f (z, u) ≠ 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < ε) :
    Continuous (fun θ : ℝ => deriv (fun z => g (z, circleMap 0 r θ)) z₀) := by
  -- Step 1 (Cauchy representation, for each θ). Fix θ and set `a := circleMap 0 r θ` (so `‖a‖ = r` by `norm_circleMap_zero`, `hr.le`).
  have h_cauchy_rep : ∀ θ : ℝ, deriv (fun z => g (z, circleMap 0 r θ)) z₀ = ((2 * Real.pi : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(z₀, (ε - ‖z₀‖) / 2), ((ζ - z₀) ^ 2)⁻¹ • g (ζ, circleMap 0 r θ) := by
    intro θ; have := @Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable;
    rw [ this ];
    any_goals exact { z : ℂ | ‖z‖ < ε };
    · exact isOpen_lt continuous_norm continuous_const;
    · intro z hz;
      exact lt_of_le_of_lt ( norm_le_of_mem_closedBall hz ) ( by linarith [ norm_nonneg z₀ ] );
    · refine' hg.comp ( differentiableOn_id.prodMk ( differentiableOn_const _ ) ) fun z hz => _;
      exact ⟨ hsub ⟨ by simpa using hz.out.le, by simp [ abs_of_pos hr ] ⟩, hcirc z hz.out.le _ ( by simp [ abs_of_pos hr ] ) ⟩;
    · exact Metric.mem_ball_self ( half_pos ( sub_pos.mpr hz₀ ) );
  simp_all +decide [ circleIntegral ];
  -- The integrand is continuous in both variables, so the integral is continuous.
  have h_integrand_cont : Continuous (fun p : ℝ × ℝ => circleMap 0 ((ε - ‖z₀‖) / 2) p.2 * I * ((circleMap 0 ((ε - ‖z₀‖) / 2) p.2 ^ 2)⁻¹ * g (circleMap z₀ ((ε - ‖z₀‖) / 2) p.2, circleMap 0 r p.1))) := by
    refine' Continuous.mul _ _;
    · fun_prop;
    · refine' Continuous.mul _ _;
      · refine' Continuous.inv₀ _ _;
        · exact Continuous.pow ( by continuity ) _;
        · norm_num [ circleMap ];
          exact sub_ne_zero_of_ne ( mod_cast hz₀.ne' );
      · refine' hg.continuousOn.comp_continuous _ _;
        · fun_prop;
        · simp_all +decide [ circleMap ];
          intro a b; refine' ⟨ hsub _, hcirc _ _ _ _ ⟩ <;> norm_num [ Complex.norm_exp ];
          · refine' ⟨ _, _ ⟩;
            · refine' le_trans ( norm_add_le _ _ ) _ ; norm_num [ Complex.norm_exp ];
              norm_cast ; norm_num;
              linarith [ abs_of_pos ( sub_pos.mpr hz₀ ) ];
            · rw [ abs_of_pos hr ];
          · refine' le_trans ( norm_add_le _ _ ) _ ; norm_num [ Complex.norm_exp ];
            norm_cast ; norm_num;
            linarith [ abs_of_nonneg ( sub_nonneg.mpr hz₀.le ) ];
          · linarith;
  fun_prop

/-
Measurability (via continuity) of `θ ↦ F' p₀ θ`, the angle-dependence of the `fderiv` of the
Cauchy-integrand at the base point `(z₀, w₀)`.  This is the one place that needs the Cauchy
integral representation of the slice derivative together with parametric continuity of integrals
(Mathlib has no Hartogs theorem, so we cannot simply use joint analyticity of `g`).
-/
lemma Fprime_aestronglyMeasurable {r ε : ℝ} (hr : 0 < r)
    {Ω : Set (ℂ × ℂ)}
    (hsub : {p : ℂ × ℂ | ‖p.1‖ ≤ ε ∧ ‖p.2‖ ≤ r} ⊆ Ω)
    {f g : ℂ × ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Ω \ {p | f p = 0}))
    (hcirc : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ u : ℂ, ‖u‖ = r → f (z, u) ≠ 0)
    {z₀ w₀ : ℂ} (hz₀ : ‖z₀‖ < ε) (hw₀ : ‖w₀‖ < r) :
    MeasureTheory.AEStronglyMeasurable
      (fun θ : ℝ => fderiv ℂ (fun q' : ℂ × ℂ =>
        deriv (circleMap 0 r) θ • ((circleMap 0 r θ - q'.2)⁻¹ • g (q'.1, circleMap 0 r θ))) (z₀, w₀))
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
  refine' ContinuousOn.aestronglyMeasurable _ _;
  · -- Let's simplify the expression for the derivative.
    have h_deriv_simplified : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), fderiv ℂ (fun q' => deriv (circleMap 0 r) θ • (circleMap 0 r θ - q'.2)⁻¹ • g (q'.1, circleMap 0 r θ)) (z₀, w₀) = (deriv (circleMap 0 r) θ) • ( (circleMap 0 r θ - w₀)⁻¹ • (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (fun z => g (z, circleMap 0 r θ)) z₀)).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) + g (z₀, circleMap 0 r θ) • (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((circleMap 0 r θ - w₀)⁻¹ ^ 2)).comp (ContinuousLinearMap.snd ℂ ℂ ℂ) ) := by
      intro θ hθ
      have h_mem : (z₀, circleMap 0 r θ) ∈ Ω \ {p | f p = 0} := by
        exact ⟨ hsub ⟨ by simpa using hz₀.le, by simp [ abs_of_pos hr ] ⟩, hcirc _ ( by simpa using hz₀.le ) _ ( by simp [ abs_of_pos hr ] ) ⟩
      have h_denom : circleMap 0 r θ - w₀ ≠ 0 := by
        exact sub_ne_zero_of_ne <| ne_of_apply_ne Norm.norm <| by norm_num [ abs_of_pos hr ] ; linarith;
      have h_diff : DifferentiableAt ℂ (fun z => g (z, circleMap 0 r θ)) z₀ := by
        have h_diff : DifferentiableOn ℂ (fun z => g (z, circleMap 0 r θ)) (Metric.ball z₀ (ε - ‖z₀‖)) := by
          refine' hg.comp ( differentiableOn_id.prodMk ( differentiableOn_const _ ) ) fun z hz => _;
          refine' ⟨ hsub ⟨ _, _ ⟩, hcirc _ _ _ _ ⟩ <;> norm_num [ circleMap ] at *;
          · linarith [ norm_sub_norm_le z z₀, dist_eq_norm z z₀ ];
          · rw [ abs_of_pos hr ];
          · linarith [ norm_sub_norm_le z z₀, dist_eq_norm z z₀ ];
          · linarith;
        exact h_diff.differentiableAt ( Metric.ball_mem_nhds _ ( sub_pos.mpr hz₀ ) )
      simp_all +decide;
      refine' HasFDerivAt.fderiv _;
      have h_deriv : HasFDerivAt (fun q' : ℂ × ℂ => (circleMap 0 r θ - q'.2)⁻¹ * g (q'.1, circleMap 0 r θ)) ((circleMap 0 r θ - w₀)⁻¹ • (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (fun z => g (z, circleMap 0 r θ)) z₀)).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) + g (z₀, circleMap 0 r θ) • (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((circleMap 0 r θ - w₀)⁻¹ ^ 2)).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)) (z₀, w₀) := by
        have h_deriv : HasFDerivAt (fun q' : ℂ × ℂ => (circleMap 0 r θ - q'.2)⁻¹) ((circleMap 0 r θ - w₀)⁻¹ ^ 2 • (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) 1).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)) (z₀, w₀) := by
          have h_deriv : HasDerivAt (fun q' : ℂ => (circleMap 0 r θ - q')⁻¹) ((circleMap 0 r θ - w₀)⁻¹ ^ 2) w₀ := by
            convert HasDerivAt.inv ( hasDerivAt_id w₀ |> HasDerivAt.const_sub _ ) h_denom using 1 ; norm_num;
          rw [ hasFDerivAt_iff_isLittleO_nhds_zero ];
          rw [ hasDerivAt_iff_isLittleO_nhds_zero ] at h_deriv;
          rw [ Asymptotics.isLittleO_iff ] at *;
          intro c hc; specialize h_deriv hc; rw [ Metric.eventually_nhds_iff ] at *; simp_all +decide [ Prod.norm_def ] ;
          obtain ⟨ ε, hε₁, hε₂ ⟩ := h_deriv; exact ⟨ ε, hε₁, fun a b ha hb => by simpa only [ mul_comm ] using le_trans ( hε₂ hb ) ( mul_le_mul_of_nonneg_left ( le_max_right _ _ ) hc.le ) ⟩ ;
        convert h_deriv.mul ( h_diff.hasFDerivAt.comp ( z₀, w₀ ) ( hasFDerivAt_fst ) ) using 1 ; ext ; norm_num ; ring;
        simp +decide [ ContinuousLinearMap.comp, ContinuousLinearMap.smulRight ];
      convert h_deriv.const_smul ( circleMap 0 r θ * I ) using 1 ; norm_num [ sq, mul_assoc, mul_comm, mul_left_comm ];
    rw [ continuousOn_congr fun θ hθ => h_deriv_simplified θ <| by constructor <;> cases Set.mem_uIoc.mp hθ <;> linarith [ Real.pi_pos ] ];
    refine' ContinuousOn.smul _ _;
    · exact Continuous.continuousOn ( by rw [ show deriv ( circleMap 0 r ) = _ from funext fun x => deriv_circleMap _ _ _ ] ; continuity );
    · refine' ContinuousOn.add _ _;
      · refine' ContinuousOn.smul _ _;
        · refine' ContinuousOn.inv₀ _ _;
          · exact Continuous.continuousOn ( by continuity );
          · intro x hx; rw [ Ne.eq_def, sub_eq_zero ] ; intro H; have := congr_arg Complex.normSq H; norm_num [ Complex.normSq_eq_norm_sq, hr.le ] at this; nlinarith [ Real.pi_pos, abs_le.mp ( Complex.abs_re_le_norm w₀ ), abs_le.mp ( Complex.abs_im_le_norm w₀ ) ] ;
        · refine' Continuous.continuousOn _;
          refine' Continuous.comp ( show Continuous fun x : ℂ => ( ContinuousLinearMap.smulRight 1 x ).comp ( ContinuousLinearMap.fst ℂ ℂ ℂ ) from _ ) _;
          · fun_prop;
          · convert slice_deriv_param_cont hr hsub hg hcirc hz₀ using 1;
      · refine' ContinuousOn.smul _ _;
        · refine' ContinuousOn.comp hg.continuousOn _ _;
          · fun_prop;
          · intro θ hθ; simp_all +decide [ circleMap ] ;
            exact ⟨ hsub ⟨ by simpa using hz₀.le, by simp [ abs_of_pos hr ] ⟩, hcirc _ hz₀.le _ <| by simp [ abs_of_pos hr ] ⟩;
        · refine' Continuous.continuousOn _;
          refine' Continuous.comp ( show Continuous fun x : ℂ => ( ContinuousLinearMap.smulRight ( 1 : ℂ →L[ℂ] ℂ ) x ).comp ( ContinuousLinearMap.snd ℂ ℂ ℂ ) from _ ) _;
          · fun_prop;
          · refine' Continuous.pow _ _;
            refine' Continuous.inv₀ _ _;
            · exact Continuous.sub ( by continuity ) continuous_const;
            · intro x hx; rw [ sub_eq_zero ] at hx; replace hx := congr_arg Complex.normSq hx; norm_num [ Complex.normSq_eq_norm_sq, hr.le ] at hx; nlinarith [ norm_nonneg w₀ ] ;
  · exact measurableSet_Ioc

/-- The Cauchy-integral extension is holomorphic on the open polydisc. -/
lemma Gfun_differentiableOn
    {r ε : ℝ} (hr : 0 < r)
    {Ω : Set (ℂ × ℂ)}
    (hsub : {p : ℂ × ℂ | ‖p.1‖ ≤ ε ∧ ‖p.2‖ ≤ r} ⊆ Ω)
    {f g : ℂ × ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Ω \ {p | f p = 0}))
    (M : ℝ) (hgb : ∀ p ∈ Ω \ {p | f p = 0}, ‖g p‖ ≤ M)
    (hcirc : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ u : ℂ, ‖u‖ = r → f (z, u) ≠ 0) :
    DifferentiableOn ℂ (Gfun r g) {p : ℂ × ℂ | ‖p.1‖ < ε ∧ ‖p.2‖ < r} := by
  intro p₀ hp₀
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨hz₀, hw₀⟩ := hp₀
  -- The integrand of the circle integral.
  set F : (ℂ × ℂ) → ℝ → ℂ :=
    fun q θ => deriv (circleMap 0 r) θ • ((circleMap 0 r θ - q.2)⁻¹ • g (q.1, circleMap 0 r θ))
    with hFdef
  set F' : (ℂ × ℂ) → ℝ → (ℂ × ℂ →L[ℂ] ℂ) := fun q θ => fderiv ℂ (fun q' => F q' θ) q with hF'def
  -- `Gfun` is a constant multiple of the parametric integral of `F`.
  have hGeq : Gfun r g =
      fun q : ℂ × ℂ => (2 * (Real.pi : ℂ) * I)⁻¹ • ∫ θ in (0:ℝ)..(2 * Real.pi), F q θ := rfl
  rw [hGeq]
  refine DifferentiableAt.const_smul ?_ (2 * (Real.pi : ℂ) * I)⁻¹
  -- Local quantitative data.
  obtain ⟨η₁, L, hη₁pos, hη₁ε, hLnn, hslice⟩ := slice_deriv_bdd hsub hg M hgb hcirc hz₀
  obtain ⟨η₂, hη₂pos, hη₂ε, hmem⟩ := circle_near_mem hsub hcirc hz₀
  have hu0r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real]; exact abs_of_pos hr
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg _) (hgb _ (hmem p₀.1 (by simpa using hη₂pos.le) (r : ℂ) hu0r))
  set d : ℝ := (r - ‖p₀.2‖) / 2 with hd_def
  have hdpos : 0 < d := by rw [hd_def]; linarith
  set δ : ℝ := min (η₁ / 2) (min η₂ d) with hδ_def
  have hδpos : 0 < δ := lt_min (by linarith) (lt_min hη₂pos hdpos)
  -- Helpers valid throughout the small ball `Metric.ball p₀ δ`.
  have hnormcm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ => by
    rw [norm_circleMap_zero]; exact abs_of_pos hr
  have hball_snd : ∀ p : ℂ × ℂ, p ∈ Metric.ball p₀ δ → ‖p.2 - p₀.2‖ < δ := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    calc ‖p.2 - p₀.2‖ = ‖(p - p₀).2‖ := rfl
      _ ≤ ‖p - p₀‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      _ < δ := hp
  have hball_fst : ∀ p : ℂ × ℂ, p ∈ Metric.ball p₀ δ → ‖p.1 - p₀.1‖ < δ := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    calc ‖p.1 - p₀.1‖ = ‖(p - p₀).1‖ := rfl
      _ ≤ ‖p - p₀‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      _ < δ := hp
  have hden : ∀ p : ℂ × ℂ, p ∈ Metric.ball p₀ δ → ∀ θ : ℝ, d ≤ ‖circleMap 0 r θ - p.2‖ := by
    intro p hp θ
    have h2 := hball_snd p hp
    have hp2 : ‖p.2‖ < ‖p₀.2‖ + δ := by
      have := norm_add_le p₀.2 (p.2 - p₀.2); simp at this; linarith [this]
    have hδd : δ ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
    have hlow : r - ‖p.2‖ ≤ ‖circleMap 0 r θ - p.2‖ := by
      have := norm_sub_norm_le (circleMap 0 r θ) p.2
      rw [hnormcm θ] at this; linarith
    have : ‖p.2‖ < r - d := by rw [hd_def] at hδd ⊢; linarith
    linarith
  have hmem' : ∀ p : ℂ × ℂ, p ∈ Metric.ball p₀ δ → ∀ θ : ℝ,
      (p.1, circleMap 0 r θ) ∈ Ω \ {p | f p = 0} := by
    intro p hp θ
    have hf1 : ‖p.1 - p₀.1‖ ≤ η₂ :=
      le_trans (hball_fst p hp).le (le_trans (min_le_right _ _) (min_le_left _ _))
    exact hmem p.1 hf1 (circleMap 0 r θ) (hnormcm θ)
  have hslice' : ∀ p : ℂ × ℂ, p ∈ Metric.ball p₀ δ → ∀ θ : ℝ,
      DifferentiableAt ℂ (fun z' => g (z', circleMap 0 r θ)) p.1 ∧
      ‖deriv (fun z' => g (z', circleMap 0 r θ)) p.1‖ ≤ L := by
    intro p hp θ
    have hf1 : ‖p.1 - p₀.1‖ < η₁ :=
      lt_of_lt_of_le (hball_fst p hp) (le_trans (min_le_left _ _) (by linarith))
    exact hslice p.1 hf1 (circleMap 0 r θ) (hnormcm θ)
  -- The relation between `F` and the kernel of the `kernel_*` lemmas.
  have hFeq : ∀ θ : ℝ, (fun q' : ℂ × ℂ => F q' θ) =
      fun q' : ℂ × ℂ => (circleMap 0 r θ - q'.2)⁻¹ • g (q'.1, circleMap 0 r θ) *
        (circleMap 0 r θ * Complex.I) := by
    intro θ; funext q'; rw [hFdef]; simp only [deriv_circleMap, smul_eq_mul]; ring
  -- Differentiation under the integral sign.
  have hmain : HasFDerivAt (fun q => ∫ θ in (0:ℝ)..(2 * Real.pi), F q θ)
      (∫ θ in (0:ℝ)..(2 * Real.pi), F' p₀ θ) p₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => r * (L / d + M / d ^ 2)) (Metric.ball_mem_nhds p₀ hδpos) ?_ ?_ ?_ ?_ ?_ ?_
    · -- AE strong measurability of `F p` near `p₀`
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hδpos) ?_
      intro p hp
      exact (integrand_cont hg (hmem' p hp)
        (fun θ => sub_ne_zero_of_ne (by
          intro hcon
          have := hden p hp θ
          rw [hcon] at this; simp at this; linarith))).aestronglyMeasurable
    · -- `F p₀` interval integrable
      exact (integrand_cont hg (hmem' p₀ (Metric.mem_ball_self hδpos))
        (fun θ => sub_ne_zero_of_ne (by
          intro hcon
          have := hden p₀ (Metric.mem_ball_self hδpos) θ
          rw [hcon] at this; simp at this; linarith))).intervalIntegrable _ _
    · -- AE strong measurability of `F' p₀`
      exact Fprime_aestronglyMeasurable hr hsub hg hcirc hz₀ hw₀
    · -- the domination bound
      refine Filter.Eventually.of_forall ?_
      intro θ _ p hp
      have hkernel : F' p θ = fderiv ℂ (fun q' : ℂ × ℂ =>
          (circleMap 0 r θ - q'.2)⁻¹ • g (q'.1, circleMap 0 r θ) *
            (circleMap 0 r θ * Complex.I)) p := by
        rw [hF'def]; simp only [hFeq θ]
      rw [hkernel]
      have hb := kernel_fderiv_bound (a := circleMap 0 r θ) (g := g) (p' := p)
        (L := L) (M := M) (d := d)
        (hslice' p hp θ).1 (hslice' p hp θ).2
        (hgb _ (hmem' p hp θ)) hLnn hM0 hdpos (hden p hp θ)
      rw [hnormcm θ] at hb
      exact hb
    · -- `bound` interval integrable
      exact intervalIntegrable_const
    · -- `HasFDerivAt` of the integrand
      refine Filter.Eventually.of_forall ?_
      intro θ _ p hp
      have hdiff : DifferentiableAt ℂ (fun q' : ℂ × ℂ => F q' θ) p := by
        rw [hFeq θ]
        exact kernel_diffAt (a := circleMap 0 r θ) (g := g) (p' := p)
          (hslice' p hp θ).1
          (sub_ne_zero_of_ne (by
            intro hcon
            have := hden p hp θ
            rw [hcon] at this; simp at this; linarith))
      simpa [hF'def] using hdiff.hasFDerivAt
  exact hmain.differentiableAt

/-- **Riemann Extension Theorem (two complex variables).**

Let `f, g : ℂ × ℂ → ℂ` with `f, g` holomorphic on an open set `Ω` and on `Ω \ {f = 0}`
respectively, with `g` bounded there.  Assume `f` does not vanish on the distinguished circle
`|w| = r` for `|z| ≤ ε` (the situation reached after the standard reduction).  Then `g`
extends to a holomorphic function on the open polydisc `{|z| < ε, |w| < r}`. -/
theorem riemann_extension_two_var
    {r ε : ℝ} (hr : 0 < r)
    {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hsub : {p : ℂ × ℂ | ‖p.1‖ ≤ ε ∧ ‖p.2‖ ≤ r} ⊆ Ω)
    {f g : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω)
    (hg : DifferentiableOn ℂ g (Ω \ {p | f p = 0}))
    (M : ℝ) (hgb : ∀ p ∈ Ω \ {p | f p = 0}, ‖g p‖ ≤ M)
    (hcirc : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ u : ℂ, ‖u‖ = r → f (z, u) ≠ 0) :
    ∃ G : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ G {p : ℂ × ℂ | ‖p.1‖ < ε ∧ ‖p.2‖ < r} ∧
      ∀ p ∈ ({p : ℂ × ℂ | ‖p.1‖ < ε ∧ ‖p.2‖ < r} \ {p | f p = 0}), G p = g p :=
  ⟨Gfun r g,
   Gfun_differentiableOn hr hsub hg M hgb hcirc,
   Gfun_eq_g hr hΩ hsub hf hg M hgb hcirc⟩

end