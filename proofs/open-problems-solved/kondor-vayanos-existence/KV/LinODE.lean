import KV.ExistX1

/-!
# Global solutions of a plane equation that is Lipschitz with a constant depending on time

`ode_global` asks for a bounded right side. For a linear equation this is reached by a clamp on the
state, which Grönwall's bound shows to be inactive.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace KV

/-- Clamp to `[-M, M]`. -/
noncomputable def cl (M x : ℝ) : ℝ := max (-M) (min M x)

lemma cl_lip (M x y : ℝ) : |cl M x - cl M y| ≤ |x - y| := by
  unfold cl
  have h1 := abs_max_sub_max_le_max (-M) (min M x) (-M) (min M y)
  have h2 := abs_min_sub_min_le_max M x M y
  rw [sub_self, abs_zero] at h1 h2
  exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))

lemma cl_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |cl M x| ≤ M := by
  unfold cl
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma cl_eq {M x : ℝ} (h : |x| ≤ M) : cl M x = x := by
  rw [abs_le] at h
  unfold cl
  rw [min_eq_right h.2, max_eq_right h.1]

lemma cl_abs_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |cl M x| ≤ |x| := by
  have := cl_lip M x 0
  rwa [cl_eq (x := 0) (by simpa using hM), sub_zero, sub_zero] at this

lemma continuous_cl (M : ℝ) : Continuous (cl M) := by unfold cl; fun_prop

/-- Clamp of both coordinates. -/
noncomputable def cl2 (M : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (cl M x.1, cl M x.2)

lemma cl2_lip (M : ℝ) : LipschitzWith 1 (cl2 M) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
  exact max_le_max (cl_lip M _ _) (cl_lip M _ _)

lemma cl2_norm {M : ℝ} (hM : 0 ≤ M) (x : ℝ × ℝ) : ‖cl2 M x‖ ≤ M := by
  rw [Prod.norm_def]; exact max_le (cl_abs hM _) (cl_abs hM _)

lemma cl2_norm_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ × ℝ) : ‖cl2 M x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def, Prod.norm_def]; exact max_le_max (cl_abs_le hM _) (cl_abs_le hM _)

lemma cl2_eq {M : ℝ} {x : ℝ × ℝ} (h : ‖x‖ ≤ M) : cl2 M x = x := by
  rw [Prod.norm_def] at h
  exact Prod.ext (cl_eq ((le_max_left _ _).trans h)) (cl_eq ((le_max_right _ _).trans h))

lemma norm_le_of_lip {f : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (h : LipschitzWith K f) {g : ℝ}
    (hg : ‖f 0‖ ≤ g) (x : ℝ × ℝ) : ‖f x‖ ≤ K * ‖x‖ + g := by
  have h1 := h.dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right] at h1
  calc ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 hg

/-- The solution on one window. -/
lemma ode_window {f : ℝ → ℝ × ℝ → ℝ × ℝ} (hc : ∀ x, Continuous fun t => f t x)
    {N : ℝ} (hn : 0 < N) {K : ℝ≥0} (hK : ∀ t, |t| ≤ N → LipschitzWith K (f t)) (x₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, x 0 = x₀ ∧ ∀ t ∈ Ioo (-N) N, HasDerivAt x (f t (x t)) t := by
  obtain ⟨g, hg⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
    (hc 0).continuousOn
  have hτ : ∀ t, |cl N t| ≤ N := cl_abs hn.le
  have hg' : ∀ t, ‖f (cl N t) 0‖ ≤ g := fun t => hg _ (abs_le.mp (hτ t))
  have hg0 : 0 ≤ g := (norm_nonneg _).trans (hg' 0)
  have hKt : ∀ t, LipschitzWith K (f (cl N t)) := fun t => hK _ (hτ t)
  have hmono := gronwallBound_mono (norm_nonneg x₀) hg0 (NNReal.coe_nonneg K)
  obtain ⟨B, hB⟩ : ∃ B, B = gronwallBound ‖x₀‖ K g N := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have := hmono hn.le
    rw [gronwallBound_x0, ← hB] at this
    exact (norm_nonneg _).trans this
  have hbd : ∀ t y, ‖f (cl N t) (cl2 B y)‖ ≤ K * ‖y‖ + g := fun t y =>
    (norm_le_of_lip (hKt t) (hg' t) _).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (cl2_norm_le hB0 y) K.2) g)
  have hbB : ∀ t y, ‖f (cl N t) (cl2 B y)‖ ≤ K * B + g := fun t y =>
    (norm_le_of_lip (hKt t) (hg' t) _).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (cl2_norm hB0 y) K.2) g)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ × ℝ → ℝ × ℝ, ∀ t y, F t y = f (cl N t) (cl2 B y) :=
    ⟨fun t y => f (cl N t) (cl2 B y), fun _ _ => rfl⟩
  have hFL : ∀ t, LipschitzWith (K * 1) (F t) := fun t => by
    have : F t = f (cl N t) ∘ cl2 B := funext (hF t)
    rw [this]; exact (hKt t).comp (cl2_lip B)
  have hFc : ∀ y, Continuous fun t => F t y := fun y => by
    simp only [hF]; exact (hc (cl2 B y)).comp (continuous_cl N)
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = K * B + g :=
    ⟨⟨_, add_nonneg (mul_nonneg K.2 hB0) hg0⟩, rfl⟩
  obtain ⟨x, hx0, hx⟩ := ode_global hFL hFc (fun t y => by rw [hF, hC]; exact hbB t y) 0 x₀
  have hFb : ∀ t y, ‖F t y‖ ≤ K * ‖y‖ + g := fun t y => by rw [hF]; exact hbd t y
  have hr : ∀ t ∈ Icc 0 N, ‖x t‖ ≤ B := by
    intro t ht
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (δ := ‖x₀‖) (K := K) (ε := g)
      (a := 0) (b := N) (fun s _ => (hx s).continuousAt.continuousWithinAt)
      (fun s _ => (hx s).hasDerivWithinAt) (by rw [hx0]) (fun s _ => hFb s _) t ht
    rw [sub_zero] at this
    exact hB ▸ this.trans (hmono ht.2)
  have hl : ∀ t ∈ Icc 0 N, ‖x (-t)‖ ≤ B := by
    intro t ht
    have hd : ∀ s, HasDerivAt (fun s => x (-s)) (-(F (-s) (x (-s)))) s := by
      intro s
      have h2 := (hx (-s)).scomp s (hasDerivAt_neg s)
      rw [neg_one_smul] at h2
      exact h2
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => x (-s))
      (δ := ‖x₀‖) (K := K) (ε := g)
      (a := 0) (b := N) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) (by simp [hx0])
      (fun s _ => by rw [norm_neg]; exact hFb _ _) t ht
    rw [sub_zero] at this
    exact hB ▸ this.trans (hmono ht.2)
  refine ⟨x, hx0, fun t ht => ?_⟩
  have h2 : ‖x t‖ ≤ B := by
    rcases le_total 0 t with h | h
    · exact hr t ⟨h, ht.2.le⟩
    · simpa using hl (-t) ⟨by linarith, by linarith [ht.1]⟩
  have h3 := hx t
  rwa [hF, cl_eq (abs_le.mpr ⟨ht.1.le, ht.2.le⟩), cl2_eq h2] at h3

theorem ode_global_lin {f : ℝ → ℝ × ℝ → ℝ × ℝ} (hc : ∀ x, Continuous fun t => f t x)
    (hL : ∀ n : ℕ, ∃ K : ℝ≥0, ∀ t : ℝ, |t| ≤ (n : ℝ) → LipschitzWith K (f t)) (x₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, x 0 = x₀ ∧ ∀ t, HasDerivAt x (f t (x t)) t := by
  have h1 : ∀ n : ℕ, ∃ x : ℝ → ℝ × ℝ, x 0 = x₀ ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) (n + 1), HasDerivAt x (f t (x t)) t := by
    intro n
    obtain ⟨K, hK⟩ := hL (n + 1)
    exact ode_window hc (by positivity) (fun t ht => hK t (by push_cast; exact ht)) x₀
  choose x hx0 hx using h1
  have h2 : ∀ (m n : ℕ) (t : ℝ), |t| < m + 1 → |t| < n + 1 → x m t = x n t := by
    intro m n t hm hn
    set T := |t| with hT
    obtain ⟨K, hK⟩ := hL (m + 1)
    have hKt : ∀ s, LipschitzWith K (f (cl T s)) := fun s => hK _
      ((cl_abs (abs_nonneg t) s).trans (by push_cast; exact hm.le))
    have hs : ∀ k : ℕ, T < k + 1 → ∀ s, |s| ≤ T → HasDerivAt (x k) (f (cl T s) (x k s)) s := by
      intro k hk s hs
      rw [cl_eq hs]
      exact hx k s (abs_lt.mp (hs.trans_lt hk))
    have h3 : dist (x m 0) (x n 0) = 0 := by rw [hx0, hx0, dist_self]
    have h4 : dist (x m t) (x n t) ≤ 0 := by
      rcases le_total 0 t with h | h
      · have hb : ∀ s ∈ Icc 0 t, |s| ≤ T := fun s hs => by
          rw [hT, abs_of_nonneg h, abs_of_nonneg hs.1]; exact hs.2
        have := ode_dist_right (f := fun s => f (cl T s)) hKt (fun s h' => hs m hm s (hb s h'))
          (fun s h' => hs n hn s (hb s h')) t ⟨h, le_rfl⟩
        rwa [h3, zero_mul] at this
      · have hb : ∀ s ∈ Icc t 0, |s| ≤ T := fun s hs => by
          rw [hT, abs_of_nonpos h, abs_of_nonpos hs.2]; linarith [hs.1]
        have := ode_dist_left (f := fun s => f (cl T s)) hKt (fun s h' => hs m hm s (hb s h'))
          (fun s h' => hs n hn s (hb s h')) t ⟨le_rfl, h⟩
        rwa [h3, zero_mul] at this
    exact dist_le_zero.mp h4
  refine ⟨fun t => x ⌈|t|⌉₊ t, hx0 _, fun t => ?_⟩
  set N : ℕ := ⌈|t|⌉₊ with hN
  have htN : |t| < N + 1 := by linarith [Nat.le_ceil |t|]
  have hev : (fun s => x ⌈|s|⌉₊ s) =ᶠ[𝓝 t] x N := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds htN)] with s hs
    exact h2 _ _ s (by linarith [Nat.le_ceil |s|]) hs
  have := (hx N t (abs_lt.mp htN)).congr_of_eventuallyEq hev
  rwa [← hev.eq_of_nhds] at this

end KV
#print axioms KV.ode_global_lin
