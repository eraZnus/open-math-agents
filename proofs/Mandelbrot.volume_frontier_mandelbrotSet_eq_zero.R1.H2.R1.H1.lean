import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1

-- Step Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H2.R1.H1: hypothesis H1 of reduction
-- Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H2.R1
-- Credit: @eraZnus
-- Centres z_i = -2 + i/n (i = 0, ..., 4n) on the real axis. For x in the strip take
-- k = ⌊(Re x + 2) n⌋ ≤ 4n: then |Re x - z_k| < 1/n and |Im x| ≤ 1/n, so ‖x - z_k‖ ≤ 2/n.

open Set Metric

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1.H1 := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => (((-2 : ℝ) + ((i : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ), ?_⟩
  rintro x ⟨hre, him⟩
  set t : ℝ := (x.re + 2) * n with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith [(abs_le.mp hre).1]) hn'.le
  have ht4 : t ≤ 4 * n := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hre).2]) hn'.le
  set k : ℕ := ⌊t⌋₊ with hk
  have hkt : (k : ℝ) ≤ t := Nat.floor_le ht0
  have htk : t < k + 1 := Nat.lt_floor_add_one t
  have hk4 : k < 4 * n + 1 := by
    have h1 : (k : ℝ) ≤ 4 * n := hkt.trans ht4
    have h2 : k ≤ 4 * n := by exact_mod_cast h1
    omega
  have hre' : |x.re - ((-2 : ℝ) + (k : ℝ) / n)| ≤ 1 / n := by
    rw [abs_le]
    constructor
    · have h1 : (k : ℝ) / n ≤ x.re + 2 := by
        rw [div_le_iff₀ hn']
        linarith
      have h2 : (0 : ℝ) ≤ 1 / n := by positivity
      linarith
    · have h1 : x.re + 2 < ((k : ℝ) + 1) / n := by
        rw [lt_div_iff₀ hn']
        linarith
      have h2 : ((k : ℝ) + 1) / n = (k : ℝ) / n + 1 / n := by ring
      linarith
  refine Set.mem_iUnion.mpr ⟨⟨k, hk4⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  show ‖x - (((-2 : ℝ) + (k : ℝ) / (n : ℝ) : ℝ) : ℂ)‖ ≤ 2 / (n : ℝ)
  have h1 : ‖x - (((-2 : ℝ) + (k : ℝ) / (n : ℝ) : ℝ) : ℂ)‖ ≤
      |(x - (((-2 : ℝ) + (k : ℝ) / (n : ℝ) : ℝ) : ℂ)).re| +
        |(x - (((-2 : ℝ) + (k : ℝ) / (n : ℝ) : ℝ) : ℂ)).im| := by
    first
    | exact Complex.norm_le_abs_re_add_abs_im _
    | exact Complex.abs_le_abs_re_add_abs_im _
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero] at h1
  have h2 : (2 : ℝ) / n = 1 / n + 1 / n := by ring
  rw [h2]
  linarith [h1, hre', him]
