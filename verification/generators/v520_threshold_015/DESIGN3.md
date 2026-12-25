# lambda = 0.015: third design, fixed before any run that counts (2026-12-25 15:49)
Excess x 1e5. Replaces DESIGN2 (moved to out/DESIGN2_filt4_superseded.md before any of its evaluation records was read).

**What was already seen:** every earlier preliminary result is about -5 to -6 (first design -4.9/-5.8; training runs of the
second design -5.5 and -5.9, se 0.4-0.5). So the sign is not blind. None of the runs below has been read.

**Extreme records:** they came from short episodes of spurious density far out (|e| about 6). Filter filt5: the density is
set to zero at |e| > 4 in every step (binaries h*); in abnormal states the controls (not the target) are switched off.

**Estimator.** H=5, N=256, d=0.0005, step levels d x 1,2,4,8, cubic extrapolation. 40 exact-zero-mean martingale controls with
coefficients FROZEN from training runs that are not averaged (m256_0..5 for d, tr3 seeds 4301-4303 for d/2; records with a
control beyond 15 sd left out of the fit only). Value = plain mean over all evaluation records (breakdown records as before).
Unbiased for any coefficients; standard error from the spread of the independent chunk means. No early stopping, no added chunks.

**Acceptance.** (a) removing the 10 most extreme adjusted records moves the value by < 1 se; (b) median of the chunk means is
within 2 se of the value. Either failing: "cannot be had this way".

**Samples.** Best rule (15.416, 1.3582): 32 chunks, seeds 7000-7031 (se expected about 0.2). D3 rule (15.23, 1.354):
16 chunks, seeds 7000-7015. Step d/2: 8 chunks, seeds 8000-8007. Paired on seeds 7000-7003: N=128, N=512, H=10 with N=512,
cut-off 3.5 and 4.5, double precision, spectral filter FA=4.

**Verdict.** B = sum of |systematic differences| (mesh, window, cut-off, precision, filter, d/2). NEGATIVE if E+3se+B<0,
POSITIVE if E-3se-B>0, else UNDETERMINED. The sign is for the rules tested (the best hard threshold found), not a proof over all rules.
