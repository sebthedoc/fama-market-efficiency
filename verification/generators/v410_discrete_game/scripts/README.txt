Needs numpy, scipy and a C compiler: for f in gauss ts3 ts4 ts5 ts6 ts7; do clang -O3 -ffast-math -o $f $f.c -lm; done
gauss h N kappa nv ny tol          Gaussian fundamental, N <= 3 (Table 1)
ts3 h N kappa NL NY out            two-state backward induction, policies used by stat2.py (Table 2)
ts4, ts5, ts6                      same with a two-sided deviation check at every stage; orders up to 7, 14, 18 noise sd
ts7 h N kappa NL NY out 0 K        then K steps of the trader's own problem against the frozen price rule
fb.py [kappa tag], stat2.py        free-boundary solution; invariant law, V, r
verify_discrete.py                 assertions; reads out/
Runs: F* = ts4 (out/jobs4.txt); W_h16_k1: ts5 .0625 100 .4472135955 161 321; W_h64_k1: ts5 .015625 192 .4472135955 161 321;
W_h256_k1: ts6 .00390625 192 .4472135955 161 401 (stopped after 160 stages); D_h64: ts7 .015625 220 .4472135955 101 241 out 0 160.
stat3 files: ts3 with (h,N,NL,NY) = (.25,40,201,401), (.0625,160,201,301), (.015625,512,161,241); tag _k2 is kappa=0.2 (last: N=400).
