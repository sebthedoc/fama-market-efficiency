Units m = a = sigma_z = 1, kap = varkappa/m. Run from this directory; needs numpy, scipy, a C compiler.
clang -O2 -o br br.c -lm; ./br 1 > out/up.txt; ./br -1 > out/dn.txt   branch p* > 1/2 (rows with p* < 1/2 are not solutions; delete a last line "fail")
laws.py       both regimes, stationary law, innovation and local-time identities (reads out/up.txt, out/dn.txt)
clang -O2 -o touch touch.c -lm; ./touch > out/touch.txt   classes A and B, number of switches, zeros of Psi
check_ids.py  identities used in the existence proof
smoothfit.py  slack at p*; prob.py  stationary probability of extreme beliefs
