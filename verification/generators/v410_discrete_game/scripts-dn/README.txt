clang -O3 -ffast-math -o tri tri.c -lm; ./tri kap nz dt T mode eps   mode 0 binomial, 1 two states (check), 2 equal jumps
out/a,b,c,d,e,f.txt: runs of tri; band.py: best-reply band, filter for constant shape, entropy floor; r05.py, laws.py: two-state r and V
massx.py: probability of extreme beliefs; uses ct2.py and out/fb_root.npy of ../scripts, so run it there: cd ../scripts && PYTHONPATH=. python3 ../scripts-dn/massx.py
laws.py is the same file as ../scripts-dq/laws.py and reads out/up.txt and out/dn.txt of that directory: run it there.
