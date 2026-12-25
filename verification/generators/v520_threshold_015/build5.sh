# builds the binaries of DESIGN3 (run in this directory)
F="-O3 -ffast-math -mcpu=native"
for N in 128 256 512; do clang $F -DNN=$N filt5.c -o h$N || exit 1; done; clang $F -DNN=256 filt5_dbl.c -o h256d || exit 1
