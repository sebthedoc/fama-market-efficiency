import re
s = open('filt4.c').read()
d = s
for a, b in (("typedef float v4 __attribute__((ext_vector_type(4)));", "typedef double v4 __attribute__((ext_vector_type(4)));"),
             ("typedef float v8 __attribute__((ext_vector_type(8)));", "typedef double v8 __attribute__((ext_vector_type(8)));"),
             ("typedef int i8 __attribute__((ext_vector_type(8)));", "typedef long i8 __attribute__((ext_vector_type(8)));")):
    assert a in d, a; d = d.replace(a, b)
i = d.index("static inline v8 vfexp(v8 x){"); j = d.index("/* ---------- parameters")
d = d[:i] + "static inline v8 vfexp(v8 x){ v8 y; for(int n=0;n<8;n++) y[n]=exp(x[n]); return y; }\n\n" + d[j:]
d = d.replace("static float twr[NN], twi[NN];", "static double twr[NN], twi[NN];").replace("float wr=twr[j*m], wi=sign*twi[j*m];", "double wr=twr[j*m], wi=sign*twi[j*m];")
d = d.replace("float q[NN][W]", "double q[NN][W]").replace("float km1[", "double km1[").replace("static float eg[NN];", "static double eg[NN];")
d = d.replace("float (*hn)[W]", "double (*hn)[W]").replace("(float(*)[W])", "(double(*)[W])").replace("(float)((c1", "(double)((c1")
i = d.index("static void step("); j = d.index("int main(")
t = re.sub(r"\bfloat\b", "double", d[i:j]).replace("fabsf", "fabs")
open('filt4_dbl.c', 'w').write(d[:i] + t + d[j:])
