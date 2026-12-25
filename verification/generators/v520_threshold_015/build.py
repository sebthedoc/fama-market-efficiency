import re
s = open('filt2.c').read()
# second-order controls for the realised route: functions of (W, B) noise only, exact zero mean whatever the filter does
s = s.replace("#define NBD 5", "#define NBD 5\n#define NR2 16")
s = s.replace("F_BD=F_DW+NRW, NF=F_BD+NBD };", "F_BD=F_DW+NRW, F_R2=F_BD+NBD, NF=F_R2+NR2 };")
old = "    for(int i=0;i<NRW;i++) ac->s[F_DW+i][n]+=rw[i]*dW[n];"
assert old in s
s = s.replace(old, old + """
    { double QB=dB[n]*dB[n]-dt, QW=dW[n]*dW[n]-lv->s2, P=dB[n]*dW[n], on=(x[n]!=0), e2=et*et;
      double fb[5]={1,v,e2,on,c*c}, fp[6]={1,v,e2,on,et*g2,et*hb};
      for(int i=0;i<5;i++){ ac->s[F_R2+i][n]+=fb[i]*QB; ac->s[F_R2+5+i][n]+=fb[i]*QW; }
      for(int i=0;i<6;i++) ac->s[F_R2+10+i][n]+=fp[i]*P; }""")
open('filt3.c', 'w').write(s)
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
open('filt3_dbl.c', 'w').write(d[:i] + t + d[j:])
