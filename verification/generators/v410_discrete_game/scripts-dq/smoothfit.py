"""slack(p)=E_+ + g W_+' - varkappa on (p*,1), units m=a=sz=1: zero, zero slope, second derivative -8c/(p* (2p*-kap))"""
import numpy as np
from laws import run
from scipy.optimize import fsolve
import laws
for k,x in ((.1**.5,(.67285828,1.645985806,1.18711996)),(.02**.5,(.80890,1.8145,1.0655)),(.6,(.449873583,1.302737,1.16411))):
    L=fsolve(laws.rA,np.log(x),args=(k,),xtol=1e-13); G,d,T=np.exp(L); t=np.linspace(T-.02,T,201); q,z,D,y=run(k,G,d,T,np.r_[0,t])[:,1:]; p=1/q; sl=2*(1-k)-(2/q-k)*y
    P=np.polyfit(p-p[-1],sl,5); print("kap %.4f slack %.1e slope %.1e second %.6f formula %.6f"%(k,P[-1],P[-2],2*P[-3],-8*(1-k)/(p[-1]*(2*p[-1]-k))))
