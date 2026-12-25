"""Cycles with n<1 when only too low prices are corrected: part of the low error left = low. a=1,q=.5,M=10. Believers bounded by |F|<=1 (clip).
Mean identity without news: (1-n) mean e = -mean x while F stays off its bound."""
import numpy as np
def run(n,low,h=.005,T=300,start=(.2,0.)):
    F,H=start;es=[];xs=[];hit=0
    for i in range(int(T/h)):
        r=(F+.5*H)/.5;e=r if r>=0 else r*low
        x=(r-e)*.5;es.append(e);xs.append(x)
        F+=h*(-F+n*e);H+=-h*(H+e)/10
        if abs(F)>1:F=np.sign(F);hit+=1
    k=len(es)//2;E=np.array(es[k:]);X=np.array(xs[k:]);return E.mean(),E.max(),E.min(),(E>1e-3).mean(),X.mean(),hit/len(es)
for n in(.65,.7,.8,.9):
    for low in(1,.95,.9,.8,.6,.3):
        m,M,mi,up,x,hit=run(n,low);print('n=%.2f low left %.2f: mean %+.3f max %.2f min %.2f high %3.0f%% of time, mean x %+.3f, (1-n)mean+mean x %+.4f, at bound %.2f'%(n,low,m,M,mi,100*up,x,(1-n)*m+x,hit))
