"""Checks for the bounds with orders of finite variation. Simulation: floating point, fixed seed. Ratio: interval arithmetic."""
import numpy as np
from mpmath import iv
fail=0
def ok(c,s):
    global fail; fail+=(not c); print(('ok   ' if c else 'FAIL ')+s)
iv.dps=20
l=iv.mpf('1.57'); V=2*l*l/3; r=(1-1/l)/(V*iv.log(iv.e+1/V))
ok(r.a>0.183 and r.b<0.184,f'hidden order, L=1.57 vk: ratio in [{float(r.a):.6f},{float(r.b):.6f}], V/k={float(V.a):.4f}')
print('     18/ratio, 56/ratio:',float((18/r).b),float((56/r).b))
ok((iv.mpf('0.0576')/iv.mpf('6.2')).b<0.01 and (iv.mpf('0.0144')/iv.mpf('6.5')).b<0.01,'first-piece constant s_tau^2 < k/100')
# a=0, Sigma=sigma_z=1, lambda=1. X = hidden reflected order + c*running max of I (public, singular)
L=np.sqrt(3); c=.3; vk=.5; h=vk/2; w=.05; m=h-w/2; tau=.4
def run(dt,n,rng):
    e=rng.uniform(-L,L,n); e0=e.copy(); steps=round(tau/dt); I=np.zeros(n); S=np.zeros(n)
    dW=rng.normal(0,np.sqrt(dt),(steps,n)); nu=e0+dW.sum(0); i=np.rint(nu/w); v=w*i
    G=lambda z:np.sign(z)*np.maximum(abs(z)-m,0)
    Z=np.zeros(n);GY=np.zeros(n);br=np.zeros(n);rev=np.zeros(n);pub=np.zeros(n);tvh=np.zeros(n);tv=np.zeros(n)
    A=np.zeros(n,bool);q=0; Zi=np.zeros(n);bi=np.zeros(n)
    for j in range(steps):
        dB=rng.normal(0,np.sqrt(dt),n)
        g=G(v-I); y=e+dW[j]-dB; e=np.clip(y,-L,L); dY=y-e; dI=dY+dB
        ex=np.maximum(abs(nu-I)-h+w,0); q=max(q,(ex**2).mean()); A|=ex>0
        Z+=g*dI; GY+=g*dY; br+=g*g*dt; gi=G(.6-I); Zi+=gi*dI; bi+=gi*gi*dt
        I=I+dI; Sn=np.maximum(S,I); dS=Sn-S; S=Sn
        rev+=e*(dY+c*dS); pub+=e*dS; tv+=abs(dY+c*dS); tvh+=c*dS
    return nu,Z,GY,br,rev,pub,tv,tvh,A,q,np.exp(Zi-bi/2)
rng=np.random.default_rng(5)
se=lambda x:x.std()/np.sqrt(len(x))
P=[]
for dt in (4e-3,1e-3,2.5e-4):
    nu,Z,GY,br,rev,pub,tv,tvh,A,q,ex=run(dt,60000,rng)
    d=Z-GY; print(f'dt={dt}: E Z_v={Z.mean():.4f}, E int G dY={GY.mean():.4f}, difference {d.mean():.4f} (se {se(d):.4f})')
    ok(abs(d.mean())<4*se(d),'identity (id)')
    P.append((np.sqrt(dt),pub.mean(),se(pub)))
    ok(tvh.mean()<=tv.mean(),f'E int e dS = {pub.mean():.4f} (se {se(pub):.4f}) with E TV(X^p)={tvh.mean():.3f} <= E TV(X)={tv.mean():.3f}')
    ok(ex.mean()<1+4*se(ex),f'public exponential martingale has mean {ex.mean():.4f} (se {se(ex):.4f})')
    lhs=(rev-vk*tv).mean(); ok(lhs<=Z.mean()+4*se(Z),f'step 1: surplus {lhs:.4f} <= sigma_z E Z_v {Z.mean():.4f}')
    best=1e9
    for th in (1e-4,1e-3,1e-2):
        b=np.log(np.exp(-th*np.arange(-4000,4001)**2.).sum())
        for l_ in (.1,1,3):
            K=(l_+b)*A.mean()+np.exp(-l_-1)+4*th/w**2*(nu**2*A).mean(); best=min(best,2*np.sqrt(tau*q/2*K))
    ok(Z.mean()<=best,f'block bound {best:.4f}')
# The discretised reflection is Bayesian only up to O(sqrt(dt)): weighted linear fit in sqrt(dt), test of the intercept
x,y,s=map(np.array,zip(*P)); M=np.c_[np.ones(3),x]/s[:,None]; C=np.linalg.inv(M.T@M); b=C@M.T@(y/s)
ok(abs(b[0])<4*np.sqrt(C[0,0]),f'E int e dS extrapolated to dt=0: {b[0]:.4f} (se {np.sqrt(C[0,0]):.4f}); slope in sqrt(dt) {b[1]:.3f}')
print('failures:',fail)
raise SystemExit(1 if fail else 0)
