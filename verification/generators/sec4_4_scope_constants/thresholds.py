# Law IV benchmark: contacts, B-dagger, B_q. Independent, sigma=Sigma=1,a=1/4,k=1/10,r=1/5.
import mpmath as mp
from mpmath import iv
mp.mp.dps=60; iv.dps=50
def I(x): return iv.mpf(x)
def lo(x): return mp.mpf(x._mpi_[0])
def hi(x): return mp.mpf(x._mpi_[1])
r=I(1)/5
A=lambda V:1-V/2
Hi=lambda V: iv.sqrt(A(V))*(1-iv.sqrt(r/V))
Hip=lambda V: -(1-iv.sqrt(r/V))/(4*iv.sqrt(A(V)))+iv.sqrt(A(V))*iv.sqrt(r/V)/(2*V)
qi=lambda V:(1-iv.sqrt(r/V))/(2*iv.sqrt(A(V)))
g0=lambda B:1/(2*r*B)
Hl=lambda V,B:g0(B)*(1-r/V)*A(V)
um=lambda l,B: iv.sqrt(g0(B)*r/(l+g0(B)/2))   # g0*(r/V^2-1/2)=l
R=mp.mpf(1)/5
hip=lambda V:-(1-mp.sqrt(R/V))/(4*mp.sqrt(1-V/2))+mp.sqrt(1-V/2)*mp.sqrt(R/V)/(2*V)
hin=lambda V:mp.sqrt(1-V/2)*(1-mp.sqrt(R/V))
def guess(B,start={}):
    B=mp.mpf(B); g=1/(2*R*B)
    def F(W):               # one unknown W, l=H_i'(W)
        l=hip(W); U=mp.sqrt(g*R/(l+g/2)); return hin(W)-l*W-(g*(1-R/U)*(1-U/2)-l*U)
    # nontrivial zero in W>r: bracket by scan, then ITP-free secant/bisect (anderson)
    lo_=R*(1+mp.mpf(10)**-9); hi_=mp.mpf('0.45'); 
    W=mp.findroot(F,(lo_,hi_),solver='anderson',tol=mp.mpf(10)**-100,maxsteps=400,verify=False)
    return hip(W),W
WS=[None]
def wpt(l):
    return mp.findroot(lambda V:hip(V)-l,WS[0],tol=mp.mpf(10)**-100,verify=False)
def wenc(l,d=mp.mpf(10)**-45):
    # H_i' is decreasing on [r,2): each of the three terms of H_i'' is negative. l may be an interval.
    a,b=wpt(hi(l))-d,wpt(lo(l))+d
    if not (lo(Hip(I(a))-I(hi(l)))>0 and hi(Hip(I(b))-I(lo(l)))<0): raise Exception('w not enclosed')
    return iv.mpf([a,b])
def contacts(Bs):
    B=I(Bs); l,w=guess(Bs); WS[0]=w; d=mp.mpf(10)**-32
    def gap(x):
        x=I(x); W=wenc(x); U=um(x,B); return Hi(W)-x*W-(Hl(U,B)-x*U)
    if not (lo(gap(l-d))>0 and hi(gap(l+d))<0): raise Exception('tangent not enclosed')
    L=iv.mpf([l-d,l+d]); W=wenc(L); U=um(L,B)
    # admissible branches: A(u)<=y_c=r^2B^2 ; A(w)<=y0=r w B^2
    if not (hi(A(U)-r*r*B*B)<=0 and hi(A(W)-r*W*B*B)<=0): raise Exception('branch')
    return U,W,L
if __name__=="__main__":
    f=lambda x:mp.nstr(lo(x),25)
    for B in ('4.7434165','8.5','9'):
        U,W,L=contacts(B); print(B,'u',f(U),'w',f(W),'l',f(L),'g0-gamma',mp.nstr(lo(g0(I(B))-qi(W)-1/(2*I(B)*W)),12))
    s=mp.findroot(lambda s:(1-4*(s*s-1)/(1+s-s*s)**2)/s**2-mp.mpf('.1'),1.0867)
    bd=mp.sqrt(mp.mpf('.9')*4*(s+1)**2/(4+(1+s-s*s)**2)); print('s',mp.nstr(s,20),'beta+',mp.nstr(bd,22),'B+',mp.nstr(5*bd,22))
    def e1(B): U,W,L=contacts(B); return g0(I(B))-qi(W)-1/(2*I(B)*W)
    def e2(B): U,W,L=contacts(B); return g0(I(B))-qi(W)
    for a,b,e in (('9.0164302058','9.0164302059',e1),('26.8698859342','26.869885934201',e2),('26.8698859341','26.8698859343',e2)):
        x,y=e(a),e(b); print(a,b,'sign lower end',mp.nstr(lo(x),8),mp.nstr(hi(x),8),'upper end',mp.nstr(lo(y),8),mp.nstr(hi(y),8),'ENCLOSED' if lo(x)>0>hi(y) else 'NOT ENCLOSED')
    def qq(m): w=guess(m)[1]; return 1/(2*R*m)-(1-mp.sqrt(R/w))/(2*mp.sqrt(1-w/2))
    a=mp.findroot(qq,(26.8,26.9),tol=mp.mpf(10)**-60,verify=False)
    print('B_q',mp.nstr(a,25))
    # curvature bounds of verify_b14_above480 at B=9 with the missing factor
    U,W,L=contacts('9'); eta=1/I(9); G0=g0(I(9)); gw=qi(W)+eta/(2*W)
    qp=lambda V: iv.sqrt(r/V)/(4*V*iv.sqrt(A(V)))+(1-iv.sqrt(r/V))/(8*A(V)*iv.sqrt(A(V)))
    def Hpp(V):
        a4=I(1)/4; sA=iv.sqrt(A(V)); d=iv.sqrt(r/V)
        return -a4**2/(A(V)*sA)*(1-d)-2*a4/sA*d/(2*V)-3*sA*d/(4*V*V)
    for side in 'LR':
        e=mp.mpf('1e-3'); worst_old=worst_new=mp.mpf(0); N=1
        for j in range(N):
            a=lo(W)-e if side=='L' else lo(W); b=hi(W) if side=='L' else hi(W)+e
            S=iv.mpf([a,b]); V=S if True else None
            if side=='L': sl=(gw-G0)/(W-r); g=G0+sl*(V-r)
            else: sl=I(0); g=gw
            q=g-eta/(2*V); dp=sl-(qp(V)-eta/(2*V*V)); M=max(abs(lo(dp)),abs(hi(dp)))
            old=(1-iv.sqrt(r/V))**2*I(M)**2/(4*q*qi(V)); new=old/qi(V); c=-Hpp(V)/2
            worst_old=hi(old/c); worst_new=hi(new/c); break
        print('strip',side,'old ratio',mp.nstr(worst_old,6),'corrected ratio',mp.nstr(worst_new,6),'<1:',worst_new<1)
