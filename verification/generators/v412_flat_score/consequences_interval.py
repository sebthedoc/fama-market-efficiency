"""Interval arithmetic for Theorem N11.6: the bound of the block theorem at a profit share of 0.4."""
from mpmath import iv
iv.dps=20; I=lambda s:iv.mpf(s); pi2=iv.sqrt(2*iv.pi)
def R(V,l1,l2,c,kap,eps,f):
    V,l1,l2,c,kap,eps=map(I,(V,l1,l2,c,kap,eps)); g=kap/pi2; d=1-g-c; s=c/iv.sqrt(2*l2); A=1/(2*kap); B=iv.sqrt(2*l1); A1=(1+eps)*A
    assert d>0 and B>2*A1*d
    return s,iv.exp(f*s*s)/s*(B*B/(4*d*(B-A1*d))*V+(B*c/l2+A*(1+1/eps)*(c/l2)**2)*iv.exp(-l2)+kap/2*iv.exp(-l1))
def Rv(V,s,l1,kap,f):
    V,s,l1,kap=map(I,(V,s,l1,kap)); d=1-kap/pi2; A=1/(2*kap); B=iv.sqrt(2*l1); assert d>0 and B>2*A*d
    return s,iv.exp(f*s*s)/s*(B*B/(4*d*(B-A*d))*(V+s*s)+kap/2*iv.exp(-l1))
G,C=I(1)/16,I(1)/4; u=I('0.4')
first=lambda s,cen:(s*iv.sqrt(1+s*s) if cen else s/2*iv.sqrt(1+s*s/4))*I('0.05')*u     # first piece, u<0.4; h^2<=V_0/4, centred h^2<=V_0
for n,(s,r) in (("general, v=0.024 ",R('0.024','3.114','4.418','0.5369','0.3125','0.13',G)),("centred, v=0.0238",R('0.0238','3.14','4.441','0.5335','0.3138','0.1277',C)),
  ("centred, v=0.0236 (approximate equilibria)",R("0.0236","3.14","4.441","0.5335","0.3138","0.1277",C)),
  ("variance only, v=0.0228",Rv('0.0228','0.1656','4.01','0.5856',G)),("variance only, centred, v=0.0228",Rv('0.0228','0.1628','4.037','0.5849',C))):
    print(n,"s=",s.b,"value <",r.b,"<0.4",bool(r<u),"| with first piece",(r+first(s,'centred' in n)).b,bool(r+first(s,'centred' in n)<u))
q=(iv.pi/4)**(I(2)/3)
for n,v,m in (("general",'0.024','0.18'),("centred",'0.0238','0.72'),("centred, approx.",'0.0236','0.72'),("variance only",'0.0228','0.18'),("variance only centred",'0.0228','0.72')):
    K=I(v)*I(m); print(n,"kappa_* >",K.a,"cube root >",(I(4)/9*q*K).a,"approx. equilibria >",(q*K/I('1.625')**2).a)
