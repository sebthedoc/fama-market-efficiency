"""One market, from the definitions. Value 1, price P = 1+e. Units: P-1 = Ul+Uc-s-x+y
Ul units of believers who borrow (own money El, debt D), Uc of believers who do not,
s new units still there, x short, y a chance shift of what the others want to hold.
Clearing: walk from the old price in the direction of excess demand to the first price that clears."""
import math, random
def clear(P0, s, x, y, Ul, El0, Uc, Fc, Pv, l, C):
    # El0: own money of borrowers after flows, at the old price; borrowers hold what their limit allows
    def Z(P):
        El = El0 + Ul*(P-P0)
        if El <= 0: ul = 0.
        else:
            ul = (El+C)/P
            m = P-l*Pv
            if m > 0: ul = min(ul, El/m)
        return ul + max(0., Uc+Fc/P) - s - x + y - (P-1), ul, El
    z0, ul, El = Z(P0)
    if abs(z0) < 1e-13: return P0, ul, El
    # calm: secant
    p0, f0 = P0, z0; p1 = P0+max(-1e-3,min(1e-3,z0)); f1 = Z(p1)[0]
    for _ in range(8):
        if f1 == f0: break
        sl = (f1-f0)/(p1-p0)
        if sl >= -1e-3: break
        p2 = p1-f1/sl
        if abs(p2-P0) > 4e-3 or (p2-P0)*z0 < 0: break
        p0, f0, p1 = p1, f1, p2; f1, ul, El = Z(p1)
        if abs(f1) < 1e-13: return p1, ul, El
    # walk
    sg = 1 if z0 > 0 else -1; a = P0; h = 1e-5
    while True:
        b = a+sg*h
        if b < 1e-3: b = 1e-3
        zb = Z(b)[0]
        if zb*sg <= 0: break
        a = b; h = min(h*1.3, .004)
        if a <= 1e-3 or a > 100: raise RuntimeError('no price')
    for _ in range(60):
        m = .5*(a+b)
        if Z(m)[0]*sg > 0: a = m
        else: b = m
    z, ul, El = Z(b)
    return b, ul, El
def run(q, T, dt, tau=None, seed=None, every=1, act=None):
    """q: dict of facts. crowd 'price' (b0,b1), 'SIR' or 'SIS' (gam). Returns path and books."""
    g = q.get; tau = tau or 8*dt; rnd = random.Random(seed)
    a,v,l,C,d,c,z = (q[k] for k in 'a v l C d c z'.split())
    mu,kap,phi = g('mu',0.), g('kap',0.), g('phi',1.)
    sigB, sigy, thy = g('sigB',0.), g('sigy',0.), g('thy',1.)
    crowd = q['crowd']; B = q['B0']; S = 1-B; s = x = y = w = 0.
    e = g('e0', None)
    if e is None: e = v*B
    P = Pv = 1+e; Ul = phi*e; Uc = e-Ul; D = min(l*P*Ul, C); El = P*Ul-D
    dem = El+P*Uc; doors = 0.; loss = 0.; brk = []; path = []; ubad = bbad = 0.
    ordc = 0.; Dsent = D; out = False; psi = g('psi',0.)
    n = int(round(T/dt)); rt = math.sqrt(dt)
    for i in range(n):
        if i % every == 0: path.append((i*dt, P-1, B, s))
        # people
        if crowd == 'price': I = B*max(0., q['b0']+q['b1']*(P-1))*(1-B)
        elif crowd == 'SIR': I = q['gam']*B*S
        else: I = q['gam']*B*(1-B)
        if sigB:                   # pull of talk moves around its mean, memory one year, spread sigB, mean 1
            w += -w*dt+sigB*math.sqrt(2)*rt*rnd.gauss(0,1); I *= math.exp(w-sigB*sigB/2)
        I = min(I, S/dt) if crowd == 'SIR' else I
        I0 = I; B += dt*(I0-a*B); S -= dt*I0 if crowd == 'SIR' else 0
        # units
        ds = dt*(mu*(max(0., 1+kap*(P-1))-1)-mu*s); s += ds
        if sigy: y += -thy*y*dt+sigy*rt*rnd.gauss(0,1)
        # those who act
        lc, Cc = l, C
        if act == 'lenders':       # keep the loan share at 95 % of the share at which the price would run
            U = Ul; lc = min(l, .95*P/(P+max(U,1e-9)))
        if act == 'short':         # sellers with money for X units, more the higher the price
            x = min(q['X'], q['kx']*max(0., P-1-q['e1']))
        extra = 0.
        if act == 'leave' and not out and crowd == 'SIR' and I0 < a*B and B > .02:
            out = True             # a share psi of the borrowers sees that the crowd has turned, and leaves
            Pq = P; extra = psi
        flc = v*(1-phi)*I0 + d*Uc - a*P*Uc - c*P*Uc
        fll = v*phi*I0 + d*Ul - a*El - c*P*Ul - (d+z)*D
        El1 = El*(1-extra) + fll*dt
        doors += (flc+fll)*dt - El*extra
        Pv += (P-Pv)*dt/tau
        # clearing (borrowers who leave take their units' worth out: scale own money; purchases at the new price)
        Pn, uln, Eln = clear(P, s, x, y, Ul, El1, Uc, flc*dt, Pv, lc, Cc)
        ucn = max(0., Uc+flc*dt/Pn)
        Dn = Pn*uln-Eln if Eln > 0 else 0.
        if Eln <= 0 and Ul > 0 and D > 0:
            if -Eln > 1e-9: brk.append((i*dt, P-1, Pn-1, -Eln))
            loss += -Eln; Eln = 0.; Pv = Pn
        if Dn > min(lc*Pv*uln, Cc)+1e-9 and Eln > 0: bbad = max(bbad, Dn-min(lc*Pv*uln, Cc))
        # books: money of all believers = doors in + lenders' net money - paid to the others
        paid = Pn*(uln-Ul+ucn-Uc); Dsent += Dn-D
        ordc += paid
        ubad = max(ubad, abs(uln+ucn-s-x+y-(Pn-1)))
        Ul, Uc, El, D, P = uln, ucn, Eln, Dn, Pn
    # own identity: doors + lenders = paid to others (believers hold no cash), first D was used at the start
    gap = doors + (Dsent-min(l*(1+e)*phi*e, C)) + loss - ordc   # a debt that is not paid back is money sent
    return dict(path=path, brk=brk, loss=loss, unit=ubad, money=gap, limit=bbad)
def cross(p, i0, i1, lev, up):
    for i in range(i0, i1):
        u, w = p[i][1], p[i+1][1]
        if (up and u < lev <= w) or (not up and u > lev >= w):
            return p[i][0]+(lev-u)/(w-u)*(p[i+1][0]-p[i][0])
    return None
def shape(p, month=1/12):
    """levels as shares of the top, below the value as shares of the lowest point after the top"""
    it = max(range(len(p)), key=lambda i: p[i][1]); top = p[it][1]; n = len(p)-1
    il = min(range(it, n+1), key=lambda i: p[i][1]); low = p[il][1]; dt = p[1][0]-p[0][0]
    df = lambda t0, t1: None if t0 is None or t1 is None else t1-t0
    L = {k: cross(p, 0, it, k*top, True) for k in (.1,.4,.9)}
    R = {k: cross(p, it, n, k*top, False) for k in (.9,.4,.1)}
    r = dict(top=top, low=low, up1=df(L[.1],L[.4]), up2=df(L[.4],L[.9]), dn1=df(R[.9],R[.4]), dn2=df(R[.4],R[.1]))
    r['near'] = dt*sum(1 for q in p if q[1] >= .9*top)
    m = max(1, int(round(month/dt)))
    r['mup'] = max(p[min(i+m,it)][1]-p[i][1] for i in range(0,it+1))/top
    r['mdn'] = max(p[i][1]-p[min(i+m,il)][1] for i in range(it,il+1))/(top-low)
    if low < -1e-6:
        f = -low; K = {k: cross(p, il, n, -k*f, True) for k in (.9,.4,.1)}
        G = {k: cross(p, it, il, -k*f, False) for k in (.1,.4,.9)}
        r.update(b1=df(G[.1],G[.4]), b2=df(G[.4],G[.9]), r1=df(K[.9],K[.4]), r2=df(K[.4],K[.1]), t10=df(p[il][0],K[.1]))
    r['area'] = dt*sum(max(0,q[1]) for q in p[:il])
    return r
def fmt(r):
    return ' '.join(f'{k}={r[k]:.4g}' if isinstance(r.get(k),(int,float)) else f'{k}=-' for k in
        'top low up1 up2 near dn1 dn2 b1 b2 r1 r2 t10 mup mdn'.split())
import time, statistics as st, sys
T0=time.time()
Cf=lambda l,s=0:l*l*(1-l)*(1-s)**2/(2*l-1)**2
D4=dict(crowd='price',b0=.105,b1=.669,a=.152,v=.176,l=.895,C=1.089,d=.049,c=.018,z=.017,B0=.6,e0=.05)
M=dict(crowd='SIR',gam=.8,a=.1,v=.8,l=.8,C=.98*Cf(.8),d=.04,c=.015,z=.015,mu=.1,kap=2.,B0=.01)
def show(name,r):
    print(f"{name}: breaks {[tuple(round(u,3) for u in b[:3]) for b in r['brk']][:3]} unit {r['unit']:.0e} money {r['money']:.0e}\n   {fmt(shape(r['path']))}")
def biggest(p,dt,m=1/12):
    k=max(1,round(m/dt)); j=max(range(len(p)-k),key=lambda i:p[i][1]-p[i+k][1]); return p[j],p[j+k]
def part1():
    print('1. MARKET OF SECTION 4 (D4): one whole cycle, value to value')
    for dt in (.001,.0005):
        r=run(D4,13,dt,tau=.004); t=[b[0] for b in r['brk']]; p=[q for q in r['path'] if t[1]+2*dt<q[0]<t[2]+.05]
        k=max(range(len(p)),key=lambda i:p[i][1]); sh=shape(p)
        eb=.105/.79; tb=cross(p,0,k,eb,True)
        print(f" dt {dt}: period {t[2]-t[1]:.3f} climb to P_b {tb-p[0][0]:.3f} run {p[k][0]-tb:.3f} top to break {t[2]-p[k][0]:.3f} money {r['money']:.0e}\n   {fmt(sh)}")
def part2():
    print('2. THE JOINED MARKET (talk + loans + units), M; and with one part left out')
    for dt in (.00125,.000625):
        r=run(M,60,dt,tau=.005); show(f' M dt {dt}',r); a,b=biggest(r['path'],dt); print('   largest month: price',round(1+a[1],3),'->',round(1+b[1],3),'at year',round(a[0],2),'units',round(a[3],3))
    r=run(M,60,.001,tau=.02); a,b=biggest(r['path'],.001); print('   lenders four times as slow (.02 year):',round(1+a[1],3),'->',round(1+b[1],3),fmt(shape(r['path'])))
    for nm,ch in [('no loans',dict(l=0.,C=0.)),('loan share .5',dict(l=.5)),('no new units',dict(kap=0.)),('a third of buyers without loans',dict(phi=.67)),('lenders total twice as large',dict(C=1.96*Cf(.8))),('people can be won again (SIS)',dict(crowd='SIS'))]:
        r=run({**M,**ch},60,.00125,tau=.005); show(' '+nm,r); a,b=biggest(r['path'],.00125); print('   largest month:',round(1+a[1],3),'->',round(1+b[1],3))
def good(r,sh):
    f=lambda k:sh.get(k) or 0
    rise=f('up1')+f('up2')>=3 and sh['mup']<=.15
    fall=sh['mdn']>=.5
    below=sh['low']<=-.1 and f('r1')+f('r2')>=3
    return rise,fall,below
def part3():
    print('3. WHICH FACTS MAY MOVE (one at a time from M). R slow rise: 10 to 90 >= 3 years and <= 15 % of it in a month; F: half of the whole fall in a month; B: >= .1 under the value and 90 to 10 back >= 3 years')
    G=dict(l=[.6,.65,.7,.75,.85,.9],C=[x*Cf(.8) for x in(.4,.6,.8,.9,1.1,1.3,1.6)],kap=[.5,1,1.5,3,4,6],mu=[.02,.05,.2,.4],a=[.03,.05,.2,.3],gam=[.3,.5,1.2,2],v=[.3,.5,.65,1,1.3],phi=[.5,.7,.85],c=[0,.04],z=[0,.04])
    for k,vs in G.items():
        o=[]
        for x in vs:
            q={**M,k:x}
            if k=='l': q['C']=.98*Cf(x)
            try: r=run(q,60,.00125,tau=.005); g=good(r,shape(r['path']))
            except Exception as ex: o.append(f'{x:.3g}:err'); continue
            o.append(f"{x:.3g}:"+''.join(n if y else '-' for n,y in zip('RFB',g)))
        print('  ',k,'(l with C = .98 C_fold)' if k=='l' else '',' '.join(o))
def part4(only=None):
    print('4. CHANCE: 60 paths each, medians [quarters]; shares with R, F, B, all three')
    for i4,(nm,ch) in enumerate([('talk noise .2',dict(sigB=.2)),('talk noise .5',dict(sigB=.5)),('price noise .01',dict(sigy=.01)),('price noise .03',dict(sigy=.03)),('both .5,.03',dict(sigB=.5,sigy=.03))]):
        if only is not None and i4!=only: continue
        R=[]
        for sd in range(60):
            r=run({**M,**ch,'B0':.02},50,.0025,tau=.01,seed=sd); R.append((r,shape(r['path'])))
        g=[good(*u) for u in R]; q=lambda k:'%s %.2f [%.2f,%.2f]'%((k,)+tuple(sorted([u[1].get(k) or 0 for u in R])[i] for i in(30,15,45)))
        print(f"  {nm}: R {sum(u[0] for u in g)} F {sum(u[1] for u in g)} B {sum(u[2] for u in g)} all {sum(all(u) for u in g)} of 60 |",' '.join(q(k) for k in('top','low','up1','up2','dn1','dn2','r1','r2','mup','mdn')))
def part5():
    print('5. HOLE TIMES WAY BACK <= ln10 * kap * AREA OF THE RISE; and the fall without loans')
    rnd=random.Random(5); w=0;n=0; w2=0; allg=[0,0,0,0]; N=250; win=[0,0]; out=[0,0]
    for i in range(N):
        l=rnd.uniform(.3,.9); q=dict(crowd='SIR',gam=rnd.uniform(.3,1.5),a=rnd.uniform(.03,.3),v=rnd.uniform(.2,1.2),l=l,C=rnd.uniform(.05,1.),d=.04,c=.015,z=.015,mu=rnd.uniform(.02,.4),kap=rnd.uniform(0,4),phi=rnd.uniform(.5,1),B0=.01)
        try: r=run(q,60,.004,tau=.02)
        except Exception: continue
        sh=shape(r['path']); n+=1
        if sh.get('t10') and q['kap']>0 and sh['low']<-.01: w=max(w,-sh['low']*sh['t10']/(math.log(10)*q['kap']*sh['area']))
        g=good(r,sh); 
        for j in range(3): allg[j]+=g[j]
        allg[3]+=all(g)
    print(f'  {n} random markets: largest ratio (must be <= 1) {w:.3f}; R {allg[0]} F {allg[1]} B {allg[2]} all {allg[3]}')
    w=0
    for i in range(120):
        q=dict(crowd=rnd.choice(['SIR','price']),b0=rnd.uniform(0,.1),b1=rnd.uniform(0,3),gam=rnd.uniform(.3,2),a=rnd.uniform(.05,1),v=rnd.uniform(.2,2),l=0.,C=0.,d=.04,c=rnd.uniform(0,.1),z=.015,B0=.3)
        r=run(q,30,.01); sh=shape(r['path'])
        for k,lg in (('dn1',math.log(2.25)),('dn2',math.log(4))):
            if sh.get(k): w=max(w,lg/(q['a']+q['c'])/sh[k])
    print(f'  no loans, no units, 120 markets: largest (bound ln(ratio)/(a+c))/(time found) {w:.3f} (must be <= 1)')
def part6():
    print('6. THE LINE l(P+Ul)=P: price and stock just before the largest month of M and others, and the closed forms')
    for l,s in ((.8,.1),(.8,.3),(.7,.2)):
        Pb=l*(1-s)/(2*l-1); print(f'  l {l} s {s}: P_b {Pb:.4f} l(P+U)/P {l*(2*Pb-1+s)/Pb:.6f} debt there {l*Pb*(Pb-1+s):.5f} C_fold {Cf(l,s):.5f}')
    for l in (.7,.8,.9):
        for s in (.1,.2,.3):
            C=Cf(l); h=C/l; Pc=((1-s)+math.sqrt((1-s)**2+4*h))/2; Uc=Pc-1+s; Ub=(1-l)*(1-s)/(2*l-1); Ul=max(0,2*Ub-Uc); print(f'  no run, C=C_fold(0), l {l} s {s}: breaks at P {Pc:.3f} lands {1+Ul-s:.3f}')
# '41' is the second line of part 4 alone, so that lines can run side by side
for i in (sys.argv[1:] or '123456'): (part4(int(i[1])) if len(i)==2 else globals()['part'+i]()); print(f'   [{time.time()-T0:.0f} s]',flush=True)
