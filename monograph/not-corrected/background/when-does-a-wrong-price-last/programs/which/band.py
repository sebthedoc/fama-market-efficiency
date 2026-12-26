"""How far apart are 'an ending path exists from the rest' and 'the average rule leaves the end'? For each market: the largest y with an ending path from the
resting share, and the y at which the border of the average rule is 0. Between the two both paths exist; the rule is only necessary for lasting, so there the end may still win (see today.py). a=v=1, k/y=e0 fixed."""
from multiprocessing import Pool
from border import Z0
from chosen import ends
def cut(f,lo,hi,n=11):
    for _ in range(n):
        m=(lo+hi)/2
        if f(m): lo=m
        else: hi=m
    return (lo+hi)/2
def one(c): return c,cut(lambda y:ends(*c,y),.002,.6),cut(lambda y:Z0((*c,y))[0]>0,.002,.6)
if __name__=="__main__":
    with Pool(4) as P:
        for c,p,r in P.imap(one,[(.5,4,.19),(.5,4,.3),(.5,6,.15),(.7,5,.1),(.9,3,.1),(.5,4,.5),(.5,8,.2),(.7,5,.15),(.5,6,.4)]): print(c,"largest y with an ending path %.4f | the rule leaves the end up to y = %.4f"%(p,r),flush=True)
