"""Section 6 of work 6: the steps of the derivation V ~ 2k+Sigma sqrt(2gk/a^3), tested on the steady middle of hold.c (noise 1)."""
import subprocess,re,math,os,tempfile
from concurrent.futures import ThreadPoolExecutor
src=os.path.join(os.path.dirname(os.path.abspath(__file__)),'hold.c')
exe=os.path.join(tempfile.mkdtemp(),'hold'); subprocess.run(['cc','-O3','-o',exe,src,'-lm'],check=True)
def run(c):
    g,T,S,H,n=c; o=subprocess.run([exe]+[str(x) for x in(g,T,1,S,H,n,.12,300)],capture_output=True,text=True).stdout
    f=lambda p:float(re.search(p,o)[1]); V,k,rho,U=f(r'V ([\d.]+)'),f(r'k\* ([\d.]+)'),f(r'corr ([\d.-]+)'),f(r'Eu2 ([\d.e-]+)')
    A,B=map(float,re.search(r'ABC ([\d.-]+) ([\d.-]+)',o).groups()); al,th=T*A,-B; h=T*rho*math.sqrt(V*U); z=T*T*U; G=math.sqrt(S-2*V)
    return (f"g={g} cap={T} Sigma={S}: k={k:.5f} V={V:.5f} | al*h-th*z={al*h-th*z:.4f} (of {al*h:.2f}) | h={h:.4f} G/a={G:.4f} | G(1+th/a)/al={G*(1+th)/al:.5f}"
     f" | G/(2cap)={G/2/T:.5f} | theta={th:.3f} formula {S*math.sqrt(g/(2*k)):.3f} | V formula {2*k+S*math.sqrt(2*g*k):.5f}")
with ThreadPoolExecutor() as e:
    for l in e.map(run,[(1,30,1,60,20000),(.1,25,1,100,30000),(.01,17.7,.5,300,45000),(.01,35,2,300,90000)]): print(l)
