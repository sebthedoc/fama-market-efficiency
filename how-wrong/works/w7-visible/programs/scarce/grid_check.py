# peak rate, ample rate and largest risk of the table in the text on two grids; argv: phi
import sys,numpy as np
from pde import march
p=float(sys.argv[1])
for n in(141,281):
    a,F,S,R,m,g=march(.05,[p],n=n)[p];k=a<60;i=np.argmax(R*k)
    print("phi",p,"grid",n,"peak %.4f at a %.2f"%(R[i],a[i]),"ample rate %.4f"%R[-40],"max S %.4f"%S.max(),flush=True)
