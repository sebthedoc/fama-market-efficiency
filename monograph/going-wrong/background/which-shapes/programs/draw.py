import sys; sys.path.insert(0,sys.argv[1])
from engine import draw,NAMES
import numpy as np
q=draw(2000,int(sys.argv[2])); np.savetxt(sys.argv[3],np.array([q[k] for k in NAMES]).T,fmt='%.17g')
