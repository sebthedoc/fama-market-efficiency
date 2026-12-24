"""Moving-window filter against the original fixed-lattice filter latfilt.c on the same path."""
import sys, time, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import scan, ref_driver
if __name__ == '__main__':
    for a, M, L, G in ((0.25, 20, 1.15, 8.0), (0.10, 20, 1.5, 14.0)):
        t = time.time(); w = scan.run(a, M, L, 100.0, 7, burn=20.0); t1 = time.time() - t
        ref_driver.A = a
        t = time.time(); o = ref_driver.run(L, M, 100.0, 2.5e-4, 7, 0.0125, G, nblk=60, burn=20.0, v0=1 / (2 * a))[0]; t2 = time.time() - t
        for r in (1, 2, 4):
            n = min(len(w[r]), len(o[r]))
            print('a=%.2f step %dh: max block difference of c %.2e, v %.2e, rent %.2e' % (
                a, r, *[np.abs(w[r][:n, i] - o[r][:n, i]).max() for i in (0, 2, 3)]))
        print('seconds: window %.1f, original %.1f' % (t1, t2))
