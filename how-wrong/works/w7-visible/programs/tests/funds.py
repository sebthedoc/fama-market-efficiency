"""Closed-end funds, Flynn (2005), Table IV: yearly gain on the gap by size of discount, gross of costs.
Mean and standard deviation of the monthly hedged return, number of months. Prints yearly gain, s.e. (months independent), gain over own yearly risk."""
import math
rows=[(12.5,175,.72,1.98),(17.5,164,.93,2.65),(22.5,147,1.98,3.54),(27.5,99,2.60,5.92),(32.5,56,3.47,7.18)]
lim=math.sqrt(2*3*.034)
print('limit on gain over yearly risk at gamma=3, bill 3.4 per cent: %.2f'%lim)
for d,n,m,s in rows: print('discount %.1f: gain %.1f a year, s.e. %.1f, gain/risk %.2f'%(d,12*m,12*s/math.sqrt(n),m/s*math.sqrt(12)))
