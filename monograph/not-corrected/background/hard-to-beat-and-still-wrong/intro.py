"""Numbers of Sections 1 to 3 that are not in law.py. python3 intro.py > intro.out"""
from math import sqrt
V0=900.  # squared per cent: the public alone is wrong by 30
print('one of ten equal independent parts, typical size', round(sqrt(V0/10),2))
for lead in (10.,9.): print('lead that pays the rent',lead,'| 2k',lead**2,'| V0/m',V0/10,'| somebody comes:',lead**2<V0/10,'| who knows all: pay before rent over rent',round(V0/lead**2,1))
print('pay before rent of somebody ahead by 1 per cent, per unit of capacity', .5*1**2, 'rent', 1/2)
# Anna and Bo: value 100+6-3; each guesses the other part
a,b=6,-3; ga,gb=-5,2.5
print('true',100+a+b,'Anna',100+a+ga,'Bo',100+gb+b,'| push if each traded on her part',a+b,'| push on the leads',(a+ga)+(b+gb),'| ratio',(a+b)/((a+ga)+(b+gb)))
