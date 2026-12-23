"""Club benchmark at Delta=0.01, same grid, for like-for-like comparison with the desk game."""
import json
from desks import GRID
from prop_fine import econ
rows = []
for sig, k, chi in GRID:
    E = econ(sig, k, chi)
    ent = E.entry()
    if ent['N'] == 0:
        rows.append(dict(sig=sig, k=k, chi=chi, N=0)); continue
    N, e = ent['N'], ent['eq']
    VJ, VJb = E.floor(N * E.f), E.floor(N * ent['u'])
    rows.append(dict(sig=sig, k=k, chi=chi, N=N, s=ent['s'], g=e['g'], V=e['V'], r=e['V'] / VJ, rb=e['V'] / VJb))
    print(rows[-1], flush=True)
json.dump(rows, open('results_club_fine.json', 'w'), indent=1, default=float)
