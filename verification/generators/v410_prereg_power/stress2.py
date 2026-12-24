import json, numpy as np
from multiprocessing import Pool
import armT_sim as s
if __name__ == "__main__":
    t = [("stress_level", S, 0.0, c, dict(m_base=mb), 20000) for S in (2400,) for mb in (1.1, 1.25) for c in (0.5, 1.0)]
    seeds = np.random.SeedSequence(s.SEED + 2).spawn(len(t))
    with Pool(4) as p:
        r = p.map(s.run_cell, [a + (b,) for a, b in zip(t, seeds)], chunksize=1)
    json.dump(r, open("stress2.json", "w"), indent=1)
    for x in r:
        print(x["extra"], x["c"], x["a0.025"]["reject_iut"], x["a0.025"]["confirmed_iut"], x["a0.0125"]["reject_iut"])
