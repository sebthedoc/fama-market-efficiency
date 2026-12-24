# Simulated power analysis of the analysis plan (Part 9)
Simulated data only. numpy 2.5.5, scipy 1.18.1.
- power_sim.py, pipeline_template.py: first version; generators and estimator used by the later ones.
- power_v2.py: arm D under the bound of Theorem DR6; results/power_v2_results.json. Source recovered from the results file; its digest and those of the two files above agree with the ones stored there.
- armT_sim.py, stress2.py, make_out.py: arm T with the comparison leg; results/armT_power_v2.json.
- delta_sweep.py: verdicts for other smallest effects; results/delta_sweep.json (paths changed for this folder).
- reproduce.py: reruns single stored cells from their seeds and requires equality. A full rerun of arm D takes about 90 minutes on four processes.

Two limits of power_v2.py, which is distributed exactly as run (its digest is stored in the results file):
- Its conditions are assert statements. Under python -O they are dropped, so run it without -O.
- Before simulating, it compares with power_results_v1.json, the results of the first version of the simulation. That file is not distributed, so power_v2.py does not start from this folder as it stands. reproduce.py reruns stored cells without it.

make_out.py cannot be run from this folder. It copies the tables of the first arm from an earlier working note that is not distributed. Its product, results/armT_power_v2.json, is distributed; armT_sim.py and stress2.py run and write armT_sim_raw.json and stress2.json.

The self-test of pipeline_template.py and its option --input need pandas, which is not in the requirements.
