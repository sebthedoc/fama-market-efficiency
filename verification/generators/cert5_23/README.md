# Programs of Certificate 8.23

The certificate takes as given the output of two programs:

    python3 remainder_823.py --slope-program verify_slope_823.py

runs the slope program `verify_slope_823.py` and then bounds the remainder (about a minute and a half; output
`remainder_823.out`). Exit code 0 only if every check passes; stops under `python -O`.

`verify_g5_loc_band_repaired.py` is the verifier of earlier editions. It gives weaker numbers and is not used by the
certificate: its bounds on the remainder have no written derivation and leave out terms of second order. The copy in `verification/`, one level above the certificate folders, and its saved result `w143_g5_loc_band_repaired.json` have a field `repaired_from`; its value is an old internal path without meaning for the reader.
