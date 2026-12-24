# Edition v40.0 LaTeX Source Bundle

Self-contained, public-push-ready LaTeX source bundle for:

**The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency (Edition v40.0)**  
Sebastian Sonntag, Tampere University  
Repository: https://github.com/sebthedoc/the-price-of-being-right

## Contents

- `main.tex` (document root)
- `main_v400.bbl` (pre-generated bibliography, 207 entries)
- `chapters/*.tex` (57 chapter, section, front-matter, and appendix files; all referenced from `main.tex` or `chapters/00_front_and_intro.tex`)

Total: 59 source files. No auxiliary build files (`.aux`, `.log`, `.out`, `.toc`), no compiled `.pdf`, no reports, and no scratch files are included.

## Build Command

From this directory (or any clean copy of it), run three passes of `pdflatex` (TeX Live 2025 / pdfTeX 3.141592653-2.6-1.40.27):

```sh
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

No `bibtex` pass is required because `main.tex` inputs the pre-built `main_v400.bbl` directly.

## Verified Build Output

Built in an isolated temporary directory (3 passes of `pdflatex`):

- Exit code: `0`
- Errors: `0`
- Undefined references / citations: `0` / `0`
- Multiply-defined labels: `0`
- Overfull / underfull hbox: `0` / `0`
- LaTeX warnings: `0` (only the `infwarerr` package description line matches the substring `warning` in `main.log`)
- Pages: `769`
- Output size: `4,952,983` bytes

Note: PDF SHA-256 varies across runs because `pdflatex` embeds build timestamps and PDF IDs by default.

## Hygiene Verification

All 59 source files were scanned with zero matches for:

- local home-directory paths
- internal work-process tags
- em dashes (the character and its TeX form)

## License

All written materials, compiled PDFs, and LaTeX source of the monograph are licensed under **CC BY 4.0** (https://creativecommons.org/licenses/by/4.0/). Code and Lean 4 formalizations in the companion repository (`lean/`, `verification/`) are licensed separately under the **Apache License 2.0**.

## SHA-256 Manifest

```text
1d734a3e6465f31efe8d25fa16f1d5febb594785c4d1a79a4377ea7d70e38aa6  main.tex
3c91f49c963386f33de6ed88deecf78452738a816e44a75fe2c8632d0c8b0bc1  main_v400.bbl
d6a68050345dc2cf339d51ef90cd8cbb7807621ffda6a50ea6c5234658c81c68  chapters/00_front_and_intro.tex
6d0ee78d13a343eaa00b7176c14b9ec65d9cd2c01ab6373397733826bea842ca  chapters/02_law1_cost_of_info.tex
b64fa53aa80e36715360e7d023ade57c53bef9677bcb13af1ed75fc2eb4569ee  chapters/03_law2_noise_floor.tex
33e20153c703276c445f4e8377cefc25b189eadf132da287ef89bc605860ad13  chapters/04_law3_strategic_and_disclosure.tex
2ff693861b7251e212aa713333c2357228a5f323a3baa546f394db1c7893ee81  chapters/05_law4_capacity_and_cetin.tex
f73687fb78b7cf06eac9e21e954c1fa7ba4ba38a4d8cc578167989aba2cc9926  chapters/06_verification_timing.tex
4522b13b0a7b933da9405254c20d1c8a6c969810297beaa2dcc2f07089195e17  chapters/07_mechanism_and_fragility.tex
f11ac1d7de24e9f65cb874138e1f1fda8d05e91466db852b9f1554f54428674c  chapters/08_empirical_diagnostics.tex
7ac9e26be1fd99e5fb6a625e7cab53de6a6aa995e637febac0ec284f75e8c2f7  chapters/09_lean_and_boundary.tex
0f42a9b03f37c23a62582ee88479ee6f8d8b7781203eb21cafc59941d2c3633c  chapters/10_open_problems_and_refs.tex
0d1dc4991394c36c482a6c0ba8ea225d49b9d4067972c54a331215beca882b6f  chapters/11_joint_budget_theorem.tex
e92ffd7cf2b2a49619f77f416d4700bb33416d42801b659cb55ac71581d21980  chapters/12_beyond_linear_law3.tex
dae5b6e86defd256d4cd67fa452b519d44456d5709db9db47e6398d47bb6b40f  chapters/13_dynamic_capacity.tex
18010c0f1ed50bbe9d1b956bdbcfda0aa0b6669cf53e0076fafb82a9d80d070e  chapters/14_jump_noise_and_multimark.tex
057562040367abd92d496fc3ac1cd041ff905c4fd9128024ceb1b5f41dc593aa  chapters/15_prereg_empirical_protocol.tex
c4787fedcad2dbe941622e4c01c78d3f39e121070e6cccd7907311b3ca87384f  chapters/16_nongaussian_law3.tex
453408c4f2fe60aa822176111f759dff5873614a4514d2f3cbbe2bf5db99d07b  chapters/17_identification_map.tex
396414490b69c9d85109b760ddc2fb58afad87a19217dd48444169cf24e156af  chapters/app_audit_bond.tex
e0ca906907d6de246f5a7c64a0da8db3342a9ff223b5543ca0bc18b9d1271e68  chapters/app_audit_transfer.tex
da6b3a73ad9327bff8cb314cd5839b932b5c26d28bdbfc6998e6be20a8101661  chapters/app_binary_d4.tex
c36f9ff5c8d138b33078b95bd6fce407e0e80123757397dcd1286b097a7ebe7b  chapters/app_binary_n1_exact.tex
2f7b5ca40c07fdf78d19f38939a0e378dfeef5d7d206d4e566fdf7cc26984577  chapters/app_complements_a.tex
6d64d4529fd9d5310bd729334ff0877485322e0b99b6e09c5f93720cb00883f5  chapters/app_complements_b.tex
9c82128a56d84156b6d4d535f2ec397352c26473c4db9ded6db2ec778b534294  chapters/app_delta_cs.tex
cfa0a0f975738beb324c952fb0eae12e596667c8d1889e4fd65196f927e22aa5  chapters/app_filter_linear.tex
edcc5ff5f14598119e2711ecb3095e42645106e74a4c9645a0cf811b0a9f6661  chapters/app_filter_reg.tex
61fe8043b6fb161514a8c4ac7e86dff05193bcb6e175cf506073a4eec7bccf63  chapters/app_hidden_entry.tex
86614beeb72a9d5dbd9bc697a52e9eb27857882c1b479d8e712c7decc0dfb4dc  chapters/app_law4.tex
45ca7af2be5890b7a2ade6ce15ab6dd5848eadb705f8b583d7979e0df8b8dc71  chapters/app_nongaussian_limits.tex
887203c64b3105b5f465e6394c38eb86a30e07a2446576278024c8d79debde03  chapters/app_nonlinear_uniqueness.tex
e0109b9a686afa77244155ce5d2dc84516c7425567b5531b3a329aaca14f15b0  chapters/app_nu_dynamic.tex
3ecf22c9ccb54b69550c8d4a251397e7123be59da5624788a8684c9a9e446226  chapters/app_nu_macro.tex
a88ff4cf83ae495574aaecad1a6a606254272849f72c1bcdcac69f03277c25b9  chapters/app_nu_mt.tex
18700dc427cf16e49b378a6038804b8f2395e657165ea8fe9a53b7b2d76b278c  chapters/app_secret_audit.tex
73a4334228e0ba8157ed1771c65a113a1ad4c3be0eb49a65c9aa8b96205097b1  chapters/app_supplement.tex
c8ffd2860de7203197b0f2b0b293b55c41604ae3f82dd71f43d48bb04a79a12d  chapters/front_notation_table.tex
165f43860e9e455d6fc9f26c96b996202b502414e4c1a95be1e5ca138f94ce9c  chapters/part_companion_note.tex
fd3896687458779874029b02956c2f611009d267dfa3e514f559b72b258e5140  chapters/sec_four_laws.tex
ef5705b8bc469f8c14ad353c420d346c59827f4b45f1417ce600d5d0530b38f2  chapters/sec_joint_budget_solved.tex
5b37150ce70e1b6e3cac7fddc89e47d29b8b43b1ac22d107c0228301955ca296  chapters/sec_joint_indep.tex
649365f4df64dd567ca793b0b77f5a3392a438c397c93f6462fe1a4e644a5b45  chapters/sec_joint_indep_generic.tex
04f2cfb590ea548bca7d852bf4f8663440b5702af3f2c6a531e25c5b90132468  chapters/sec_joint_mono_comp.tex
68c88fe4285b4910b44a97ba37cd77d10662ffb3f21364dde59c48a0d4d47a82  chapters/sec_joint_moving_rt.tex
c3eb15c96660753b343f2cca7aab5937e08ffdc116536e9b5d57d85c01bfb714  chapters/sec_law1_dynamic.tex
e0e66f090a1d7a8bf0615722f22f6b0d08972b953a2538c2e1ec4e7337c0f4c5  chapters/sec_law1_primitives.tex
4cbfb2475f812220a3ca01cdcbbb0536b4dab39632e4f919930f263d7dd3ddd7  chapters/sec_law1_verification.tex
0d9aa218b5c1ff14417d5f13fcaaac283fa45d1f821e6d3b8b6a417491fe95ef  chapters/sec_law3_hidden_floor.tex
fdf8ff2fe952beb33e371e594cc0a91b57cb1e4678aa31dd34e4bfdbb1a46338  chapters/sec_law4_adaptive.tex
e8d328586f24a5083048621854835c8daa204a0bc5553f37cd06c6310efedfef  chapters/sec_law4_clockless.tex
55aec8495fa547d83f76aefcc30138fe04ab06cc059b7971bf44e08296a79305  chapters/sec_law4_decoy_floor_ic.tex
5faf2f5de70ceb0d49769281d7723dabbc4d799c2ec4510b30d4a39428892d8c  chapters/sec_law4_eq_floor.tex
4d420d8701695a4a349a4f0878964e9d74cd4e9167b95d54c8370ff91e6abd00  chapters/sec_law4_fc_bifurcation.tex
484ac07a3701add80438072560be40810ac6b1a0f32a2ad56e4546bc7d8cb93f  chapters/sec_law4_gauss_floor.tex
64bf44d30487fec4edc551232dba86d1e67d3b7a9247a0bde8036e26425bd2be  chapters/sec_law4_reg_ceil.tex
c02448eab6d9442c4e6999e6306f1eea33fb8821da1ce563c8fa4d7ff9f78424  chapters/sec_law4_tau0.tex
d326c8dc95850a67ecd828d8c793fdb781680ad5f48289b29e5844f5aa6039ec  chapters/sec_monopoly_laws.tex
b909df037eabb4b46dfe139a53a38dc39a3c6cb248a1a4955f9764614bcbcde4  chapters/sec_rent_descent.tex
```
