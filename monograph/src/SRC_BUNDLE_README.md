# Edition v38.0 LaTeX Source Bundle

Self-contained, public-push-ready LaTeX source bundle for:

**The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency (Edition v38.0)**  
Author: Sebastian Sonntag

## Contents

54 LaTeX source files (no `.aux`, `.log`, `.out`, `.toc`, `.pdf`, reports, or scratch files):

- `main.tex` (master document)
- `main_v380.bbl` (pre-generated bibliography, included via `\input{main_v380.bbl}`)
- `chapters/*.tex` (52 referenced chapter, section, front-matter, and appendix files, including `chapters/front_notation_table.tex`, which is included from `chapters/00_front_and_intro.tex`)

No external figures, `.bib` files, or custom `.sty` files are required; only standard TeX Live 2025 packages (`inputenc`, `fontenc`, `lmodern`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `longtable`, `array`, `xcolor`, `enumitem`, `natbib`, `hyperref`) are used.

## Build Instructions

From the bundle root directory (or a clean temporary copy of it):

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

### Verified Build Output

- Passes: 3 (with TeX Live 2025 `pdflatex`)
- Exit code: `0`
- Errors: `0`
- Undefined control sequences: `0`
- Undefined references or citations: `0`
- Multiply-defined labels: `0`
- Output: `main.pdf` (711 pages, 4,608,163 bytes)

## Hygiene Verification

All 54 source files were scanned prior to packaging:

- Local absolute path leaks: `0`
- Internal working tags and unchecked-item markers: `0`
- Em dashes (U+2014 and standalone `---`): `0`

## SHA-256 Manifest

```text
6ff09de55ae0986b37da5a2eb343c10d2a71c1e824e73335dde9cb87039cac6d  ./chapters/00_front_and_intro.tex
6d0ee78d13a343eaa00b7176c14b9ec65d9cd2c01ab6373397733826bea842ca  ./chapters/02_law1_cost_of_info.tex
b64fa53aa80e36715360e7d023ade57c53bef9677bcb13af1ed75fc2eb4569ee  ./chapters/03_law2_noise_floor.tex
33e20153c703276c445f4e8377cefc25b189eadf132da287ef89bc605860ad13  ./chapters/04_law3_strategic_and_disclosure.tex
92cacd6650077436f7266d7d288b7394374c33497131271de0648ea42eb83ebc  ./chapters/05_law4_capacity_and_cetin.tex
f73687fb78b7cf06eac9e21e954c1fa7ba4ba38a4d8cc578167989aba2cc9926  ./chapters/06_verification_timing.tex
4522b13b0a7b933da9405254c20d1c8a6c969810297beaa2dcc2f07089195e17  ./chapters/07_mechanism_and_fragility.tex
f11ac1d7de24e9f65cb874138e1f1fda8d05e91466db852b9f1554f54428674c  ./chapters/08_empirical_diagnostics.tex
c7eb1776524ea8c4907f49aed620aef4eb2c0eaf1cec3e14eb85113eccff17a0  ./chapters/09_lean_and_boundary.tex
cb260dfc29b34c02847288c24bfc0785eb5d8371f0a273f3e0ad88f7f1427881  ./chapters/10_open_problems_and_refs.tex
0d1dc4991394c36c482a6c0ba8ea225d49b9d4067972c54a331215beca882b6f  ./chapters/11_joint_budget_theorem.tex
e92ffd7cf2b2a49619f77f416d4700bb33416d42801b659cb55ac71581d21980  ./chapters/12_beyond_linear_law3.tex
dae5b6e86defd256d4cd67fa452b519d44456d5709db9db47e6398d47bb6b40f  ./chapters/13_dynamic_capacity.tex
18010c0f1ed50bbe9d1b956bdbcfda0aa0b6669cf53e0076fafb82a9d80d070e  ./chapters/14_jump_noise_and_multimark.tex
057562040367abd92d496fc3ac1cd041ff905c4fd9128024ceb1b5f41dc593aa  ./chapters/15_prereg_empirical_protocol.tex
c4787fedcad2dbe941622e4c01c78d3f39e121070e6cccd7907311b3ca87384f  ./chapters/16_nongaussian_law3.tex
453408c4f2fe60aa822176111f759dff5873614a4514d2f3cbbe2bf5db99d07b  ./chapters/17_identification_map.tex
396414490b69c9d85109b760ddc2fb58afad87a19217dd48444169cf24e156af  ./chapters/app_audit_bond.tex
e0ca906907d6de246f5a7c64a0da8db3342a9ff223b5543ca0bc18b9d1271e68  ./chapters/app_audit_transfer.tex
da6b3a73ad9327bff8cb314cd5839b932b5c26d28bdbfc6998e6be20a8101661  ./chapters/app_binary_d4.tex
c36f9ff5c8d138b33078b95bd6fce407e0e80123757397dcd1286b097a7ebe7b  ./chapters/app_binary_n1_exact.tex
168e9eb5e7b46e8f5edb12149f351c06248704bc15eb577fb506f3f682b5a69a  ./chapters/app_complements_a.tex
6d64d4529fd9d5310bd729334ff0877485322e0b99b6e09c5f93720cb00883f5  ./chapters/app_complements_b.tex
9c82128a56d84156b6d4d535f2ec397352c26473c4db9ded6db2ec778b534294  ./chapters/app_delta_cs.tex
cfa0a0f975738beb324c952fb0eae12e596667c8d1889e4fd65196f927e22aa5  ./chapters/app_filter_linear.tex
edcc5ff5f14598119e2711ecb3095e42645106e74a4c9645a0cf811b0a9f6661  ./chapters/app_filter_reg.tex
61fe8043b6fb161514a8c4ac7e86dff05193bcb6e175cf506073a4eec7bccf63  ./chapters/app_hidden_entry.tex
86614beeb72a9d5dbd9bc697a52e9eb27857882c1b479d8e712c7decc0dfb4dc  ./chapters/app_law4.tex
45ca7af2be5890b7a2ade6ce15ab6dd5848eadb705f8b583d7979e0df8b8dc71  ./chapters/app_nongaussian_limits.tex
887203c64b3105b5f465e6394c38eb86a30e07a2446576278024c8d79debde03  ./chapters/app_nonlinear_uniqueness.tex
e0109b9a686afa77244155ce5d2dc84516c7425567b5531b3a329aaca14f15b0  ./chapters/app_nu_dynamic.tex
3ecf22c9ccb54b69550c8d4a251397e7123be59da5624788a8684c9a9e446226  ./chapters/app_nu_macro.tex
a88ff4cf83ae495574aaecad1a6a606254272849f72c1bcdcac69f03277c25b9  ./chapters/app_nu_mt.tex
39add9c19e27c0074efe0f88d2d4bfbff1b53fabcd1ce51c4e42424eda369799  ./chapters/app_secret_audit.tex
73a4334228e0ba8157ed1771c65a113a1ad4c3be0eb49a65c9aa8b96205097b1  ./chapters/app_supplement.tex
c8ffd2860de7203197b0f2b0b293b55c41604ae3f82dd71f43d48bb04a79a12d  ./chapters/front_notation_table.tex
165f43860e9e455d6fc9f26c96b996202b502414e4c1a95be1e5ca138f94ce9c  ./chapters/part_companion_note.tex
fd3896687458779874029b02956c2f611009d267dfa3e514f559b72b258e5140  ./chapters/sec_four_laws.tex
487a042c632fa5d870e3fa175deaaa9076d26a8c38d04f75bba6194472e34909  ./chapters/sec_joint_budget_solved.tex
c7f5299f28c6e17339f717df0abf19fa18db1caa0b3a932e0ccc274976c6b5a8  ./chapters/sec_joint_indep.tex
749d0319cbff3708f3f969ad52079cf31f9d4270387c5675e4f9c9d98edf0169  ./chapters/sec_joint_mono_comp.tex
c3eb15c96660753b343f2cca7aab5937e08ffdc116536e9b5d57d85c01bfb714  ./chapters/sec_law1_dynamic.tex
e0e66f090a1d7a8bf0615722f22f6b0d08972b953a2538c2e1ec4e7337c0f4c5  ./chapters/sec_law1_primitives.tex
489864fa69a37b17d986dbf1a4d37f0aa24ff80332b1954acd3cebe4ac484ccd  ./chapters/sec_law1_verification.tex
0d9aa218b5c1ff14417d5f13fcaaac283fa45d1f821e6d3b8b6a417491fe95ef  ./chapters/sec_law3_hidden_floor.tex
fdf8ff2fe952beb33e371e594cc0a91b57cb1e4678aa31dd34e4bfdbb1a46338  ./chapters/sec_law4_adaptive.tex
9c0c447872ce1919c1f6c0bc72649c813aa7e81cab11ae6cf716f7f6c693a36e  ./chapters/sec_law4_clockless.tex
7c770412d12c2fbee2eb7733ab0a3193ccc765a2f83d5184f1db2a31bf74345e  ./chapters/sec_law4_gauss_floor.tex
50ad7feea674fd181f975b38aae249b96fc80f7f7fa3a027bd4e6914af1c497c  ./chapters/sec_law4_reg_ceil.tex
6c8329407a78782e0a7d42f4b585571d304fca3832785d8c7980bbd83bcad854  ./chapters/sec_law4_tau0.tex
d326c8dc95850a67ecd828d8c793fdb781680ad5f48289b29e5844f5aa6039ec  ./chapters/sec_monopoly_laws.tex
b909df037eabb4b46dfe139a53a38dc39a3c6cb248a1a4955f9764614bcbcde4  ./chapters/sec_rent_descent.tex
1cba4eb25798f5518aaeb6562b0acefc230458de86853ca975d13461b0754f91  ./main.tex
5d963c44a7cefeb79d3432819cd26107c2933d47fcc6a75f7dfcc08cac8dbeb3  ./main_v380.bbl
```
