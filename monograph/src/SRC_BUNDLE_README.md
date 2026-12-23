# LaTeX Source Bundle: The Price of Being Right (Edition v36.0)

Self-contained, public-push-ready LaTeX source bundle for the Edition v36.0 monograph:
*The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency*.

## Contents

- `main.tex`: Top-level document (`book`, 11pt, oneside, `lmodern`, `natbib`, `hyperref`).
- `main_v360.bbl`: Pre-compiled bibliography, included directly via `\input{main_v360.bbl}`. No separate `bibtex` pass is required.
- `chapters/*.tex`: 44 chapter and appendix source files (43 included directly from `main.tex`; `chapters/front_notation_table.tex` is included from `chapters/00_front_and_intro.tex`).
- Build artifacts (`.aux`, `.log`, `.out`, `.toc`, `.pdf`), reports, notes, and scripts are intentionally excluded.

## Build Instructions

Requires a standard TeX Live distribution (verified with TeX Live 2025 `pdflatex`). Run from the bundle root (or a clean copy of this directory):

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

Three passes resolve the table of contents, cross-references, and `hyperref` bookmarks.

## Verification Summary

- Clean isolated 3-pass `pdflatex` build: exit status `0` on all 3 passes.
- Output: `main.pdf`, **630 pages**, **4,107,841 bytes**.
- Diagnostics: **0** errors, **0** undefined references, **0** undefined citations, **0** multiply-defined labels, `main.out` converged (`File main.out has not changed`).
- Hygiene scan across all 46 source files:
  - Local user paths: 0 hits
  - Internal process markers: 0 hits
  - Draft verification tags: 0 hits
  - Em dashes (`U+2014` and triple-hyphen sequences): 0 hits

## SHA-256 Manifest

```text
dabdad9d7e92b893367eca451ccf9418dfbe5d59202a233230176657bb8b0bd6  main.tex
09e74829d33662aa55fbd3036c860eafd70451d447a99a42be29504996103099  main_v360.bbl
d1de71e55efd8f447836ec580d4a48e44b03daf10d4d8f02853e51232c5cdbc7  chapters/00_front_and_intro.tex
adce61d832df158517bd94ba760408f0d36cd260baba02744983e4c793c920a9  chapters/02_law1_cost_of_info.tex
b64fa53aa80e36715360e7d023ade57c53bef9677bcb13af1ed75fc2eb4569ee  chapters/03_law2_noise_floor.tex
33e20153c703276c445f4e8377cefc25b189eadf132da287ef89bc605860ad13  chapters/04_law3_strategic_and_disclosure.tex
68259938f27dbb379eefc29fdbf22b2ce9e55ca994b79113eb6f34a9bf22065a  chapters/05_law4_capacity_and_cetin.tex
f73687fb78b7cf06eac9e21e954c1fa7ba4ba38a4d8cc578167989aba2cc9926  chapters/06_verification_timing.tex
4522b13b0a7b933da9405254c20d1c8a6c969810297beaa2dcc2f07089195e17  chapters/07_mechanism_and_fragility.tex
f11ac1d7de24e9f65cb874138e1f1fda8d05e91466db852b9f1554f54428674c  chapters/08_empirical_diagnostics.tex
e752e8969777f79871470cc3fddcd15eb887f90db0da9df69f04159c4ca6463b  chapters/09_lean_and_boundary.tex
3661a1f673a77c62c209bb0368accfacf2dac50930ed7953fc55b176912a52a0  chapters/10_open_problems_and_refs.tex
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
80755b4a6405d34b1690cbf3413fc04764dc58525525d2fd69633480ca2d09c6  chapters/app_complements_a.tex
6d64d4529fd9d5310bd729334ff0877485322e0b99b6e09c5f93720cb00883f5  chapters/app_complements_b.tex
9c82128a56d84156b6d4d535f2ec397352c26473c4db9ded6db2ec778b534294  chapters/app_delta_cs.tex
cfa0a0f975738beb324c952fb0eae12e596667c8d1889e4fd65196f927e22aa5  chapters/app_filter_linear.tex
edcc5ff5f14598119e2711ecb3095e42645106e74a4c9645a0cf811b0a9f6661  chapters/app_filter_reg.tex
61fe8043b6fb161514a8c4ac7e86dff05193bcb6e175cf506073a4eec7bccf63  chapters/app_hidden_entry.tex
186c9b7c4e1edfab524e2e2da7128ad2c5f70397c82901a7239f96452b33117c  chapters/app_law4.tex
45ca7af2be5890b7a2ade6ce15ab6dd5848eadb705f8b583d7979e0df8b8dc71  chapters/app_nongaussian_limits.tex
887203c64b3105b5f465e6394c38eb86a30e07a2446576278024c8d79debde03  chapters/app_nonlinear_uniqueness.tex
e0109b9a686afa77244155ce5d2dc84516c7425567b5531b3a329aaca14f15b0  chapters/app_nu_dynamic.tex
3ecf22c9ccb54b69550c8d4a251397e7123be59da5624788a8684c9a9e446226  chapters/app_nu_macro.tex
a88ff4cf83ae495574aaecad1a6a606254272849f72c1bcdcac69f03277c25b9  chapters/app_nu_mt.tex
39add9c19e27c0074efe0f88d2d4bfbff1b53fabcd1ce51c4e42424eda369799  chapters/app_secret_audit.tex
73a4334228e0ba8157ed1771c65a113a1ad4c3be0eb49a65c9aa8b96205097b1  chapters/app_supplement.tex
c8ffd2860de7203197b0f2b0b293b55c41604ae3f82dd71f43d48bb04a79a12d  chapters/front_notation_table.tex
165f43860e9e455d6fc9f26c96b996202b502414e4c1a95be1e5ca138f94ce9c  chapters/part_companion_note.tex
35dae31915304681994c001e53e822a796590c2ffc49b469be266a84d93ac339  chapters/sec_four_laws.tex
7874eb48274eea685c630b5aebb577bf87eb9566d59b5316ff9c46290e27d497  chapters/sec_joint_budget_solved.tex
a2f40945bf4fdb5cb1ba673164e8df28179f160af5484aee9be65f91c9277af6  chapters/sec_law1_primitives.tex
a040514e517f2df821e3844c0f3512c98ddd5e552dbd298b551a529009661373  chapters/sec_law3_hidden_floor.tex
cf79d2375c948cc6b2e181ebbfdd63f5d63146abb00ae8c73af2f98ee887302d  chapters/sec_law4_adaptive.tex
d326c8dc95850a67ecd828d8c793fdb781680ad5f48289b29e5844f5aa6039ec  chapters/sec_monopoly_laws.tex
b909df037eabb4b46dfe139a53a38dc39a3c6cb248a1a4955f9764614bcbcde4  chapters/sec_rent_descent.tex
```
