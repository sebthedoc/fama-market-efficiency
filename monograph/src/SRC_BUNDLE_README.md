# Edition v40.1 LaTeX Source Bundle

Self-contained, public-push-ready LaTeX source bundle for:

**The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency (Edition v40.1)**  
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
- Output size: `4,955,305` bytes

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
1a340cd51bc89593968a15c76a6140822c0093d43eba5cb52613414ff4b1065c  main.tex
3c91f49c963386f33de6ed88deecf78452738a816e44a75fe2c8632d0c8b0bc1  main_v400.bbl
5bfff02d56bf7078ef409a6fdba1417962bbbb81aca55ae5ea49e06fae14f454  chapters/00_front_and_intro.tex
1cc29bfb27cc400fcadfd61379b27c3a691b2a0462566b735a5da5c980594057  chapters/02_law1_cost_of_info.tex
b64fa53aa80e36715360e7d023ade57c53bef9677bcb13af1ed75fc2eb4569ee  chapters/03_law2_noise_floor.tex
e6c96ecc892cf89c396d09835cdf7fe07c64fa024d32401b2fd73de2881cc601  chapters/04_law3_strategic_and_disclosure.tex
2ff693861b7251e212aa713333c2357228a5f323a3baa546f394db1c7893ee81  chapters/05_law4_capacity_and_cetin.tex
f73687fb78b7cf06eac9e21e954c1fa7ba4ba38a4d8cc578167989aba2cc9926  chapters/06_verification_timing.tex
4522b13b0a7b933da9405254c20d1c8a6c969810297beaa2dcc2f07089195e17  chapters/07_mechanism_and_fragility.tex
f11ac1d7de24e9f65cb874138e1f1fda8d05e91466db852b9f1554f54428674c  chapters/08_empirical_diagnostics.tex
d9a8fe729cd75883031e8970f6fb18541efa4c419cc71a66e7063137fd6f2fa2  chapters/09_lean_and_boundary.tex
194d11898acba650f5151ec220009d88ce3123da20568bd5a7cb7104a83db6c9  chapters/10_open_problems_and_refs.tex
ef09db6c58e039db68fc7393f8dde39ec7d01b09648e241ae92c9c8fa0a1b4ab  chapters/11_joint_budget_theorem.tex
e92ffd7cf2b2a49619f77f416d4700bb33416d42801b659cb55ac71581d21980  chapters/12_beyond_linear_law3.tex
4d9482797745c4c0efc81d443ab9516cc48118ca93569202390e94f139ed723e  chapters/13_dynamic_capacity.tex
18010c0f1ed50bbe9d1b956bdbcfda0aa0b6669cf53e0076fafb82a9d80d070e  chapters/14_jump_noise_and_multimark.tex
0e614241cb807db37a3cf68db41c395e8094de306cc978f312e9a21bcff6fe66  chapters/15_prereg_empirical_protocol.tex
c4787fedcad2dbe941622e4c01c78d3f39e121070e6cccd7907311b3ca87384f  chapters/16_nongaussian_law3.tex
453408c4f2fe60aa822176111f759dff5873614a4514d2f3cbbe2bf5db99d07b  chapters/17_identification_map.tex
ce1e247027b0af725bd3ede5087ccf2bd504ad697b57da1cd0a6030bc44a8092  chapters/app_audit_bond.tex
e0ca906907d6de246f5a7c64a0da8db3342a9ff223b5543ca0bc18b9d1271e68  chapters/app_audit_transfer.tex
da6b3a73ad9327bff8cb314cd5839b932b5c26d28bdbfc6998e6be20a8101661  chapters/app_binary_d4.tex
c36f9ff5c8d138b33078b95bd6fce407e0e80123757397dcd1286b097a7ebe7b  chapters/app_binary_n1_exact.tex
aae0d3cdd579fa49fdfb2b1b4b57326ec0e68218af92dc93bd4ba9c89c526bbf  chapters/app_complements_a.tex
6d64d4529fd9d5310bd729334ff0877485322e0b99b6e09c5f93720cb00883f5  chapters/app_complements_b.tex
9c82128a56d84156b6d4d535f2ec397352c26473c4db9ded6db2ec778b534294  chapters/app_delta_cs.tex
cfa0a0f975738beb324c952fb0eae12e596667c8d1889e4fd65196f927e22aa5  chapters/app_filter_linear.tex
85edf7bc8e9b1b6d9cc2f91dff13a9704ffea856fe0032dd877f87aaf58a90f0  chapters/app_filter_reg.tex
61fe8043b6fb161514a8c4ac7e86dff05193bcb6e175cf506073a4eec7bccf63  chapters/app_hidden_entry.tex
5c4c5c442d89df8e42ada85856700b0e227518ff52c91925e23bcb135c1d7f01  chapters/app_law4.tex
45ca7af2be5890b7a2ade6ce15ab6dd5848eadb705f8b583d7979e0df8b8dc71  chapters/app_nongaussian_limits.tex
2909b9cc5ce71667f3652cee056728f842f386963057058c86eede6994a2cd01  chapters/app_nonlinear_uniqueness.tex
e0109b9a686afa77244155ce5d2dc84516c7425567b5531b3a329aaca14f15b0  chapters/app_nu_dynamic.tex
3ecf22c9ccb54b69550c8d4a251397e7123be59da5624788a8684c9a9e446226  chapters/app_nu_macro.tex
a88ff4cf83ae495574aaecad1a6a606254272849f72c1bcdcac69f03277c25b9  chapters/app_nu_mt.tex
a3c98038199077bb4d4ed31f1c1245aa100f70f2e7bdee6b9256cc3ef758b1b5  chapters/app_secret_audit.tex
73a4334228e0ba8157ed1771c65a113a1ad4c3be0eb49a65c9aa8b96205097b1  chapters/app_supplement.tex
c8ffd2860de7203197b0f2b0b293b55c41604ae3f82dd71f43d48bb04a79a12d  chapters/front_notation_table.tex
165f43860e9e455d6fc9f26c96b996202b502414e4c1a95be1e5ca138f94ce9c  chapters/part_companion_note.tex
228a142e64b66260fdeb982ce042af71a79bd8241dd373e7e34e7b038b5eac3d  chapters/sec_four_laws.tex
c5da5c56a561b512d0dd862d49abc4ee053c830b84d43b50da0e793227165daf  chapters/sec_joint_budget_solved.tex
101c62bf5a7741f8f73cb08a36603fcdaa3a8fa08d4bb4d3d7754b0e1d0a2ba0  chapters/sec_joint_indep.tex
be9d7c6a428287b7a67fe6d6966913c8123fa6efb5789cef3b4c2a5630385dfb  chapters/sec_joint_indep_generic.tex
7cabf1b16a2626fe26b40f92fa569aa2481f42bd667f8df48a15d3f821d77303  chapters/sec_joint_mono_comp.tex
68c88fe4285b4910b44a97ba37cd77d10662ffb3f21364dde59c48a0d4d47a82  chapters/sec_joint_moving_rt.tex
c2e310ae900ca8f196b7ce9335692a74b236096930bba914255af3f56acb8e3b  chapters/sec_law1_dynamic.tex
772803dfc66ef420b2fe1090a37ec9bc5f49a5b508561f71b3ef2937afe0e0c4  chapters/sec_law1_primitives.tex
6b18ad934f8e1a53780dcc5adcec0774249bf31af8999902ea1eaa929d02a065  chapters/sec_law1_verification.tex
0d9aa218b5c1ff14417d5f13fcaaac283fa45d1f821e6d3b8b6a417491fe95ef  chapters/sec_law3_hidden_floor.tex
4fd428ebb810dbf51b5e9abf7524aafb6945ec03bd1a7879e6d695191ec9b60d  chapters/sec_law4_adaptive.tex
e8d328586f24a5083048621854835c8daa204a0bc5553f37cd06c6310efedfef  chapters/sec_law4_clockless.tex
55aec8495fa547d83f76aefcc30138fe04ab06cc059b7971bf44e08296a79305  chapters/sec_law4_decoy_floor_ic.tex
5faf2f5de70ceb0d49769281d7723dabbc4d799c2ec4510b30d4a39428892d8c  chapters/sec_law4_eq_floor.tex
9ca4e8b255f52247613037fec9e3cd25ac4328fb71c43bb2bb16aef5b20771a7  chapters/sec_law4_fc_bifurcation.tex
484ac07a3701add80438072560be40810ac6b1a0f32a2ad56e4546bc7d8cb93f  chapters/sec_law4_gauss_floor.tex
e5c8108f767ef527fd5ff8bfefa4c166dbe43b2b7d43ab09b557d19a6c78f99b  chapters/sec_law4_reg_ceil.tex
0f5710c0cc7f0bebc97bbefd3792baa5d6aa393d9fe110f6f70e2a643d003af9  chapters/sec_law4_tau0.tex
d326c8dc95850a67ecd828d8c793fdb781680ad5f48289b29e5844f5aa6039ec  chapters/sec_monopoly_laws.tex
b909df037eabb4b46dfe139a53a38dc39a3c6cb248a1a4955f9764614bcbcde4  chapters/sec_rent_descent.tex
```
