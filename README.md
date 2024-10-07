
## KZG params

For snark prove, we need param files named as "kzg_bn254_`{degree}`.srs" and put it under params dir, or specify with PARAMS_DIR

## Snark generation progress

+ In sproll-evm, generate a compressed or core proof. [This branch](https://github.com/scroll-tech/sproll-evm/tree/test_pv) provide an example

+ Copy the program elf (`riscv32im-succinct-zkvm-elf`) and proof `proof-with-pis.bin`, under the file with this two stuff, run `sp1-halo-wrap2` with parameters `--preprocess --prove`

+ Following stuff would be generated for a successful run

  * `proof-processed.bin`: a sp1 proof which has been under "wrap bn254" phase. If we use this proof for another proof run (copy it as `proof-with-pis.bin`), the `--preprocess` parameter can be omitted
  * `halo2_final_bak.pk`: the cached pk, rename it as `halo2_final.pk` would cause program read pk instead of generate it ad-hoc. **We do not encourage to put `halo2_final.pk` under working directory except for everything has been confirmed and a batch of proving tasks would be launching.** And if a cached pk file has been put into disk, it **MUST** be removed under following conditions: 
    + The setup of circuit (`setup.json`) is changed, or being removed for a auto-calc setup
    + The upstream `sproll-evm` which sp1 proof is come from has been updated
    + `snark-verifier` which the crate depend on has been updated
  * `sp1_vk`: the output vk for the halo2-wrapping circuit, written by `bincode`
  * `snark_proof`: the output snark proof, wirtten by `bincode`
  * `snark_proof.json`: the output snark proof in json form

## Auto calculation to the shape of circuit

We have a `setup.json` which described the shape of the halo2-wrapping circuit. When the circuit has been changed, remove this file and program should re-calculate the required shape, we can catch the result in the running log and update the `setup.json` file

## Public Input

We have 32 Frs which represent the `public_input` hash, just like a real chunk circuit
