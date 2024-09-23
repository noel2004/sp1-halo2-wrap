
Put "riscv32im-succinct-zkvm-elf" and "proof-with-pis.bin", then run `cargo run --release`

For snark prove, we need param files named as "kzg_bn254_`{degree}`.srs" and put it under params dir, or specify with PARAMS_DIR

## Public Input

+ The recursion circuit in sp1 has [uniform public input format](https://github.com/scroll-tech/sp1/blob/scroll-dev-0830/crates/recursion/core/src/air/public_values.rs#L67). Beyond required committing for recursion, it also involved the hash of public values written to the program under `committed_value_digest` and the digest of program's vk under `sp1_vk_digest`.

  (For how the digest is generated, please refer [this doc](https://www.notion.so/scrollzkp/Public-value-digest-in-sp1-10a7792d22af807c80b0c44a1f30388e?pvs=4))

+ The two fields above is specially recorded [within the witness for recursion circuit](https://github.com/scroll-tech/sp1/blob/bc5b34fee2fbaefb804a585b9764e652f804b627/crates/recursion/compiler/src/ir/types.rs#L39), with the `vkey_hash` and `commited_values_digest` field

+ The halo2 wrapper would [export both of the fields above](https://github.com/scroll-tech/sp1-halo2-wrap/blob/754ed3fd5509fb8ad3fb7254470ecd66e11e8f96/src/constraint.rs#L392) as its instance, each being contained in a bn254 field, first is hash of vk and the second is hash of public input
