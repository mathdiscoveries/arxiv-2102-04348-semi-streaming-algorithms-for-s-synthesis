# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for ModularFlatPacking. | Sections 7, 10 | 6 s |
| `paper/figures/make_figures.py` | Generate publication-grade figures for ModularFlatPacking. | not named in the text | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

## Copies with changes

Programs of which more than a comment is changed:

- `compute.py`: a copy; a parameter of `make_p21` is renamed. SHA-256 of the original: `dc91c7cf597a5d1d94236e519cfbe52416d4b40e35fcabd5868aa059e047f3ca`; of this copy: `8aef30a37226823a6efca495fe5eccb2f38ffe0ae5aa5d5c7b233df6b14a01ac`.

These files belong to the edition 2026-12-25-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `0f7992326670aa3fbe2ef6125ef3c2cacda6510dd368d2367c26043803eaef0e`; of this copy: `6fc31543589d7a11915d470c2067821e9cd8fdcac3b278bb937dfc89c650959d`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
