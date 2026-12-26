# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic finite checks for the EW-tableau zero-column paper (Draft 4). | Section 7 | 4 s |
| `paper/ewcore.py` | EW-tableau fillings, word maps and Eulerian numbers. | not named in the text | used by `compute.py` |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.

These files belong to the edition 2026-12-25-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `a3be69a8078707a4d9e50c3066d30309c18ffb8598da714a09d1df8efe223a74`; of this copy: `4160f71df66978ea6c3c3550ddb7795036939bba94a83bc1b6c60958be8cddb6`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `bef517c4762e846ef4462c971ceffe40d4e908bcde07f37e0ee4d18ce5721359`; of this copy: `1b91d00202a2ae7443530035ab55f77783c608c235309a55ceedee4e80343fa7`.
