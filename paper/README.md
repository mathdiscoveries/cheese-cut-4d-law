# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay of every computed number in the third draft. | Sections 1, 4, 6 | 1 s |
| `paper/figures/make_bounds_window.py` | Figure 2: the proved window for N^4(n), exact rational data. | Section 3 | 2 s |
| `paper/figures/make_discovery_architecture.py` | Discovery and proof architecture schematic (Section 1, Draft 3). | Section 1 | 1 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero graphic, drawn at 1:1 print scale (6.50in x 1.74in, 300 DPI). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-13-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `0a3498a70c61d94bb96af2ef42b17f0c91f3866e78c7d81373ae0276492641a1`; of this copy: `8a8c7e922aad4fa7b5f04304ab892f816ba0993de18e43d28ce5e118b6b446b8`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
