# Fractional vertex-arboricity of planar graphs

Lean formalization of Theorem 1.4 in *Fractional vertex-arboricity of planar graphs* by Marthe Bonamy, František Kardoš, Tom Kelly, and Luke Postle ([arXiv:2009.12189v1](https://arxiv.org/abs/2009.12189v1)), generated and checked with [Trellis](https://github.com/wpegden/trellis).

[Viewer (deployment pending)](https://tkelly36.github.io/fractional-vertex-arboricity-formalization/) · [Original manuscript source](paper/original-source/main.tex) · [Trellis manuscript input](paper/paper.tex)

Every finite simple planar graph of girth at least five has fractional vertex-arboricity at most **2 − 1/324**. The formalization uses the paper's measurable-set definition: each vertex receives a Lebesgue-measurable subset of the open palette interval of measure one, and every fixed color induces a forest. The public planar hypothesis is `PlaneDrawable`, expressed by distinct points and noncrossing continuous injective edge arcs in the plane. The proof includes the geometric and Euler-count arguments establishing the planar density bound.

| Paper label | Lean module | Result |
| --- | --- | --- |
| `main-thm` | `Tablet.MainTheorem` | Theorem 1.4: fractional vertex-arboricity at most 2 − 1/324 for planar graphs of girth at least five |

## Build and verify

The project pins Lean 4.33.0 and mathlib commit `db584cd6d46c92f209a44c0f1c829460d327499d`. With [elan](https://github.com/leanprover/elan) installed, run from this repository:

```sh
lake exe cache get
lake build Tablet
lake env lean verification/PrintAxioms.lean
```

The publication build and axiom report are saved in `verification/lake-build.log` and `verification/axioms.txt`. The target uses only `propext`, `Classical.choice`, and `Quot.sound`; no project-specific axioms are approved (`APPROVED_AXIOMS.json`). The viewer's Build Info includes its own target axiom probe and toolchain records.

## Proof refinements

The original arXiv source is preserved unchanged under `paper/original-source/`, with its source archive and provenance alongside it. Trellis approved three explicit proof refinements, recorded in `reference/` and the verification history:

- [Exact packet palette](reference/exact-packet-palette.tex): finite rational forest masks at the exact palette 647/324, with a proved conversion to the paper's measurable assignments; this avoids assuming that an infimum is attained.
- [Joint endpoint availability](reference/joint-endpoint-availability.tex): choose compatible path endpoints jointly, preventing a cycle that separate endpoint tests could miss.
- [Offshoot allocation corrections](reference/offshoot-allocation-errata.tex): specify distinct marked ends, correct the partition cells, and use the corrected star and path allocations.

These refinements preserve the theorem's constant and measurable conclusion. The introductory conjectures are outside the formalization's scope.

## Completion and provenance

Trellis reached `Complete / Complete` at cycle 47 on December 11, 2026, at checkpoint `b4d2c5888de240bc869587475dc046d9b11ce971`. The completed tablet contains **75 nodes: 57 proofs, 17 definitions, and one preamble**, with no open nodes. A publication build of `Tablet` passed on December 11, 2026. Trellis's completion and reviewer records are preserved; the publication build is a separate Lean check, not a new independent review of every mathematical argument.

- `Tablet/`: paired Lean and natural-language nodes; `Tablet.lean` imports the target.
- `paper/`: the original arXiv source and archive, provenance, and the normalized Trellis input.
- `reference/`: the three approved proof refinements.
- `.trellis-history/` and the Git history: checkpoints, verifier results, worker handoffs, and event logs.
- `verification/`: final runtime state, completion checkpoint, build and axiom reports, and a release manifest with source hashes.
- `trellis.config.json`, `trellis.policy.json`, and the review rubrics: configuration and verification rules. Recorded workstation paths describe the original run; they are not needed to build Lean.
- `docs/`: the static formalization viewer, ready for GitHub Pages from `master` and `/docs`; deployment awaits approval for public access.

Rebuild the viewer with Python 3.11+ and a checkout of Trellis at `b605705ac6f3cb19b45cee2c7a0582e7a4aa80f4`:

```sh
bash scripts/build-viewer.sh /path/to/trellis
```

The static viewer needs no running supervisor. Preview it with `python3 -m http.server --directory docs 8000` and open http://localhost:8000/.
