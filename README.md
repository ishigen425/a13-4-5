# The exact value of $A(13,4,5)$

[日本語の解説](README.ja.md)

**$A(13,4,5)=123$.** The maximum family of five-element subsets of a
13-point set in which each four-element subset occurs at most once has 123
members. Equivalently, a binary code of length 13, constant weight 5 and
minimum Hamming distance 4 has at most 123 codewords.

The [proof of the upper bound](CONSTANT_WEIGHT_13.md#excluding-124-blocks)
reduces all 124-block cases to finite searches. It uses the published
classification of optimal length-12 codes. The [published construction of
123 codewords](https://aeb.win.tue.nl/codes/cwc/d4/a13.4.5.123H) is verified in
Lean. The upper bound uses exhaustive C++ searches and Python support code.
The previously reported range was 123–129. [Token graphs of stars, Appendix B](https://arxiv.org/html/2611.11191v1#A2).

## Verification and replay

Independent verification, audits, and pull requests are welcome for this AI-assisted (OpenAI Codex) work, including the exhaustive C++ searches for the upper bound and the Lean 4 checks of the construction and supporting lemmas.

The project uses Lean 4.36.0, Python 3 with its standard library, Bash,
GNU g++ with libstdc++ and C++20 support, ripgrep, and GNU core utilities.
Some replays use the CaDiCaL executable supplied with Lean.

Run the Lean checks from the repository root.

```sh
lake build
```

The upper-bound proof notes give the catalogue and search commands for
each case. The [final exclusion and replay](CONSTANT_WEIGHT_13_DEGREE48_RICH.md)
include the 48 terminal shards and their comparison against the recorded
counts. The bundled [38,686-link catalogue](python/a13_witnesses/degree48-rich-links.txt)
can be used as `rich.reps` in that replay. Its SHA-256 is listed there,
along with the commands to regenerate it independently.

| Proof stage | Record |
| --- | --- |
| 123-word construction and shortening check | [Lean declarations](A13Packing/ConstantWeight13.lean) |
| Degrees 51 and 50 at size 124 | [Degree 51](STEINER13_OCTAHEDRAL.md#excluding-a-degree-51-point-at-size-124-and-above), [degree 50](python/a13_degree50_size124_audit.txt) |
| Degree 49 at size 124 | [Proof and replay](CONSTANT_WEIGHT_13_UNIQUE49_124.md), [mixed-search audit](python/a13_degree49_rich_join_audit.txt) |
| Maximum degree 48 at size 124 | [Pair-degree-17 audit](python/a13_degree48_join17_audit.txt), [pair-degree-16 audit](python/a13_degree48_join16_audit.txt) |

## Provenance

The repository is published under the GitHub account `ishigen425`.
OpenAI Codex was used extensively to develop the proof reductions,
implement and run the searches, and prepare the verification documents.
The earlier mathematical results and published constructions are credited
in the proof notes.
