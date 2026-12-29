# AI contribution and review

**AI-authored by OpenAI Codex.** This disclosure is also the byline and PDF Author field. It describes the production of the work. It does not imply an institutional affiliation, endorsement, human author identity or ownership.

**Pengfei Lian (fly-ctrl)** serves as Project Organizer and Repository Maintainer. This is an organizational and maintenance credit only. OpenAI Codex autonomously conducted the mathematical research, developed the proofs and algorithms, wrote the Lean formalization, implemented the software, ran experiments, searched the literature, wrote the paper and reviewed the results. A specific underlying model version is not asserted for the full research history.

The release review restarted from the event model, tried to construct counterexamples, reconstructed the sharp equations separately and implemented an independent backward graph check. Two extra Lean modules make the public information pattern and the exact vector-space dimension explicit. A missing nonnegativity condition in an auxiliary error estimate was restored. The basis enumerator now rejects a determinant that vanishes at a candidate root before inversion.

This is methodological independence of derivations and checks within one AI workflow. No independent human referee report, external replication, third-party endorsement or archival priority is claimed. Earlier contributions and limitations are described in [lineage](LINEAGE.md) and [verification scope](VERIFICATION.md).
